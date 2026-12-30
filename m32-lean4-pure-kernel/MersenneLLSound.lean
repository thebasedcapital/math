/-
  MersenneLLSound.lean
  100% self-contained, zero-Mathlib, zero-sorry Lucas-Lehmer soundness proof
  in pure Lean 4 core (v4.37.1).

  Proves:
    theorem mersenne_prime_of_llChunk_eq_zero (p : Nat) (hp : p > 2)
        (h : llChunk p (p - 2) 4 = 0) : IsPrime (2 ^ p - 1)
-/

namespace MersenneLLSound

/-- Standard primality predicate on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-! ## 1. Pure-Kernel CPS-Forced Lucas-Lehmer Evaluator -/

/--
  CPS-style evaluation barrier that forces strict reduction of `x` to a
  whnf numeral before entering the continuation `k`, preventing `m_whnf`
  thunk accumulation across long pure-kernel `rfl` chains.
-/
@[inline] def forceNat (x : Nat) (k : Nat → Nat) : Nat :=
  cond (Nat.ble x 0) (k 0) (k x)

theorem forceNat_eq (x : Nat) (k : Nat → Nat) : forceNat x k = k x := by
  cases x with
  | zero => rfl
  | succ n => rfl

/-- Single Mersenne-folded Lucas-Lehmer step: `s ↦ (s^2 - 2) mod (2^p - 1)`. -/
def llStep (p mask m s : Nat) : Nat :=
  let sq := Nat.mul s s
  let z  := Nat.sub (Nat.add sq m) 2
  let r  := Nat.add (Nat.shiftRight z p) (Nat.land z mask)
  cond (Nat.ble m r) (Nat.sub r m) r

/-- Iterated CPS-forced Lucas-Lehmer loop. -/
def llLoop (p mask m : Nat) : Nat → Nat → Nat
  | 0,     s => s
  | k + 1, s => forceNat (llStep p mask m s) (llLoop p mask m k)

/-- Top-level chunk evaluator invoked by each `Chunk_NNN.lean` via `rfl`. -/
def llChunk (p k s : Nat) : Nat :=
  let m := Nat.sub (Nat.shiftLeft 1 p) 1
  llLoop p m m k s

theorem llLoop_add (p mask m k₁ k₂ s : Nat) :
    llLoop p mask m (k₁ + k₂) s = llLoop p mask m k₂ (llLoop p mask m k₁ s) := by
  induction k₁ generalizing s with
  | zero => simp [llLoop]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    simp only [llLoop, forceNat_eq]
    exact ih (llStep p mask m s)

/-- Zero-unfolding chunk transitivity lemma used by `Main.lean`. -/
theorem llChunk_trans {p k₁ k₂ k s₀ s₁ s₂ : Nat}
    (hk : k₁ + k₂ = k)
    (h₁ : llChunk p k₁ s₀ = s₁) (h₂ : llChunk p k₂ s₁ = s₂) :
    llChunk p k s₀ = s₂ := by
  subst hk
  unfold llChunk at h₁ h₂ ⊢
  rw [llLoop_add, h₁, h₂]

/-! ## 2. Exact Modular Semantics of `llStep` and `llChunk` -/

/-- Mathematical Lucas-Lehmer sequence in `Int`: `S 0 = 4`, `S (k+1) = S k ^ 2 - 2`. -/
def llSeq : Nat → Int
  | 0     => 4
  | k + 1 => llSeq k * llSeq k - 2

private theorem two_pow_ge_eight {p : Nat} (hp : p > 2) : 2 ^ p ≥ 8 := by
  have h1 : 3 ≤ p := hp
  have h2 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) h1
  omega

private theorem shiftLeft_one_eq_pow (p : Nat) : Nat.shiftLeft 1 p = 2 ^ p := by
  change 1 <<< p = 2 ^ p
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem llStep_spec {p s : Nat} (hp : p > 2) (hs : s < 2 ^ p - 1) :
    let m := 2 ^ p - 1
    llStep p m m s < m ∧
    (llStep p m m s : Int) % (m : Int) = ((s : Int) * (s : Int) - 2) % (m : Int) := by
  intro m
  have h2p : 2 ^ p ≥ 8 := two_pow_ge_eight hp
  have hm : m ≥ 7 := by omega
  have h2p_eq : 2 ^ p = m + 1 := by omega
  dsimp only [llStep]
  generalize hz_def : Nat.sub (Nat.add (Nat.mul s s) m) 2 = z
  generalize hhi_def : Nat.shiftRight z p = hi
  generalize hlo_def : Nat.land z m = lo
  generalize hr_def : Nat.add hi lo = r
  have hz_eq : z = s * s + m - 2 := hz_def.symm
  have hr_eq : r = hi + lo := hr_def.symm
  have hhi : hi = z / 2 ^ p := by rw [← hhi_def]; exact Nat.shiftRight_eq_div_pow z p
  have hlo : lo = z % 2 ^ p := by
    rw [← hlo_def]
    exact Nat.and_two_pow_sub_one_eq_mod z p
  -- Upper bound on z: s ≤ m - 1 so z ≤ (m - 1)^2 + m - 2 < (m - 1) * (m + 1) = (m - 1) * 2^p
  have hs_le : s ≤ m - 1 := by omega
  have hsq_le : s * s ≤ (m - 1) * (m - 1) := Nat.mul_le_mul hs_le hs_le
  have hz_lt : z < (m - 1) * (2 ^ p) := by
    have hmul : (m - 1) * (m - 1) + m - 2 < (m - 1) * (m + 1) := by
      have : (m - 1) * (m + 1) = (m - 1) * (m - 1) + 2 * (m - 1) := by
        rw [show m + 1 = (m - 1) + 2 by omega, Nat.mul_add, Nat.mul_comm (m - 1) 2]
      omega
    rw [h2p_eq]
    omega
  have hhi_lt : hi < m - 1 := by
    rw [hhi]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz_lt)
  have hlo_lt : lo < 2 ^ p := by
    rw [hlo]
    exact Nat.mod_lt z (by omega)
  have hr_lt : r < 2 * m := by omega
  -- Key identity: z = hi * m + r
  have hz_decomp : z = hi * m + r := by
    have hdiv := Nat.div_add_mod z (2 ^ p)
    rw [← hhi, ← hlo] at hdiv
    rw [h2p_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm m hi] at hdiv
    omega
  -- Equivalence of conditional reduction
  have hcond : cond (Nat.ble m r) (Nat.sub r m) r < m ∧
               ((cond (Nat.ble m r) (Nat.sub r m) r : Nat) : Int) % (m : Int) = (r : Int) % (m : Int) := by
    by_cases hmr : m ≤ r
    · have hble : Nat.ble m r = true := Nat.ble_eq.mpr hmr
      simp only [hble, Bool.cond_true]
      refine ⟨by change r - m < m; omega, ?_⟩
      change ((r - m : Nat) : Int) % (m : Int) = (r : Int) % (m : Int)
      have hsub : ((r - m : Nat) : Int) = (r : Int) - (m : Int) := by omega
      rw [hsub, Int.sub_emod_right]
    · have hble : Nat.ble m r = false := by
        cases h : Nat.ble m r with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h) hmr
      simp only [hble, Bool.cond_false]
      exact ⟨by omega, trivial⟩
  refine ⟨hcond.1, ?_⟩
  rw [hcond.2]
  have hrz : (z : Int) = (hi : Int) * (m : Int) + (r : Int) := by
    have hmul_cast : ((hi * m : Nat) : Int) = (hi : Int) * (m : Int) := Int.natCast_mul hi m
    omega
  have hz_mod : (z : Int) % (m : Int) = (r : Int) % (m : Int) := by
    rw [hrz, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
  have hz_int : (z : Int) = (s : Int) * (s : Int) - 2 + (m : Int) := by
    have hsq_int : ((s * s : Nat) : Int) = (s : Int) * (s : Int) := Int.natCast_mul s s
    omega
  rw [← hz_mod, hz_int, Int.add_emod_right]

private theorem llChunk_spec {p : Nat} (hp : p > 2) (k : Nat) :
    let m := 2 ^ p - 1
    llChunk p k 4 < m ∧
    (llChunk p k 4 : Int) % (m : Int) = llSeq k % (m : Int) := by
  intro m
  have h2p : 2 ^ p ≥ 8 := two_pow_ge_eight hp
  have hm : m ≥ 7 := by omega
  unfold llChunk
  rw [shiftLeft_one_eq_pow]
  change llLoop p m m k 4 < m ∧ (llLoop p m m k 4 : Int) % (m : Int) = llSeq k % (m : Int)
  induction k with
  | zero =>
    simp only [llLoop, llSeq]
    exact ⟨by omega, rfl⟩
  | succ k ih =>
    have hadd : llLoop p m m (k + 1) 4 = llStep p m m (llLoop p m m k 4) := by
      rw [llLoop_add p m m k 1 4]
      simp [llLoop, forceNat_eq]
    rw [hadd]
    have hstep := llStep_spec hp ih.1
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2]
    simp only [llSeq]
    rw [Int.sub_emod, Int.mul_emod, ih.2, ← Int.mul_emod, ← Int.sub_emod]

/-! ## 3. Elementary Divisibility & Smallest Factor Lemmas -/

private theorem exists_prime_factor_sq_le {n : Nat} (hn : n ≥ 2) (hnp : ¬IsPrime n) :
    ∃ q, q ≥ 2 ∧ q ∣ n ∧ q * q ≤ n := by
  have hcomp : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
    by_cases h : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact absurd ⟨hn, h⟩ hnp
    · have ⟨d, hd⟩ := Classical.not_forall.mp h
      have ⟨hd1, hd2⟩ := Classical.not_imp.mp hd
      have ⟨h1, h2⟩ := not_or.mp hd2
      exact ⟨d, hd1, h1, h2⟩
  rcases hcomp with ⟨d, ⟨e, hde⟩, hd1, hdn⟩
  have hd_pos : d ≥ 2 := by
    rcases d with _ | _ | d'
    · simp at hde; omega
    · exact absurd rfl hd1
    · omega
  have he_pos : e ≥ 2 := by
    rcases e with _ | _ | e'
    · simp at hde; omega
    · simp at hde; exact absurd hde.symm hdn
    · omega
  by_cases hle : d ≤ e
  · exact ⟨d, hd_pos, ⟨e, hde⟩, by rw [hde]; exact Nat.mul_le_mul_left d hle⟩
  · exact ⟨e, he_pos, ⟨d, by rw [Nat.mul_comm]; exact hde⟩,
           by rw [hde]; exact Nat.mul_le_mul_right e (by omega)⟩

private theorem odd_dvd_two_pow_eq_one : ∀ n k, k % 2 = 1 → k ∣ 2 ^ n → k = 1
  | 0, k, _, hkd => by
    rcases hkd with ⟨t, ht⟩
    simp only [Nat.pow_zero] at ht
    exact Nat.eq_one_of_mul_eq_one_right ht.symm
  | n + 1, k, hko, hkd => by
    rcases hkd with ⟨t, ht⟩
    have ht_even : t % 2 = 0 := by
      have h2 : (k * t) % 2 = 0 := by
        rw [← ht, Nat.pow_succ]; omega
      rw [Nat.mul_mod, hko, Nat.one_mul] at h2
      omega
    have ht_eq : t = 2 * (t / 2) := by omega
    have h1 : 2 * 2 ^ n = 2 * (k * (t / 2)) := by
      calc 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = k * t := ht
      _ = k * (2 * (t / 2)) := congrArg (k * ·) ht_eq
      _ = 2 * (k * (t / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    have h2 : 2 ^ n = k * (t / 2) := Nat.mul_left_cancel (by omega) h1
    exact odd_dvd_two_pow_eq_one n k hko ⟨t / 2, h2⟩

private theorem dvd_two_pow_of_lt {m p : Nat} (hm_lt : m < 2 ^ p)
    (hdvd : m ∣ 2 ^ p) : m ∣ 2 ^ (p - 1) := by
  cases p with
  | zero => simp at hm_lt; omega
  | succ p =>
    simp only [Nat.add_sub_cancel]
    rcases hdvd with ⟨k, hk⟩
    by_cases hk2 : k % 2 = 0
    · have hk_eq : k = 2 * (k / 2) := by omega
      have h1 : 2 * 2 ^ p = 2 * (m * (k / 2)) := by
        calc 2 * 2 ^ p = 2 ^ (p + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ = m * k := hk
        _ = m * (2 * (k / 2)) := congrArg (m * ·) hk_eq
        _ = 2 * (m * (k / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      have h2 : 2 ^ p = m * (k / 2) := Nat.mul_left_cancel (by omega) h1
      exact ⟨k / 2, h2⟩
    · have hk_eq1 : k = 1 :=
        odd_dvd_two_pow_eq_one (p + 1) k (by omega) ⟨m, by rw [Nat.mul_comm]; exact hk⟩
      rw [hk_eq1, Nat.mul_one] at hk
      omega

/-! ## 4. Finite Pigeonhole Principle (Pure Lean Core) -/

private theorem pigeonhole {n m : Nat} (f : Fin n → Fin m)
    (hinj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le m
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let v : Fin (m + 1) := f last
      let g : Fin n → Fin m := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if h : fi.val < v.val then
          ⟨fi.val, by omega⟩
        else
          ⟨fi.val - 1, by
            have hne : fi ≠ v := fun heq => by
              have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
              have hval : i.val = n := congrArg Fin.val this
              omega
            have hne_val : fi.val ≠ v.val := fun hv => hne (Fin.ext hv)
            omega⟩
      have hginj : ∀ i j : Fin n, g i = g j → i = j := by
        intro i j hEq
        have hval : (g i).val = (g j).val := congrArg Fin.val hEq
        dsimp only [g] at hval
        have hfi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ v.val := fun hv => by
          have h1 := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext hv)
          have h2 : i.val = n := congrArg (Fin.val : Fin (n + 1) → Nat) h1
          omega
        have hfj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ v.val := fun hv => by
          have h1 := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ last (Fin.ext hv)
          have h2 : j.val = n := congrArg (Fin.val : Fin (n + 1) → Nat) h1
          omega
        have hf_eq : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                     (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < v.val <;>
          by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < v.val <;>
          simp only [hi, hj, ↓reduceDIte] at hval <;> omega
        have hfin := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hf_eq)
        exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) hfin)
      exact Nat.succ_le_succ (ih g hginj)

/-! ## 5. The Ring `R q = (Z/qZ)[√3]` and Lucas-Lehmer Order Bound -/

/-- Elements of `(Z/qZ)[√3]` represented as reduced pairs `(a, b)` with `a, b < q`. -/
structure R (q : Nat) where
  a : Nat
  b : Nat
  ha : a < q
  hb : b < q
  deriving DecidableEq

namespace R

variable {q : Nat}

@[ext] theorem ext {x y : R q} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def zero (hq : q > 0) : R q := ⟨0, 0, hq, hq⟩

def one (hq : q > 1) : R q := ⟨1, 0, hq, by omega⟩

def negOne (hq : q > 1) : R q := ⟨q - 1, 0, by omega, by omega⟩

def add (hq : q > 0) (x y : R q) : R q :=
  ⟨(x.a + y.a) % q, (x.b + y.b) % q, Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩

def mul (hq : q > 0) (x y : R q) : R q :=
  ⟨(x.a * y.a + 3 * (x.b * y.b)) % q, (x.a * y.b + x.b * y.a) % q,
   Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩

def pow (hq : q > 1) (x : R q) : Nat → R q
  | 0     => one hq
  | k + 1 => mul (by omega) (pow hq x k) x

private theorem add_comm (hq : q > 0) (x y : R q) : add hq x y = add hq y x := by
  ext <;> simp [add, Nat.add_comm]

private theorem add_assoc (hq : q > 0) (x y z : R q) :
    add hq (add hq x y) z = add hq x (add hq y z) := by
  ext <;> simp only [add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem mul_comm (hq : q > 0) (x y : R q) : mul hq x y = mul hq y x := by
  ext
  · simp [mul, Nat.mul_comm]
  · simp [mul, Nat.mul_comm, Nat.add_comm]

private theorem mul_one (hq : q > 1) (x : R q) : mul (by omega) x (one hq) = x := by
  ext
  · simp [mul, one, Nat.mod_eq_of_lt x.ha]
  · simp [mul, one, Nat.mod_eq_of_lt x.hb]

private theorem one_mul (hq : q > 1) (x : R q) : mul (by omega) (one hq) x = x := by
  rw [mul_comm]; exact mul_one hq x

private theorem mul_zero (hq : q > 0) (x : R q) : mul hq x (zero hq) = zero hq := by
  ext <;> simp [mul, zero]

private theorem mod_add_eq (q a b : Nat) : (a % q + b) % q = (a + b) % q := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_eq (q a b : Nat) : (a + b % q) % q = (a + b) % q := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_mul_eq (q a b : Nat) : (a % q * b) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_eq (q a b : Nat) : (a * (b % q)) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_mul3_l (q a b : Nat) : (3 * (a % q * b)) % q = (3 * (a * b)) % q := by
  rw [Nat.mul_comm (a % q) b, ← Nat.mul_assoc, mul_mod_eq, Nat.mul_assoc, Nat.mul_comm b a]

private theorem mod_mul3_r (q a b : Nat) : (3 * (a * (b % q))) % q = (3 * (a * b)) % q := by
  rw [← Nat.mul_assoc, mul_mod_eq, Nat.mul_assoc]

private theorem mul_assoc (hq : q > 0) (x y z : R q) :
    mul hq (mul hq x y) z = mul hq x (mul hq y z) := by
  ext
  · simp only [mul]
    rw [Nat.add_mod, mod_mul_eq, mod_mul3_l, ← Nat.add_mod]
    rw [Nat.add_mod (x.a * _), mul_mod_eq, mod_mul3_r, ← Nat.add_mod]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  · simp only [mul]
    rw [Nat.add_mod, mod_mul_eq, mod_mul_eq, ← Nat.add_mod]
    rw [Nat.add_mod (x.a * _), mul_mod_eq, mul_mod_eq, ← Nat.add_mod]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    ac_rfl

private theorem mul_add (hq : q > 0) (x y z : R q) :
    mul hq x (add hq y z) = add hq (mul hq x y) (mul hq x z) := by
  ext
  · simp only [mul, add]
    rw [Nat.add_mod, mul_mod_eq, mod_mul3_r, ← Nat.add_mod]
    rw [mod_add_eq, add_mod_eq]
    congr 1
    simp only [Nat.mul_add]
    ac_rfl
  · simp only [mul, add]
    rw [Nat.add_mod, mul_mod_eq, mul_mod_eq, ← Nat.add_mod]
    rw [mod_add_eq, add_mod_eq]
    congr 1
    simp only [Nat.mul_add]
    ac_rfl

private theorem add_mul (hq : q > 0) (x y z : R q) :
    mul hq (add hq x y) z = add hq (mul hq x z) (mul hq y z) := by
  rw [mul_comm, mul_add, mul_comm hq z x, mul_comm hq z y]

private theorem pow_add (hq : q > 1) (x : R q) (a b : Nat) :
    pow hq x (a + b) = mul (by omega) (pow hq x a) (pow hq x b) := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [pow]
    rw [ih, mul_assoc]

private theorem pow_mul (hq : q > 1) (x : R q) (a b : Nat) :
    pow hq x (a * b) = pow hq (pow hq x a) b := by
  induction b with
  | zero => simp [pow]
  | succ b ih =>
    rw [Nat.mul_succ, pow_add, ih]
    rfl

private theorem mul_pow (hq : q > 1) (x y : R q) (k : Nat) :
    pow hq (mul (by omega) x y) k = mul (by omega) (pow hq x k) (pow hq y k) := by
  induction k with
  | zero => simp [pow, mul_one]
  | succ k ih =>
    simp only [pow]
    rw [ih]
    have hq0 : q > 0 := by omega
    rw [mul_assoc hq0, ← mul_assoc hq0 (pow hq y k) x y,
        mul_comm hq0 (pow hq y k) x, mul_assoc hq0 x (pow hq y k) y,
        ← mul_assoc hq0]

private theorem one_pow (hq : q > 1) (k : Nat) : pow hq (one hq) k = one hq := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow, ih, mul_one]

/-- Embed an integer `z` into `R q` as `(z mod q, 0)`. -/
def ofInt (hq : q > 0) (z : Int) : R q :=
  ⟨(z % (q : Int)).toNat, 0, by
    have h1 : 0 ≤ z % (q : Int) := Int.emod_nonneg z (by omega)
    have h2 : z % (q : Int) < (q : Int) := Int.emod_lt_of_pos z (by omega)
    omega, hq⟩

private theorem ofInt_add (hq : q > 0) (u v : Int) :
    add hq (ofInt hq u) (ofInt hq v) = ofInt hq (u + v) := by
  ext
  · simp only [add, ofInt]
    have hu1 : 0 ≤ u % (q : Int) := Int.emod_nonneg u (by omega)
    have hv1 : 0 ≤ v % (q : Int) := Int.emod_nonneg v (by omega)
    have hsum : (((u % (q : Int)).toNat + (v % (q : Int)).toNat) % q : Nat) =
                ((u % (q : Int) + v % (q : Int)) % (q : Int)).toNat := by
      have hcast : (((u % (q : Int)).toNat + (v % (q : Int)).toNat : Nat) : Int) =
                   u % (q : Int) + v % (q : Int) := by omega
      have hmod : (((u % (q : Int)).toNat + (v % (q : Int)).toNat) % q : Nat) =
                  (((((u % (q : Int)).toNat + (v % (q : Int)).toNat : Nat) : Int)) % (q : Int)).toNat := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      rw [hmod, hcast]
    rw [hsum, ← Int.add_emod]
  · simp [add, ofInt]

private theorem ofInt_mul (hq : q > 0) (u v : Int) :
    mul hq (ofInt hq u) (ofInt hq v) = ofInt hq (u * v) := by
  ext
  · simp only [mul, ofInt, Nat.mul_zero, Nat.add_zero]
    have hu1 : 0 ≤ u % (q : Int) := Int.emod_nonneg u (by omega)
    have hv1 : 0 ≤ v % (q : Int) := Int.emod_nonneg v (by omega)
    have hprod : (((u % (q : Int)).toNat * (v % (q : Int)).toNat : Nat) : Int) =
                 (u % (q : Int)) * (v % (q : Int)) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hv1]
    have hmod : (((u % (q : Int)).toNat * (v % (q : Int)).toNat) % q : Nat) =
                (((((u % (q : Int)).toNat * (v % (q : Int)).toNat : Nat) : Int)) % (q : Int)).toNat := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [hmod, hprod, ← Int.mul_emod]
  · simp [mul, ofInt]

/-- `ω = 2 + √3` and `ω̄ = 2 - √3` in `R q` for `q ≥ 3`. -/
def omega (hq : q ≥ 3) : R q := ⟨2, 1, by omega, by omega⟩
def omegaBar (hq : q ≥ 3) : R q := ⟨2, q - 1, by omega, by omega⟩

private theorem omega_mul_omegaBar (hq : q ≥ 3) :
    mul (by omega) (omega hq) (omegaBar hq) = one (by omega) := by
  ext
  · simp only [mul, omega, omegaBar, one]
    have h1 : 2 * 2 + 3 * (1 * (q - 1)) = 3 * q + 1 := by omega
    rw [h1, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · simp only [mul, omega, omegaBar, one]
    have h2 : 2 * (q - 1) + 1 * 2 = 2 * q := by omega
    rw [h2, Nat.mul_mod_left]

/-- Fundamental Lucas-Lehmer identity in `R q`: `ω^(2^k) + ω̄^(2^k) = (S k, 0)`. -/
private theorem omega_pow_add_omegaBar_pow (hq : q ≥ 3) (k : Nat) :
    add (by omega) (pow (by omega) (omega hq) (2 ^ k))
                   (pow (by omega) (omegaBar hq) (2 ^ k)) =
    ofInt (by omega) (llSeq k) := by
  have hq0 : q > 0 := by omega
  have hq1 : q > 1 := by omega
  induction k with
  | zero =>
    simp only [Nat.pow_zero, pow, one_mul, llSeq]
    ext
    · simp only [add, omega, omegaBar, ofInt]
      change (4 : Nat) % q = (((4 : Nat) : Int) % (q : Int)).toNat
      rw [← Int.natCast_emod, Int.toNat_natCast]
    · simp only [add, omega, omegaBar, ofInt]
      have : 1 + (q - 1) = q := by omega
      rw [this, Nat.mod_self]
  | succ k ih =>
    let A := pow hq1 (omega hq) (2 ^ k)
    let B := pow hq1 (omegaBar hq) (2 ^ k)
    have hAB : mul hq0 A B = one hq1 := by
      rw [← mul_pow hq1, omega_mul_omegaBar hq, one_pow]
    have hA2 : pow hq1 (omega hq) (2 ^ (k + 1)) = mul hq0 A A := by
      rw [Nat.pow_succ, Nat.mul_two, pow_add]
    have hB2 : pow hq1 (omegaBar hq) (2 ^ (k + 1)) = mul hq0 B B := by
      rw [Nat.pow_succ, Nat.mul_two, pow_add]
    rw [hA2, hB2]
    have hsq : mul hq0 (add hq0 A B) (add hq0 A B) =
               add hq0 (add hq0 (mul hq0 A A) (mul hq0 B B)) (ofInt hq0 2) := by
      rw [mul_add, add_mul, add_mul, mul_comm hq0 B A, hAB]
      have h2 : add hq0 (one hq1) (one hq1) = ofInt hq0 2 := by
        ext
        · simp only [add, one, ofInt]
          change (2 : Nat) % q = (((2 : Nat) : Int) % (q : Int)).toNat
          rw [← Int.natCast_emod, Int.toNat_natCast]
        · simp [add, one, ofInt]
      rw [add_assoc, ← add_assoc hq0 (one hq1) (one hq1) (mul hq0 B B),
          add_comm hq0 (add hq0 (one hq1) (one hq1)) (mul hq0 B B),
          ← add_assoc, h2]
    have hsq2 : mul hq0 (add hq0 A B) (add hq0 A B) =
                add hq0 (ofInt hq0 (llSeq (k + 1))) (ofInt hq0 2) := by
      rw [ih, ofInt_mul, ofInt_add]
      simp only [llSeq]
      have : llSeq k * llSeq k - 2 + 2 = llSeq k * llSeq k := by omega
      rw [this]
    have hcancel : ∀ x y : R q, add hq0 x (ofInt hq0 2) = add hq0 y (ofInt hq0 2) → x = y := by
      intro x y hxy
      have ha : (x.a + (2 % (q : Int)).toNat) % q = (y.a + (2 % (q : Int)).toNat) % q :=
        congrArg R.a hxy
      have hb : (x.b + 0) % q = (y.b + 0) % q := congrArg R.b hxy
      have h2mod : (2 % (q : Int)).toNat = 2 := by
        change (((2 : Nat) : Int) % (q : Int)).toNat = 2
        rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h2mod] at ha
      have hmod_cancel : ∀ u v c : Nat, u < q → v < q → c < q → (u + c) % q = (v + c) % q → u = v := by
        intro u v c hu hv hc hmod
        by_cases h1 : u + c < q <;> by_cases h2 : v + c < q
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      ext
      · exact hmod_cancel x.a y.a 2 x.ha y.ha (by omega) ha
      · exact hmod_cancel x.b y.b 0 x.hb y.hb (by omega) hb
    exact hcancel _ _ (hsq.symm.trans hsq2)

/-- Encode nonzero elements of `R q` injectively into `Fin (q * q - 1)`. -/
private def encodeNonzero {q : Nat} (hq : q ≥ 3) (x : R q) (hne : x ≠ zero (by omega)) :
    Fin (q * q - 1) :=
  ⟨x.a * q + x.b - 1, by
    have ha := x.ha; have hb := x.hb
    have hpos : x.a * q + x.b ≥ 1 := by
      by_cases h0 : x.a = 0 ∧ x.b = 0
      · exact absurd (ext h0.1 h0.2) hne
      · rcases Nat.eq_zero_or_pos x.a with ha0 | hap
        · omega
        · have : x.a * q ≥ 1 * q := Nat.mul_le_mul_right q hap
          omega
    have hlt : x.a * q + x.b < q * q := by
      have : x.a * q + x.b ≤ (q - 1) * q + (q - 1) := by
        have h1 : x.a * q ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
        omega
      have h2 : (q - 1) * q + q = q * q := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    omega⟩

private theorem encodeNonzero_inj {q : Nat} (hq : q ≥ 3)
    {x y : R q} {hx : x ≠ zero (by omega)} {hy : y ≠ zero (by omega)}
    (h : encodeNonzero hq x hx = encodeNonzero hq y hy) : x = y := by
  have hval : x.a * q + x.b - 1 = y.a * q + y.b - 1 := congrArg Fin.val h
  have hx_pos : x.a * q + x.b ≥ 1 := by
    by_cases h0 : x.a = 0 ∧ x.b = 0
    · exact absurd (ext h0.1 h0.2) hx
    · rcases Nat.eq_zero_or_pos x.a with ha0 | hap
      · omega
      · have : x.a * q ≥ 1 * q := Nat.mul_le_mul_right q hap
        omega
  have hy_pos : y.a * q + y.b ≥ 1 := by
    by_cases h0 : y.a = 0 ∧ y.b = 0
    · exact absurd (ext h0.1 h0.2) hy
    · rcases Nat.eq_zero_or_pos y.a with ha0 | hap
      · omega
      · have : y.a * q ≥ 1 * q := Nat.mul_le_mul_right q hap
        omega
  have heq : x.a * q + x.b = y.a * q + y.b := by omega
  have ha_eq : x.a = y.a := by
    have hx := x.hb; have hy := y.hb
    have hdiv1 : (x.a * q + x.b) / q = x.a := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
    have hdiv2 : (y.a * q + y.b) / q = y.a := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
    rw [← hdiv1, ← hdiv2, heq]
  have hb_eq : x.b = y.b := by rw [ha_eq] at heq; omega
  exact ext ha_eq hb_eq

end R

/-! ## 6. Main Theorem: Lucas-Lehmer Sufficiency -/

theorem mersenne_prime_of_llChunk_eq_zero (p : Nat) (hp : p > 2)
    (h : llChunk p (p - 2) 4 = 0) : IsPrime (2 ^ p - 1) := by
  let M := 2 ^ p - 1
  have h2p : 2 ^ p ≥ 8 := two_pow_ge_eight hp
  have hM_ge : M ≥ 7 := by omega
  by_cases hprime : IsPrime M
  · exact hprime
  · rcases exists_prime_factor_sq_le (by omega) hprime with ⟨q, hq_ge2, hq_dvd_M, hq_sq⟩
    have hM_odd : M % 2 = 1 := by
      have h2p_even : 2 ^ p % 2 = 0 := by
        have : p = (p - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    have hq_odd : q % 2 = 1 := by
      rcases hq_dvd_M with ⟨e, he⟩
      rw [he, Nat.mul_mod] at hM_odd
      by_cases hq2 : q % 2 = 0
      · rw [hq2, Nat.zero_mul] at hM_odd; omega
      · omega
    have hq3 : q ≥ 3 := by omega
    have hq0 : q > 0 := by omega
    have hq1 : q > 1 := by omega
    have hspec := (llChunk_spec hp (p - 2)).2
    rw [h] at hspec
    have hM_dvd_S : llSeq (p - 2) % (M : Int) = 0 := by
      simpa using hspec.symm
    have hq_dvd_S : llSeq (p - 2) % (q : Int) = 0 := by
      rcases hq_dvd_M with ⟨e, he⟩
      have hMe : (M : Int) = (q : Int) * (e : Int) := by
        rw [he, Int.natCast_mul]
      have h1 : (M : Int) ∣ llSeq (p - 2) := Int.dvd_of_emod_eq_zero hM_dvd_S
      rcases h1 with ⟨t, ht⟩
      have h2 : llSeq (p - 2) = (q : Int) * ((e : Int) * t) := by
        rw [ht, hMe, Int.mul_assoc]
      rw [h2, Int.mul_emod_right]
    have hsum_zero : R.add hq0 (R.pow hq1 (R.omega hq3) (2 ^ (p - 2)))
                               (R.pow hq1 (R.omegaBar hq3) (2 ^ (p - 2))) =
                     R.zero hq0 := by
      rw [R.omega_pow_add_omegaBar_pow hq3 (p - 2)]
      ext
      · simp [R.ofInt, R.zero, hq_dvd_S]
      · simp [R.ofInt, R.zero]
    let U := R.pow hq1 (R.omega hq3) (2 ^ (p - 2))
    let V := R.pow hq1 (R.omegaBar hq3) (2 ^ (p - 2))
    have hUV : R.mul hq0 U V = R.one hq1 := by
      rw [← R.mul_pow hq1, R.omega_mul_omegaBar hq3, R.one_pow]
    have hU2_eq : R.mul hq0 U U = R.pow hq1 (R.omega hq3) (2 ^ (p - 1)) := by
      have hexp : 2 ^ (p - 1) = 2 ^ (p - 2) + 2 ^ (p - 2) := by
        have hp1 : p - 1 = (p - 2) + 1 := by omega
        rw [hp1, Nat.pow_succ, Nat.mul_two]
      rw [hexp, R.pow_add]
    have hU2_plus_one : R.add hq0 (R.pow hq1 (R.omega hq3) (2 ^ (p - 1))) (R.one hq1) = R.zero hq0 := by
      have hmul := congrArg (R.mul hq0 U) hsum_zero
      rw [R.mul_add, R.mul_zero, hUV, hU2_eq] at hmul
      exact hmul
    have hpow_half : R.pow hq1 (R.omega hq3) (2 ^ (p - 1)) = R.negOne hq1 := by
      let W := R.pow hq1 (R.omega hq3) (2 ^ (p - 1))
      have ha : (W.a + 1) % q = 0 := congrArg R.a hU2_plus_one
      have hb : (W.b + 0) % q = 0 := congrArg R.b hU2_plus_one
      have hWa := W.ha; have hWb := W.hb
      ext
      · change W.a = q - 1
        by_cases hlt : W.a + 1 < q
        · rw [Nat.mod_eq_of_lt hlt] at ha; omega
        · omega
      · change W.b = 0
        rw [Nat.add_zero, Nat.mod_eq_of_lt hWb] at hb
        exact hb
    have hpow_full : R.pow hq1 (R.omega hq3) (2 ^ p) = R.one hq1 := by
      have hexp : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
        have h1 : 2 ^ p = 2 ^ ((p - 1) + 1) := congrArg (2 ^ ·) (by omega)
        rw [h1, Nat.pow_succ, Nat.mul_two]
      rw [hexp, R.pow_add, hpow_half]
      ext
      · simp only [R.mul, R.negOne, R.one, Nat.mul_zero, Nat.add_zero]
        have : (q - 1) * (q - 1) = (q - 2) * q + 1 := by
          have h1 : (q - 1) * (q - 1) + 2 * (q - 1) + 1 = q * q := by
            have : (q - 1 + 1) * (q - 1 + 1) = q * q := by congr 1 <;> omega
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at this
            omega
          have h2 : (q - 2) * q + 2 * q = q * q := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rw [this, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
      · simp [R.mul, R.negOne, R.one]
    have hno_small : ∀ d, 0 < d → d < 2 ^ p → R.pow hq1 (R.omega hq3) d ≠ R.one hq1 := by
      intro d hd_pos hd_lt hd_eq
      have hcontra : ∀ m, 0 < m → m < 2 ^ p → R.pow hq1 (R.omega hq3) m = R.one hq1 → False := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm_pos hm_lt hm_eq
          by_cases hdvd : m ∣ 2 ^ p
          · have hhalf := dvd_two_pow_of_lt hm_lt hdvd
            rcases hhalf with ⟨t, ht⟩
            have h1 : R.pow hq1 (R.omega hq3) (2 ^ (p - 1)) = R.one hq1 := by
              rw [ht, R.pow_mul, hm_eq, R.one_pow]
            rw [hpow_half] at h1
            have hval : q - 1 = 1 := congrArg R.a h1
            omega
          · let r := 2 ^ p % m
            have hr_lt : r < m := Nat.mod_lt (2 ^ p) hm_pos
            have hr_pos : 0 < r := by
              rcases Nat.eq_zero_or_pos r with hr0 | hrp
              · exact absurd (Nat.dvd_of_mod_eq_zero hr0) hdvd
              · exact hrp
            have hdiv : m * (2 ^ p / m) + r = 2 ^ p := Nat.div_add_mod (2 ^ p) m
            have hpow_r : R.pow hq1 (R.omega hq3) r = R.one hq1 := by
              have := hpow_full
              rw [← hdiv, R.pow_add, R.pow_mul, hm_eq, R.one_pow, R.one_mul] at this
              exact this
            exact ih r hr_lt hr_pos (by omega) hpow_r
      exact hcontra d hd_pos hd_lt hd_eq
    have hpow_ne_zero : ∀ i : Nat, R.pow hq1 (R.omega hq3) i ≠ R.zero hq0 := by
      intro i hi
      have h1 : R.mul hq0 (R.pow hq1 (R.omega hq3) i) (R.pow hq1 (R.omegaBar hq3) i) = R.one hq1 := by
        rw [← R.mul_pow hq1, R.omega_mul_omegaBar hq3, R.one_pow]
      rw [hi, R.mul_comm, R.mul_zero] at h1
      have : 0 = 1 := congrArg R.a h1
      omega
    let f : Fin (2 ^ p) → Fin (q * q - 1) :=
      fun i => R.encodeNonzero hq3 (R.pow hq1 (R.omega hq3) i.val) (hpow_ne_zero i.val)
    have hfinj : ∀ i j : Fin (2 ^ p), f i = f j → i = j := by
      intro i j hij
      have hpow_eq : R.pow hq1 (R.omega hq3) i.val = R.pow hq1 (R.omega hq3) j.val :=
        R.encodeNonzero_inj hq3 hij
      by_cases hlt : i.val < j.val
      · have hji : j.val = i.val + (j.val - i.val) := by omega
        have h1 : R.pow hq1 (R.omega hq3) (j.val - i.val) = R.one hq1 := by
          have hmul := congrArg (R.mul hq0 (R.pow hq1 (R.omegaBar hq3) i.val)) hpow_eq
          rw [hji, R.pow_add, ← R.mul_assoc] at hmul
          have hcancel : R.mul hq0 (R.pow hq1 (R.omegaBar hq3) i.val)
                                   (R.pow hq1 (R.omega hq3) i.val) = R.one hq1 := by
            rw [R.mul_comm, ← R.mul_pow hq1, R.omega_mul_omegaBar hq3, R.one_pow]
          rw [hcancel, R.one_mul] at hmul
          exact hmul.symm
        exact absurd h1 (hno_small (j.val - i.val) (by omega) (by omega))
      · by_cases hgt : j.val < i.val
        · have hij' : i.val = j.val + (i.val - j.val) := by omega
          have h1 : R.pow hq1 (R.omega hq3) (i.val - j.val) = R.one hq1 := by
            have hmul := congrArg (R.mul hq0 (R.pow hq1 (R.omegaBar hq3) j.val)) hpow_eq.symm
            rw [hij', R.pow_add, ← R.mul_assoc] at hmul
            have hcancel : R.mul hq0 (R.pow hq1 (R.omegaBar hq3) j.val)
                                     (R.pow hq1 (R.omega hq3) j.val) = R.one hq1 := by
              rw [R.mul_comm, ← R.mul_pow hq1, R.omega_mul_omegaBar hq3, R.one_pow]
            rw [hcancel, R.one_mul] at hmul
            exact hmul.symm
          exact absurd h1 (hno_small (i.val - j.val) (by omega) (by omega))
        · exact Fin.ext (by omega)
    have hbound : 2 ^ p ≤ q * q - 1 := pigeonhole f hfinj
    omega

end MersenneLLSound
