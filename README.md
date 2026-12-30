# Math

Machine-checked proofs and computational number theory records from [TBC Research](https://tbcresearch.org). Every result in this repository is self-contained, reproducible, and verified from first principles.

## Projects

| Project | Summary | Archive / Verification |
| --- | --- | --- |
| [`spsp-k500-lean/`](./spsp-k500-lean/) | Machine-checked proof of the strongest known prime imposter, verified from first principles in Lean with no external libraries. | Pure Lean kernel + fresh replay |
| [`spsp-k500-record/`](./spsp-k500-record/) | The record prime imposter itself, with full primality certificates, independent verifiers, and archival data. | [Zenodo DOI 10.5281/zenodo.25775521](https://doi.org/10.5281/zenodo.25775521) |
| [`m32-lean4-pure-kernel/`](./m32-lean4-pure-kernel/) | Machine-checked primality proof of the 32nd Mersenne prime, verified from first principles in Lean with no external libraries. | Pure Lean kernel |

## Verifying Locally

Each subdirectory is a self-contained project with its own README, checksums, and verification script. Enter any project folder and follow its README to reproduce the proof or check the certificates independently.

## License

MIT License. See [LICENSE](./LICENSE).
