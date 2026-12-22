# Squarefree Level of Distribution 3/20 for Fouvry–Iwaniec Primes and Squarefree P5 Representations of Large Even Integers

[Read the paper, 27 pages](01-FI-Primes-Level-Three-Twentieths-P5-1.1.0.pdf) · [LaTeX](main.tex) · [Citation](CITATION.cff) · [Versioned files](https://github.com/u5n/fi-primes-level-three-twentieths-p5/releases/tag/v1.1.0)

**Haozun Huang** · [ORCID 0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400) · 23 December 2026 · Version 1.1.0

A Fouvry–Iwaniec prime here is a distinct prime $p=u^2+k^2$ with $u$ a positive prime and $k$ a positive integer. The residue in the distribution theorem is fixed across the modulus sum. The endpoint can vary with the modulus.

| Citation | Inputs | Conclusion | Verification files |
|---|---|---|---|
| Theorem 1.1 | [OurGoldbachProofs, Theorem A](https://github.com/OurGoldbachProofs/anon-manuscript/blob/00255403d54522aa41504ee15499d77c47e9b096/12-fouvry-iwaniec-bombieri-vinogradov-and-artin/paper/main.tex) at $1/50$ | Every $\theta<3/20$ for odd squarefree moduli, with fixed divisor weights | [`geometry` and `block_checks`](verify.py), [`blockCover` and `fibreCount`](FI4Audit.lean) |
| Theorem 1.2 | Theorem 1.1 and the critical-line assertion for finite-order Hecke characters of $\mathbb Q(i)$ | Every sufficiently large even $X=p+n$. The complement $n>1$ is squarefree with at most five prime factors, all at least $X^{2353/100000}$. | [`direct_midpoint`](verify.py), [`allEvenFromMass`](FI4Audit.lean) |
| Corollary 1.3 | Same inputs as Theorem 1.2 | Each fixed nonzero even shift $p+a$ obeys the same factor conditions for many $p\le X$. Its local class is $-a$. | [`block_checks`](verify.py), [`countP5`](FI4Audit.lean) |
| Theorem 1.4 | The cost in (1.5)–(1.6) | $0.14970<D_5<0.14971$, $0.23846<D_4<0.23847$, $0.353214<D_3<0.35322$ for these weights | [`all_thresholds`](verify.py), [2,685 closed boxes](threshold_boxes.tsv) |

## Cite this version

```bibtex
@misc{Huang2026FISquarefree,
  author  = {Huang, Haozun},
  title   = {Squarefree Level of Distribution 3/20 for {Fouvry--Iwaniec} Primes and Squarefree {$P_5$} Representations of Large Even Integers},
  year    = {2026},
  version = {1.1.0},
  note    = {Preprint, 23 December 2026},
  url     = {https://github.com/u5n/fi-primes-level-three-twentieths-p5/tree/v1.1.0}
}
```

The [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25529624) covers all versions. The [original preprint](https://doi.org/10.5281/zenodo.25529625) has the same theorem numbers. This revision identifies the two analytic inputs before the results and explains the order of the spectral cutoffs, the line lifts and the choice of sieve parameters.

## Reproduce the calculations

Run `python -I -B -X utf8 verify.py` from the extracted source tree with Python 3.10 or later. The script uses the standard library. To verify the archive itself, place the PDF, ZIP and outer `SHA256SUMS` next to the extracted files, replacing the inner manifest with the outer one in that working copy. Then run `python -I -B -X utf8 verify.py --require-zip`.

The verifier checks rational bounds by two quadratures, the subdivision record and finite algebraic and local identities. The supplied Lean 4 source contains 19 statements. Only its checksum enters the Python run. The analytic arguments are in the manuscript.

Run `pdflatex -halt-on-error -interaction=nonstopmode main.tex` three times in a separate working directory. The bibliography is inline.

## Contributor statement and licenses

I chose the broad direction of this research and understand the work at that level. AI systems wrote the manuscript. Multiple AI agents reviewed the arguments, and scripts checked selected numerical and algebraic claims. I did not personally verify the technical mathematical derivations. I take responsibility for this submission.

The [manuscript](LICENSE-paper.txt) is licensed under CC BY 4.0. The [code and numerical certificate](LICENSE) are licensed under MIT.
