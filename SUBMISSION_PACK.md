# Release record for v1.0.0

This is a local submission kit. The identifiers below are the intended repository and tag. No DOI is assigned in these files.

## Metadata for all three destinations

| Field | Value |
|---|---|
| Title | Squarefree Level of Distribution 3/20 for Fouvry–Iwaniec Primes and Squarefree P5 Representations of Large Even Integers |
| Creator | Huang, Haozun |
| ORCID | [0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400) |
| Version | 1.0.0 |
| Manuscript date | 2026-12-22 |
| Language and type | English, preprint |
| MSC 2020 | 11N13, 11N36, 11P32, 11N32, 11R44 |
| Keywords | Fouvry–Iwaniec primes, Gaussian primes, Bombieri–Vinogradov theorem, squarefree moduli, level of distribution, weighted sieve, almost primes |
| Manuscript license | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| Code and numerical certificate | [MIT](LICENSE) |

## Abstract

For the Fouvry–Iwaniec primes $p=u^2+k^2$ with $u$ prime, we obtain a Bombieri–Vinogradov theorem at every level below $3/20$ over all odd squarefree moduli and a common residue class. The argument lifts the small-modulus estimate of OurGoldbachProofs, Theorem A, by comparing two congruences on each Gaussian line. With the finite-order Hecke consequence of *The extended Riemann hypothesis for Dedekind zeta functions*, we represent every sufficiently large even integer $X$ as $p+n$ with $n>1$ squarefree, having at most five prime factors, all at least $X^{2353/100000}$. The same bound holds for a fixed nonzero even shift of $p$. The proof separates low frequencies before applying a geometric estimate for primitive directions. Its short-direction argument extends rational relations from a dense segment to a full line. We also locate the critical levels for a single-marker family of Richert weights.

## Local acceptance

1. Run `python -I -B -X utf8 verify.py --require-zip` beside the archive. The last line must begin with `PASS`.
2. Review the scope of the two external inputs in Section 1.2, the common residue in Theorem 1.1 and the sign of the shift in Corollary 1.3.
3. Preserve file bytes and LF line endings. The distribution ZIP contains its own payload manifest. The adjacent SHA256SUMS covers that ZIP as well. Recompute both manifests after any change.

## GitHub

Use owner `u5n`, repository `fi-primes-level-three-twentieths-p5`, branch `main`, tag `v1.0.0`. Use the title above as the release name. The README links to the PDF first. For a source tree use the contents of the source ZIP, including its own SHA256SUMS. For the release assets use the external files below in order.

1. [FI-Primes-Level-Three-Twentieths-P5-1.0.0.pdf](FI-Primes-Level-Three-Twentieths-P5-1.0.0.pdf)
2. [FI-Primes-Level-Three-Twentieths-P5-1.0.0-source.zip](FI-Primes-Level-Three-Twentieths-P5-1.0.0-source.zip)
3. [SHA256SUMS](SHA256SUMS)

Release summary for copying

> A squarefree level of distribution below 3/20 for Fouvry–Iwaniec primes, with squarefree five-factor representations of every sufficiently large even integer, fixed shifts and a rational certificate for single-marker thresholds. Section 1.2 specifies the small-modulus and finite-order Hecke inputs.

## Zenodo

Use the preprint metadata and abstract above. Put the PDF first and attach the source ZIP. If supplying the outer checksum file as well, readers can check the ZIP against its entry before extracting the remaining files. Identify the code license separately in the description. Cross-link the tagged repository once its public URL exists. Keep the version DOI and concept DOI distinct in any subsequent citation update.

## Hexagon

Use [main.tex](main.tex) as the single LaTeX source. The bibliography is inline. No external figures, styles or bibliography files are needed. Select number theory and supply the PDF, title, author, ORCID, abstract and manuscript license above. Use the same version metadata for the data attachment.

## Suggested citation

Haozun Huang (2026). *Squarefree Level of Distribution 3/20 for Fouvry–Iwaniec Primes and Squarefree P5 Representations of Large Even Integers*. Preprint, version 1.0.0. [Machine-readable citation](CITATION.cff).
