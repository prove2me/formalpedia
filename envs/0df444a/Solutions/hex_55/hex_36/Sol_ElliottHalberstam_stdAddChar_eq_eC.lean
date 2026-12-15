-- Prove2me | solution 1 for ElliottHalberstam.stdAddChar_eq_eC
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:37:58.048958+00:00
-- url     : https://prove2.me/submissions/48cb6afd-a176-4ed0-adfb-f339d51e81aa

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

/-!
# The large sieve for Dirichlet characters

The multiplicative form of the large sieve inequality:

`∑_{q ≤ Q} (q/φ(q)) ∑*_{χ mod q} |∑_{n < N} a_n χ(M + n)|² ≤ (4N + 5Q² + 4) ∑_{n < N} |a_n|²`,

where `∑*` runs over the primitive Dirichlet characters mod `q` (`largeSieve_characters`).

It follows from the additive large sieve (`largeSieve`) in three steps:

* the Farey fractions `b/q`, `q ≤ Q`, `(b, q) = 1`, are `1/Q²`-separated mod `1`
  (`farey_spaced`), so the additive large sieve applies to them (`largeSieve_farey`);
* for a primitive character `χ` mod `q`, the Gauss sum `τ(χ)` has `|τ(χ)|² = q`
  (`norm_gaussSum_sq`) and `τ(χ) ∑_n a_n χ⁻¹(−c_n) = ∑_j χ(j) ∑_n a_n e(−j c_n / q)`
  (`gaussSum_mul_sum`);
* by orthogonality of characters, `∑_χ |∑_j χ(j) U(j)|² = φ(q) ∑_{j unit} |U(j)|²`
  (`sum_characters_normSq`).
-/

open Finset

namespace ElliottHalberstam

/-! ### Farey fractions -/











/-! ### Additive characters of `ZMod q` -/

section zmod

variable {q : ℕ} [NeZero q]









/-! ### Gauss sums of primitive characters -/







/-! ### Orthogonality of Dirichlet characters -/









/-! ### The large sieve for characters -/



end zmod





end ElliottHalberstam



open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem solution (b : ℕ) (m : ℤ) :
    ZMod.stdAddChar (-((b : ZMod q) * (m : ZMod q))) = eC ((m : ℝ) * (-(b : ℝ) / q)) := by
  have h : (-((b : ZMod q) * (m : ZMod q))) = ((-(b * m) : ℤ) : ZMod q) := by push_cast; ring
  rw [h, ZMod.stdAddChar_coe, eC]
  congr 1
  push_cast
  ring
