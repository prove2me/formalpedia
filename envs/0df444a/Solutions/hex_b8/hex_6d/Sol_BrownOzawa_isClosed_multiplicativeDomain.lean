-- Prove2me | solution 1 for BrownOzawa.isClosed_multiplicativeDomain
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:08:36.465844+00:00
-- url     : https://prove2.me/submissions/88cc1d08-cd1b-428b-8547-850823e5b484

import Definitions.hex_6f.hex_34.Def_BrownOzawa_Schwarz
import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

/-!
# The Schwarz inequality and multiplicative domains (Brown–Ozawa, Proposition 1.5.7)

Let `φ : A → 𝔹(H)` be a contractive completely positive (c.c.p.) map on a unital C⋆-algebra.

* `BrownOzawa.schwarz`: `φ(a)⋆ φ(a) ≤ φ(a⋆ a)` (the Schwarz inequality).
* `BrownOzawa.map_mul_left_of_eq`, `BrownOzawa.map_mul_right_of_eq`: the bimodule property. If
  `φ(a⋆a) = φ(a)⋆φ(a)` then `φ(ba) = φ(b)φ(a)` for every `b`, and if `φ(aa⋆) = φ(a)φ(a)⋆` then
  `φ(ab) = φ(a)φ(b)`.
* `BrownOzawa.multiplicativeDomain`: the multiplicative domain
  `A_φ = {a | φ(a⋆a) = φ(a)⋆φ(a) ∧ φ(aa⋆) = φ(a)φ(a)⋆}` is a C⋆-subalgebra of `A` (a closed
  non-unital ⋆-subalgebra), on which `φ` is multiplicative (Definition 1.5.8).

The book states the result for `φ : A → B` with `B` any C⋆-algebra, and reduces to `B ⊆ 𝔹(H)`
through a faithful representation. Here `B = 𝔹(H)`. Contractivity is assumed in the form
`‖φ 1‖ ≤ 1`, which is equivalent by `norm_toContinuousLinearMap`.

The proof follows the book: with the Stinespring dilation `(π, K, V)`, `‖V‖ ≤ 1` and
`φ(a⋆a) - φ(a)⋆φ(a) = (π(a)V)⋆ (1 - VV⋆) (π(a)V)`.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

/-! ### Two facts about contractions -/

section Contraction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]





end Contraction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (φ : A →CP (H →L[ℂ] H))















/-! ### The multiplicative domain -/



variable {φ}



variable (hφ : ‖φ 1‖ ≤ 1)
include hφ

end BrownOzawa
end

/-!
# The Schwarz inequality and multiplicative domains (Brown–Ozawa, Proposition 1.5.7)

Let `φ : A → 𝔹(H)` be a contractive completely positive (c.c.p.) map on a unital C⋆-algebra.

* `BrownOzawa.schwarz`: `φ(a)⋆ φ(a) ≤ φ(a⋆ a)` (the Schwarz inequality).
* `BrownOzawa.map_mul_left_of_eq`, `BrownOzawa.map_mul_right_of_eq`: the bimodule property. If
  `φ(a⋆a) = φ(a)⋆φ(a)` then `φ(ba) = φ(b)φ(a)` for every `b`, and if `φ(aa⋆) = φ(a)φ(a)⋆` then
  `φ(ab) = φ(a)φ(b)`.
* `BrownOzawa.multiplicativeDomain`: the multiplicative domain
  `A_φ = {a | φ(a⋆a) = φ(a)⋆φ(a) ∧ φ(aa⋆) = φ(a)φ(a)⋆}` is a C⋆-subalgebra of `A` (a closed
  non-unital ⋆-subalgebra), on which `φ` is multiplicative (Definition 1.5.8).

The book states the result for `φ : A → B` with `B` any C⋆-algebra, and reduces to `B ⊆ 𝔹(H)`
through a faithful representation. Here `B = 𝔹(H)`. Contractivity is assumed in the form
`‖φ 1‖ ≤ 1`, which is equivalent by `norm_toContinuousLinearMap`.

The proof follows the book: with the Stinespring dilation `(π, K, V)`, `‖V‖ ≤ 1` and
`φ(a⋆a) - φ(a)⋆φ(a) = (π(a)V)⋆ (1 - VV⋆) (π(a)V)`.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

/-! ### Two facts about contractions -/

section Contraction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end Contraction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (φ : A →CP (H →L[ℂ] H))

/-! ### The multiplicative domain -/

variable {φ}

variable (hφ : ‖φ 1‖ ≤ 1)
include hφ
theorem solution :
    IsClosed (multiplicativeDomain φ hφ : Set A) := by
  have hc : Continuous φ := (toContinuousLinearMap φ).continuous
  refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_) <;> fun_prop
