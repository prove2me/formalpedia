-- Prove2me | solution 1 for BrownOzawa.IsNuclear.of_starAlgEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:02:40.839505+00:00
-- url     : https://prove2.me/submissions/d63f7bb3-201f-4195-8569-549a4a203bbd

import Definitions.hex_4b.hex_00.Def_BrownOzawa_NuclearConstructions
import Theorems.hex_34.hex_bc.Thm_BrownOzawa_IsNuclearMap_comp_left
import Theorems.hex_cc.hex_76.Thm_BrownOzawa_IsNuclearMap_comp_right
import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

end
end BrownOzawa
end

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
theorem solution (e : A ≃⋆ₐ[ℂ] B) (hA : IsNuclear A) : IsNuclear B := by
  have h := (hA.comp_left (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e)
    (fun a => NonUnitalStarAlgHom.norm_apply_le e a)).comp_right
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e.symm) (fun b => NonUnitalStarAlgHom.norm_apply_le e.symm b)
  have he : (⇑(CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e) ∘ id) ∘ ⇑(CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e.symm) =
      (id : B → B) := by
    funext b
    exact e.apply_symm_apply b
  rw [he] at h
  exact h
