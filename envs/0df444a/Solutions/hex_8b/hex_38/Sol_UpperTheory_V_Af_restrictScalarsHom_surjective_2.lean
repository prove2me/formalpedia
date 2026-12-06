-- Prove2me | solution 2 for UpperTheory.V.Af.restrictScalarsHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:47:18.925793+00:00
-- url     : https://prove2.me/submissions/b3d78727-7c1b-4163-8ae4-bb41e916ffd0

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F₀ F₁ Ω : Type} [Field F₀] [Field F₁] [Field Ω] [Algebra F₀ F₁] [Algebra F₀ Ω] [Algebra F₁ Ω]
  [IsScalarTower F₀ F₁ Ω]
namespace UpperTheory.V.Af
theorem _root_.solution (h : Function.Surjective (algebraMap F₀ F₁)) :
    Function.Surjective (AlgEquiv.restrictScalarsHom F₀ : G F₁ Ω →* G F₀ Ω) := fun σ =>
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
    obtain ⟨y, rfl⟩ := h x
    rw [← IsScalarTower.algebraMap_apply]
    exact σ.commutes y, rfl⟩
end UpperTheory.V.Af
