-- Prove2me | solution 1 for UpperTheory.V.Af.restrictScalarsHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:58.812953+00:00
-- url     : https://prove2.me/submissions/e3fc59b7-413c-4006-bc58-d9bfbe9f7be7

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer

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
theorem solution (h : Function.Surjective (algebraMap F₀ F₁)) :
    Function.Surjective (AlgEquiv.restrictScalarsHom F₀ : G F₁ Ω →* G F₀ Ω) := by
  exact fun σ =>
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
    obtain ⟨y, rfl⟩ := h x
    rw [← IsScalarTower.algebraMap_apply]
    exact σ.commutes y, rfl⟩
