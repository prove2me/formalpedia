-- Prove2me | solution 1 for GlobalTheory.Forms.glAction_mem_balForms_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:36.216962+00:00
-- url     : https://prove2.me/submissions/7c1f0372-b18e-401c-8807-be5dd3e19316

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]
namespace GlobalTheory.Forms
theorem _root_.solution (σ : O ≃+* O) (hσ : ∀ a, σ (star a) = star (σ a))
    (g : Y ≃ₗ[ℤ] Y) (hg : ∀ (a : O) y, g (a • y) = σ a • g y) {b : Bil Y A}
    (hb : b ∈ balForms S O Y A) : glAction S Y A g b ∈ balForms S O Y A := by
  refine ⟨glAction_mem_symForms g hb.1, hb.2.pullback_of_semilinear (S := S) σ.symm (fun a => ?_)
    g.symm.toLinearMap fun a y => ?_⟩
  · apply σ.injective
    rw [hσ, σ.apply_symm_apply, σ.apply_symm_apply]
  · apply g.injective
    simp [hg]
end GlobalTheory.Forms
