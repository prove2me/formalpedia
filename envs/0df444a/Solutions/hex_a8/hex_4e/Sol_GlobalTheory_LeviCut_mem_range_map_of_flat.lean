-- Prove2me | solution 1 for GlobalTheory.LeviCut.mem_range_map_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:34.093494+00:00
-- url     : https://prove2.me/submissions/79785cde-392d-450e-a838-56b6f45215ae

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution {M1 M2 : Type} [AddCommGroup M1] [AddCommGroup M2]
    (N1 : Submodule ℤ M1) (N2 : Submodule ℤ M2) [Module.Flat ℤ (M2 ⧸ N2)] (z : M1 ⊗[ℤ] M2)
    (h1 : z ∈ LinearMap.range (LinearMap.lTensor M1 N2.subtype))
    (h2 : z ∈ LinearMap.range (LinearMap.rTensor M2 N1.subtype)) :
    z ∈ LinearMap.range (TensorProduct.map N1.subtype N2.subtype) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, rfl⟩ := h2
  have hw : LinearMap.lTensor N1 N2.mkQ w = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := M2 ⧸ N2) N1.subtype N1.injective_subtype
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, ← hu, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : N2.mkQ ∘ₗ N2.subtype = 0 := by ext x; simp
    rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨w', hw'⟩ := (lTensor_exact N1 (LinearMap.exact_subtype_mkQ N2) N2.mkQ_surjective w).1 hw
  refine ⟨w', ?_⟩
  rw [← hw', ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
end GlobalTheory.LeviCut
