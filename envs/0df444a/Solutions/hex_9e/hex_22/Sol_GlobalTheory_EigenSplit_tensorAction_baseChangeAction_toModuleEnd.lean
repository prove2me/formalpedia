-- Prove2me | solution 1 for GlobalTheory.EigenSplit.tensorAction_baseChangeAction_toModuleEnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:05.195971+00:00
-- url     : https://prove2.me/submissions/05eef7d3-4d06-435c-8ec1-bf0d518c32a2

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Theorems.hex_43.hex_5b.Thm_GlobalTheory_EigenSplit_baseChangeAction_toModuleEnd_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E] {K : Type} [CommRing K]
namespace GlobalTheory.EigenSplit
theorem _root_.solution (t x : K ⊗[ℤ] 𝓞 E) :
    tensorAction (baseChangeAction K
      (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) t x = t * x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    rw [tensorAction_tmul, baseChangeAction_toModuleEnd_apply, ← smul_mul_assoc,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add s t hs ht => simp [add_mul, hs, ht]
end GlobalTheory.EigenSplit
