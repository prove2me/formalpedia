-- Prove2me | solution 1 for GlobalTheory.EigenSplit.eigenSub_toModuleEnd_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:08.198582+00:00
-- url     : https://prove2.me/submissions/62923ac4-7d68-4baa-be06-4ba4f24afea3

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Theorems.hex_43.hex_5b.Thm_GlobalTheory_EigenSplit_baseChangeAction_toModuleEnd_apply
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_EigenSplit_tensorAction_baseChangeAction_toModuleEnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E] {K : Type} [CommRing K]
variable {ι : Type} [DecidableEq ι] {τ : ι → 𝓞 E →+* K}
namespace GlobalTheory.EigenSplit
theorem _root_.solution (h : IsSplitting τ) (i : ι) :
    eigenSub (baseChangeAction K (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E)))
      (τ i) = Submodule.span K {idem h i} := by
  apply le_antisymm
  · intro x hx
    have h1 := tensorAction_of_mem (σ := τ) hx (idem h i)
    rw [tensorAction_baseChangeAction_toModuleEnd, splitMap_idem, Pi.single_eq_same, one_smul,
      mul_comm, mul_idem] at h1
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_eigenSub.2 fun a => by rw [baseChangeAction_toModuleEnd_apply, one_tmul_mul_idem]
end GlobalTheory.EigenSplit
