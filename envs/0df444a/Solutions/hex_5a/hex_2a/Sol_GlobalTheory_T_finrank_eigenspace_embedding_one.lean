-- Prove2me | solution 1 for GlobalTheory.T.finrank_eigenspace_embedding_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:27:44.205329+00:00
-- url     : https://prove2.me/submissions/524e27ac-1b87-4810-a660-3f9d5132141b

import Mathlib
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_EigenSplit_finrank_eigenSub_toModuleEnd_eq_one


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E V : Type} [Field E] [NumberField E] [CommRing V] [IsDomain V] [ValuationRing V] [CharZero V]
    {ι : Type} [Fintype ι] (σ : ι → 𝓞 E →+* V), Function.Injective σ →
    Fintype.card ι = Module.finrank ℚ E → ∀ i₀ : ι,
    Module.finrank V (eigenSub (baseChangeAction V (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) (σ i₀)) = 1 := by
  first | exact @GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one | exact GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one | (intros; apply GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one <;> assumption)
end _root_.GlobalTheory.T
