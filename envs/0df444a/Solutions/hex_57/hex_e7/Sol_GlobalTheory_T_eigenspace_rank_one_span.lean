-- Prove2me | solution 1 for GlobalTheory.T.eigenspace_rank_one_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:08.795977+00:00
-- url     : https://prove2.me/submissions/dfa916af-31ea-492b-b414-35f9e54c8548

import Mathlib
import Definitions.hex_25.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpan
import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
import Theorems.hex_97.hex_90.Thm_GlobalTheory_EigenSplit_eigenSub_eq_range_tensorAction_of_le_span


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
theorem _root_.solution : ∀ {O R Λ : Type} [CommRing O] [CommRing R] [AddCommGroup Λ] [Module O Λ] [Module.Finite O Λ]
    [Module.Projective O Λ] (χ : O →+* R) (e : R ⊗[ℤ] O),
    e ∈ eigenSub (baseChangeAction R (Module.toModuleEnd ℤ O : O →+* Module.End ℤ O)) χ →
    eigenSub (baseChangeAction R (Module.toModuleEnd ℤ O : O →+* Module.End ℤ O)) χ ≤ Submodule.span R {e} →
    eigenSub (baseChangeAction R (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ)) χ
      = LinearMap.range (tensorAction (baseChangeAction R (Module.toModuleEnd ℤ Λ : O →+* Module.End ℤ Λ)) e) := by
  first | exact @GlobalTheory.EigenSplit.eigenSub_eq_range_tensorAction_of_le_span | exact GlobalTheory.EigenSplit.eigenSub_eq_range_tensorAction_of_le_span | (intros; apply GlobalTheory.EigenSplit.eigenSub_eq_range_tensorAction_of_le_span <;> assumption)
end _root_.GlobalTheory.T
