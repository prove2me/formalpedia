-- Prove2me | solution 1 for GlobalTheory.T.exists_absoluteValue_completeSpace_of_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:23.455011+00:00
-- url     : https://prove2.me/submissions/cd5cb156-7325-4dfb-bcdf-bd441504bc1e

import Mathlib
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvr
import Mathlib
import Definitions.hex_f7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvrStatement
import Theorems.hex_27.hex_58.Thm_GlobalTheory_KLC_exists_absoluteValue_completeSpace_of_isDiscreteValuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K], ∃ f : AbsoluteValue K ℝ, IsNonarchimedean f ∧ f.IsNontrivial ∧ (∀ x : K, f x ≤ 1 ↔ x ∈ Set.range (algebraMap R K)) ∧ CompleteSpace (WithAbs f) := by
  first | exact @GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing | exact GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing | (intros; apply GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing <;> assumption)
end _root_.GlobalTheory.T
