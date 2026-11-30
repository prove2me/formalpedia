-- Prove2me | solution 1 for GlobalTheory.EulerSum.mem_range_ofFinset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:26.614488+00:00
-- url     : https://prove2.me/submissions/2cc63b25-505e-4baa-81f3-24ca8d5b0d69

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_EulerSum_ofFinset_apply
import Theorems.hex_ac.hex_1e.Thm_GlobalTheory_EulerSum_ofFinset_apply_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (S : Finset I) (l : I →₀ X) (hl : l.support ⊆ S) :
    l ∈ Set.range (ofFinset S) := by
  refine ⟨fun i => l i, ?_⟩
  ext i
  by_cases h : i ∈ S
  · exact ofFinset_apply S _ ⟨i, h⟩
  · rw [ofFinset_apply_of_notMem S _ h]
    exact (Finsupp.notMem_support_iff.1 (fun hi => h (hl hi))).symm
end GlobalTheory.EulerSum
