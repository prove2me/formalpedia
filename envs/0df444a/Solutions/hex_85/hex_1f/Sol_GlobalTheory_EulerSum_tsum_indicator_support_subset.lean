-- Prove2me | solution 1 for GlobalTheory.EulerSum.tsum_indicator_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:59.586258+00:00
-- url     : https://prove2.me/submissions/d774d1a2-73c7-48e4-b206-e98ad9d8af1c

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_31.hex_60.Thm_GlobalTheory_EulerSum_ofFinset_injective
import Theorems.hex_ea.hex_63.Thm_GlobalTheory_EulerSum_support_ofFinset_subset
import Theorems.hex_60.hex_c1.Thm_GlobalTheory_EulerSum_mem_range_ofFinset
import Theorems.hex_ec.hex_fa.Thm_GlobalTheory_EulerSum_prod_ofFinset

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
theorem _root_.solution {R : Type} [CommSemiring R] [TopologicalSpace R]
    (f : I → X → R) (hf0 : ∀ v, f v 0 = 1) (S : Finset I) :
    ∑' l : I →₀ X, ({l : I →₀ X | l.support ⊆ S}.indicator (fun l => l.prod f) l) =
      ∑' y : S → X, ∏ i : S, f i (y i) := by
  refine ((ofFinset_injective S).tsum_eq ?_).symm.trans ?_
  · intro l hl
    by_contra h
    exact hl (Set.indicator_of_notMem (fun hs => h (mem_range_ofFinset S l hs)) _)
  · refine tsum_congr fun y => ?_
    rw [Set.indicator_of_mem (show ofFinset S y ∈ {l : I →₀ X | l.support ⊆ S} from
      support_ofFinset_subset S y), prod_ofFinset f hf0]
end GlobalTheory.EulerSum
