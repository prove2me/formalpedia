-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.highestWeightVector_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:43:25.484448+00:00
-- url     : https://prove2.me/submissions/75b170c6-aa04-4c34-99fe-f85fec0e0b3f

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Theorems.hex_a0.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (k : ℕ) (a : Fin n) :
    0 ≤ kirrPs k (Pi.single a (1 : ℝ)) ∧ kirrPs k (Pi.single a (1 : ℝ)) ≤ 1 := by
  rw [partialSum_single]
  split_ifs <;> norm_num
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
