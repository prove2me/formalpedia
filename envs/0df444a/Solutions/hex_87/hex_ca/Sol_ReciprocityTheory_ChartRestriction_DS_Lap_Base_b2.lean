-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:28:14.7001+00:00
-- url     : https://prove2.me/submissions/fe38e81e-42d3-4fe2-b74c-7171e836f57f

import Definitions.hex_5e.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_DoubleSumDiagSplit
import Definitions.hex_65.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall
import Theorems.hex_37.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_one_le_highestWeightBoundConst
import Theorems.hex_19.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_highest_weight_datum_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : HighestWeightVectorUniformBounds := by
  intro n ε d Λ₀
  refine ⟨highestWeightBoundConst ε d Λ₀, le_trans zero_le_one (one_le_highestWeightBoundConst ε d Λ₀), ?_⟩
  intro t ht M _ _ E lam w hw hΛ
  exact highest_weight_datum_bounds ht hw hΛ
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
