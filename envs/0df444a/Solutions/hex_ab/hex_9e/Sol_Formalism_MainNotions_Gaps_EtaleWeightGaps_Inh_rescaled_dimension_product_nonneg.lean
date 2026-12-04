-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.rescaled_dimension_product_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:34.809485+00:00
-- url     : https://prove2.me/submissions/f5ae2bfc-9253-4de1-862b-1e8ab745d860

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_11.hex_2c.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_Zb_nonneg__9e016c77c117
import Theorems.hex_eb.hex_c9.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lamStar_nonneg__8a831a9dbd07
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (large₂ : SizeData₂ D) {j : ℕ} (wL : WeightFamilies.Wt D j) :
    0 ≤ PI4 D j (1009 * Zb D large₂) (81 * Zb D large₂ ^ 2) * WeightFamilies.dimY D j * wL.size := by
  unfold PI4
  have := Zb_nonneg' large₂; have := lamStar_nonneg' D; have := WeightFamilies.Wt.one_le_size wL
  have h : 0 ≤ 5 * (1009 * Zb D large₂ + lamStar D) + 2 * (81 * Zb D large₂ ^ 2) / (WeightFamilies.dimY D j : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg h (Nat.cast_nonneg _)) (by linarith)
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
