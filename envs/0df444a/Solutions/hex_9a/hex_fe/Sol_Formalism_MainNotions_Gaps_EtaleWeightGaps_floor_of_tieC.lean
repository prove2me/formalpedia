-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.floor_of_tieC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:19.401607+00:00
-- url     : https://prove2.me/submissions/ff2a8c60-2d74-448f-8c3e-7a1befff3db6

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Theorems.hex_69.hex_1f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sixteen_le_rdE_of_parA
import Theorems.hex_62.hex_57.Thm_Formalism_BasicNotions_D7_eight_le_f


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR CA : ℝ}
    (ht : TieC K H Ch Ah Cq Aq C2 A2 CR) (hp : ParA large₂ CA) :
    D.host.rdE ^ 2 / (4 * (D.R.f : ℝ)) ≤ WeightFamilies.RRv D CR := by
  have hr : 1 ≤ D.host.rdE := by linarith [sixteen_le_rdE_of_parA hp]
  obtain ⟨-, -, -, -, -, h4, -⟩ := ht
  rw [h4]
  unfold WeightFamilies.RRv
  have e : D.host.rdE ^ (7 : ℝ) = D.host.rdE ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast D.host.rdE 7
  rw [e]
  have hf' : (8 : ℝ) ≤ (D.R.f : ℝ) := by exact_mod_cast D.eight_le_f
  have h27 : D.host.rdE ^ 2 ≤ D.host.rdE ^ 7 := pow_le_pow_right₀ hr (by norm_num)
  have h0 : 0 ≤ D.host.rdE ^ 2 := by positivity
  calc D.host.rdE ^ 2 / (4 * (D.R.f : ℝ)) ≤ D.host.rdE ^ 2 := div_le_self h0 (by linarith)
    _ ≤ D.host.rdE ^ 7 := h27
end Formalism.MainNotions.Gaps.EtaleWeightGaps
