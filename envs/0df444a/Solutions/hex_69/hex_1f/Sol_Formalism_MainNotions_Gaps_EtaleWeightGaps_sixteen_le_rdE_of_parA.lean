-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.sixteen_le_rdE_of_parA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:29.078221+00:00
-- url     : https://prove2.me/submissions/5e0b8c92-1520-4ac6-a9c9-20b4fba212ae

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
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
theorem _root_.solution {large₂ : SizeData₂ D} {CA : ℝ} (h : ParA large₂ CA) : 16 ≤ D.host.rdE := by
  have hr : 2 * (D.R.f : ℝ) * D.R.m ≤ D.host.rdE := h.2.2.2.2.2.2.2.2.2
  have hf' : (8 : ℝ) ≤ (D.R.f : ℝ) := by exact_mod_cast D.eight_le_f
  have hm' : (1 : ℝ) ≤ (D.R.m : ℝ) := by
    have : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
    exact_mod_cast this
  nlinarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps
