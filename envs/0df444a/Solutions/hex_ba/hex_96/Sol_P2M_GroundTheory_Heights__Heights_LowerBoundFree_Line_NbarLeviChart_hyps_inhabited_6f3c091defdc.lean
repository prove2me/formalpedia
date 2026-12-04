-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_NbarLeviChart_hyps_inhabited_6f3c091defdc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:39:54.314748+00:00
-- url     : https://prove2.me/submissions/4cc32ec6-2e90-4ca2-b2cc-3eee0d7225ca

import Mathlib
import Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
import Theorems.hex_87.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isConeTangent_velL_b462662a8a49
import Theorems.hex_59.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93
import Theorems.hex_7c.hex_df.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413
import Theorems.hex_b2.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_hyps_of_setting_aedb5ca6dffa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace Line.NbarLeviChart
theorem _root_.solution :
    ∃ t : ℝ, 0 < t ∧ (Line.projLineComponentSetting Line.zeroSystem Line.zero_hII).M.atlas.Smooth
      ((Line.projLineComponentSetting Line.zeroSystem Line.zero_hII).S.regWeight t) ∧
    Line.discL 0 ∈ mcPts (mCoordIdeal (Line.lineData Line.zeroSystem Line.zero_hII).y) ∧
    IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (Line.lineData Line.zeroSystem Line.zero_hII).y)
      (Line.discL 0) Line.velL ∧
    ∃ k : Fin (Line.projLineComponentSetting Line.zeroSystem Line.zero_hII).S.R.N,
      (Line.projLineComponentSetting Line.zeroSystem Line.zero_hII).M.proj (Line.discL 0) ∈
        (Line.projLineComponentSetting Line.zeroSystem Line.zero_hII).S.R.mid k := by
  obtain ⟨t, -, ht, hs, -⟩ := NbarChartSemipos.hyps_of_setting (Line.projLineComponentSetting Line.zeroSystem Line.zero_hII) one_pos
  exact ⟨t, ht, hs, Line.discL_mem 0, Line.isConeTangent_velL, (0 : Fin 2), Line.projL_discL_mem_mid⟩
end Line.NbarLeviChart
end GroundTheory.Heights₂.Heights.LowerBoundFree
