-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Tied.thrX_le_gapY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:38:45.350658+00:00
-- url     : https://prove2.me/submissions/dab35cf9-46c6-47b1-b4ed-a0fdb46b1e47

import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Definitions.hex_65.hex_8a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GapSizes
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_4e.hex_db.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FamilyThroughDiscreteSeries
import Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Theorems.hex_f6.hex_3b.Thm_CompanionTheory_WaveGrid_Tied_pow_four_le_rpow_nine_halves
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Tied
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.Pf.BesselExpansion Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
variable {k r : ℕ}
namespace CompanionTheory.WaveGrid.Tied
theorem _root_.solution (k r : ℕ) : thrX k r ≤ gapY k r := by
  unfold thrX gapY
  have h1 : ((r : ℝ) + 1) ^ 4 ≤ ((2 * r + 2 : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) 4
  have e : ((2 * r + k + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + k + 1 := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (h1.trans (pow_four_le_rpow_nine_halves r)) (by positivity)
end CompanionTheory.WaveGrid.Tied
