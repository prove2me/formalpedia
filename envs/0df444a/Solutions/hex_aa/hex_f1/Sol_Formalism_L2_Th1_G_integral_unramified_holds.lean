-- Prove2me | solution 1 for Formalism.L2.Th1.G.integral_unramified_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:55:30.049923+00:00
-- url     : https://prove2.me/submissions/222ec4fb-b8ce-4fa5-9c08-0c2f0c96ce93

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Theorems.hex_38.hex_20.Thm_Formalism_L2_Th1_G_InflationOneCocycles_jetsIn_half_sqSum
import Theorems.hex_39.hex_c4.Thm_Formalism_L2_Th1_G_InflationOneCocycles_mem_of_binomScalar
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_Th1_G_InflationOneCocycles_shapeAt_one
import Theorems.hex_40.hex_19.Thm_Formalism_DworkPowerSeriesWeights_intOp
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_71.hex_5a.Thm_Formalism_L2_Th1_G_cc_sqSum
import Theorems.hex_d2.hex_53.Thm_Formalism_L2_Th1_G_intAtD
import Theorems.hex_ac.hex_54.Thm_Formalism_L2_Th1_G_jetsIn_linSub
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_96.hex_75.Thm_Formalism_L2_Th1_G_jetsIn_mvExp
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open InflationOneCocycles
namespace Formalism.L2.Th1.G
theorem _root_.solution : IntUnram := by
  intro K _ _ _ l linv ph hF hu h1 hj O _ _ τ hE hB hN hA n m _ _ _ w hw δ hδ Th G hG hT
  obtain ⟨J, hJ, hJe⟩ := intAtD K l linv ph 1 hF hu h1 (shapeAt_one hF.1 hF.2.2 hj) O τ hE hB hN hA
    n m w hw δ hδ Th G hG hT
  have hq : JetsIn (unitBall K) (MvPowerSeries.C (jet l ph 2 / 2) * sqSum (fun j => τ (w j))) :=
    jetsIn_half_sqSum (hj 2 (by norm_num)) fun j => mem_of_binomScalar (hB (w j) (hw j))
  have c0 : MvPowerSeries.constantCoeff
      (-(MvPowerSeries.C (jet l ph 2 / 2) * sqSum (fun j => τ (w j)))) = 0 := by
    rw [map_neg, map_mul, cc_sqSum, mul_zero, neg_zero]
  have key : JetsIntegral Th := by
    rw [hJe]
    exact jetsIn_mul (R := unitBall K) (jetsIn_mvExp c0 (jetsIn_neg hq)) hJ
  refine ⟨key, fun ν _ A hAx P hP => ?_⟩
  exact Formalism.DworkPowerSeriesWeights.intOp K ν _ (jetsIn_linSub (R := unitBall K) hAx key) P hP
end Formalism.L2.Th1.G
