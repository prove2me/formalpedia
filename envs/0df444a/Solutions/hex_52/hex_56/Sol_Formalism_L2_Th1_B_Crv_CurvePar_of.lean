-- Prove2me | solution 1 for Formalism.L2.Th1.B.Crv.CurvePar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:44.037628+00:00
-- url     : https://prove2.me/submissions/561f4a95-5c27-49b8-ba5e-e0f711524a24

import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_79.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SigmaOneCocycleShifted
import Definitions.hex_89.hex_40.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_MultiplicationBiadditiveHolds
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_e2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormHalfB2SubTwoTorsionLeOne
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_25.hex_fd.Thm_Formalism_L2_Th1_B_diagTwo
import Theorems.hex_68.hex_3d.Thm_Formalism_L2_Th1_B_parO
import Theorems.hex_85.hex_89.Thm_Formalism_L2_Th1_B_phOEven


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Crv
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.L2.Th1.A (fgl iSer logSer wpReg g₂ g₃ IntModel xS bridgeWp bridgeLaw bridgeCurve)
namespace Formalism.L2.Th1.B.Crv
theorem _root_.solution (hM : MulSq) : CurvePar := by
  intro K _ _ _ W s2 hW
  obtain ⟨hF, hi, -⟩ := bridgeLaw K W hW
  have hC := bridgeCurve K W hW
  have hP := bridgeWp K W
  have hpar : Simeq (par (fgl W) (iSer W) (phW W s2)) 0 :=
    parO K (g₂ W) (g₃ W) s2 (W.b₂ / 12) (wpReg W) (logSer W) (iSer W) (xS W) (fgl W) hP hF hi hC
  refine ⟨hpar, ?_, ?_, ?_⟩
  · exact phOEven K s2 (wpReg W) (logSer W) (iSer W) hP.2.1 hF.2.2.1 hF.2.2.2.1 hi
  · exact (diagTwo K (fgl W) (logSer W) (iSer W) (phW W s2) hF hi hpar).2
  · exact hM K (fgl W) (logSer W) (iSer W) (phW W s2) hF hi hpar
end Formalism.L2.Th1.B.Crv
