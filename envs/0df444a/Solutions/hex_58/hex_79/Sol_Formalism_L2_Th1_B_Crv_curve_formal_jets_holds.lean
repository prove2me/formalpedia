-- Prove2me | solution 1 for Formalism.L2.Th1.B.Crv.curve_formal_jets_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:55:10.383561+00:00
-- url     : https://prove2.me/submissions/6f4e90fa-eb2c-4670-912d-dddd0f6222e3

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
import Theorems.hex_4c.hex_05.Thm_Formalism_L2_Th1_B_Cor_jets_of_odd_parallelogram_phi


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
theorem _root_.solution : CurveJets := by
  intro K _ _ _ W s2 hW h2
  obtain ⟨hF, hi, -⟩ := bridgeLaw K W hW
  exact Cor.jets_of_odd_parallelogram_phi K (g₂ W) (g₃ W) s2 (W.b₂ / 12) (wpReg W) (logSer W) (iSer W) (xS W)
    (fgl W) (bridgeWp K W) hF hi (bridgeCurve K W hW) h2
end Formalism.L2.Th1.B.Crv
