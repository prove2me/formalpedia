-- Prove2me | solution 1 for Formalism.L2.Th1.B.Crv.curve_two_torsion_odd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:20:09.38589+00:00
-- url     : https://prove2.me/submissions/cc61742f-09fe-4ddb-9fc8-8274ea79586a

import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_79.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SigmaOneCocycleShifted
import Definitions.hex_89.hex_40.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_MultiplicationBiadditiveHolds
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_e2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormHalfB2SubTwoTorsionLeOne
import Theorems.hex_25.hex_14.Thm_Formalism_L2_Th1_B_Crv_two_torsion_x_root_of_cubic
import Theorems.hex_ca.hex_fd.Thm_Formalism_L2_Th1_B_Crv_norm_kap
import Theorems.hex_7c.hex_bd.Thm_Formalism_L2_Th1_B_Crv_norm_half_b2_sub_two_torsion_le_one
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_4e.hex_d3.Thm_Formalism_L2_Th1_B_Cor_even_phi_simeq_odd_phi
import Theorems.hex_89.hex_81.Thm_Formalism_L2_Th1_B_Cor_sigma_one_cocycle_shifted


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
theorem _root_.solution : CurveTwoOdd := by
  intro K _ _ _ W s2 xT yT hW hE h2 hx hy h2u
  obtain ⟨hF, hi, -⟩ := bridgeLaw K W hW
  have hC := bridgeCurve K W hW
  have hP := bridgeWp K W
  have he := two_torsion_x_root_of_cubic W xT yT hE h2
  have hc := norm_half_b2_sub_two_torsion_le_one W xT hx
  have hk := norm_kap W xT yT hW h2 hx hy
  exact ⟨Cor.even_phi_simeq_odd_phi K (g₂ W) (g₃ W) s2 (W.b₂ / 12) (e1W W xT) (wpReg W) (logSer W)
      (iSer W) (xS W) (fgl W) hP he hF hC hc h2u,
    Cor.sigma_one_cocycle_shifted K (g₂ W) (g₃ W) s2 (W.b₂ / 12) (e1W W xT) (wpReg W) (logSer W)
      (iSer W) (xS W) (fgl W) hP he hF hi hC hc hk h2u⟩
end Formalism.L2.Th1.B.Crv
