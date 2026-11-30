-- Prove2me | solution 1 for Formalism.L2.Th1.E.theta_from_phi_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:13.465631+00:00
-- url     : https://prove2.me/submissions/13a5e806-9830-4dde-9076-339fc0d79c5b

import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_51.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Series
import Definitions.hex_5b.hex_33.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ThetaFromPhiDerivative
import Theorems.hex_e1.hex_f7.Thm_Formalism_L2_Th1_E_Two_oneUnit_fExp_neg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_30.hex_7a.Thm_Formalism_L2_Th1_E_even_theta_half_period_in_model
import Theorems.hex_84.hex_05.Thm_Formalism_L2_Th1_E_shiftAnalyticW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
namespace Formalism.L2.Th1.E
theorem _root_.solution : ThetaZeroFromPhiDerivative := by
  intro l _ L ι W hU hW ω₀ hω hω2 hx hS s N hN hlN hs
  refine shiftAnalyticW l L ι W hU hW ω₀ hω hω2 hx ?_ s N hN hlN hs
  rw [even_theta_half_period_in_model l L ι W hU ω₀ hω hω2]
  exact Two.oneUnit_fExp_neg hS
end Formalism.L2.Th1.E
