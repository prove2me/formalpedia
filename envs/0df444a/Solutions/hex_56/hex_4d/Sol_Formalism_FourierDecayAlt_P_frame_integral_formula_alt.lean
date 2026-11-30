-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.frame_integral_formula_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:43:32.889255+00:00
-- url     : https://prove2.me/submissions/09c20382-b803-4774-9e77-ec5c0294e75a

import Definitions.hex_03.hex_ff.Def_Formalism_HermitianCurvature_LowerBlockNormalisedBoundFromComponents
import Definitions.hex_05.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameIntegralJacobian
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_FrameIntegralJacobian_frameIntegral_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.PairingProductCorollary.FrameIntegral := Formalism.FourierDecayAlt.P.FrameIntegralJacobian.frameIntegral_ok
end Formalism.FourierDecayAlt.P
