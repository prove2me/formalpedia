-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.constant_wave_corollary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:35:44.779068+00:00
-- url     : https://prove2.me/submissions/5aecfb4b-4259-49e6-9e0d-07e40e6ecf0c

import Definitions.hex_03.hex_ff.Def_Formalism_HermitianCurvature_LowerBlockNormalisedBoundFromComponents
import Definitions.hex_05.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameIntegralJacobian
import Theorems.hex_79.hex_c9.Thm_Formalism_FourierDecayAlt_P_FrameIntegralJacobian_corAConstWave_ok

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
theorem _root_.solution : Formalism.FourierDecayAlt.PairingProductCorollary.CorAConstWave := Formalism.FourierDecayAlt.P.FrameIntegralJacobian.corAConstWave_ok
end Formalism.FourierDecayAlt.P
