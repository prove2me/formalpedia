-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.wave_difference_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:12:16.673103+00:00
-- url     : https://prove2.me/submissions/0904c232-6536-4a25-8dc4-e24203ce0045

import Definitions.hex_87.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundOnEarlierRegion
import Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
import Theorems.hex_9d.hex_63.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_bound_on_earlier_region
import Theorems.hex_63.hex_88.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_waveDiffForm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBO.WaveDiffForm :=
  Formalism.FourierDecayAlt.P.StandardPairingDecay.waveDiffForm_of Formalism.FourierDecayAlt.P.StandardPairingDecay.bound_on_earlier_region
end Formalism.FourierDecayAlt.P
