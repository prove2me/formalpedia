-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.ptie_levTransportHer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:39:47.363501+00:00
-- url     : https://prove2.me/submissions/f72daf0f-9685-42bd-920c-d227aeb1a162

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_71.hex_1d.Thm_Formalism_FourierDecayAlt_P_PTieH_levTransportHer_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PTie.JFScale → Formalism.FourierDecayAlt.P.PTie.SliceStepHer →
    Formalism.FourierDecayAlt.P.PTie.LevTransportHer := PTieH.levTransportHer_of
end Formalism.FourierDecayAlt.P
