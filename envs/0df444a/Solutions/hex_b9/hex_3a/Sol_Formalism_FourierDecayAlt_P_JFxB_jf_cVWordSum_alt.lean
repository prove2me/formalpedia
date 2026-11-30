-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JFxB.jf_cVWordSum_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:04:34.473124+00:00
-- url     : https://prove2.me/submissions/0b9af486-0d3d-4619-8bfb-13906404d367

import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfCVUnderIntOfParts
import Theorems.hex_bd.hex_c5.Thm_Formalism_FourierDecayAlt_P_JFxB_cvWordSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.JFxB
theorem _root_.solution : Formalism.FourierDecayAlt.JF.CVWordSum := Formalism.FourierDecayAlt.P.JFxB.cvWordSum
end Formalism.FourierDecayAlt.P.JFxB
