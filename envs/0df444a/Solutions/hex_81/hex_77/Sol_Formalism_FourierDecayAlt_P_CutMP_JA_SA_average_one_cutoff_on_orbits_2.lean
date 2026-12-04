-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.average_one_cutoff_on_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:06.503505+00:00
-- url     : https://prove2.me/submissions/e7ba62a3-0f52-4691-81a3-b68f428ac267

import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Definitions.hex_06.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACSmooth
import Definitions.hex_0e.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLSAExh
import Theorems.hex_43.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_smoothness_holds
import Theorems.hex_82.hex_99.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_avgCutoff_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution : Formalism.FourierDecayAlt.P.JFxI.AvgCutoff := avgCutoff_of_smooth averaging_smoothness_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
