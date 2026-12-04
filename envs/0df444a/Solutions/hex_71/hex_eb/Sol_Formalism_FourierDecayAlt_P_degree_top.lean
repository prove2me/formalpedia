-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.degree_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:36.239225+00:00
-- url     : https://prove2.me/submissions/1c160947-6a43-4b1c-a830-c3ea30f8194e

import Definitions.hex_3b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbDegTopOfPolyTop
import Definitions.hex_6f.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingLoweringRelations
import Definitions.hex_83.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeTop
import Theorems.hex_7a.hex_97.Thm_Formalism_FourierDecayAlt_P_pb_degTop_of_polyTop
import Theorems.hex_15.hex_4c.Thm_Formalism_FourierDecayAlt_P_polynomial_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.DegTop := pb_degTop_of_polyTop polynomial_top
end Formalism.FourierDecayAlt.P
