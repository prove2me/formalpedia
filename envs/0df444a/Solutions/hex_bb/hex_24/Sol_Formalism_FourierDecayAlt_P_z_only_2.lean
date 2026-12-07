-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.z_only
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:15:07.497315+00:00
-- url     : https://prove2.me/submissions/4d538ea5-477f-406f-9c1f-244085f5b888

import Definitions.hex_7d.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfLeviCurve
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
import Theorems.hex_05.hex_d7.Thm_Formalism_FourierDecayAlt_P_hermitian_part_levi
import Theorems.hex_95.hex_09.Thm_Formalism_FourierDecayAlt_P_levi_curve
import Theorems.hex_ac.hex_31.Thm_Formalism_FourierDecayAlt_P_z_only_of_levi_curve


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
theorem _root_.solution : LevelPointCoordinates.ZOnly :=
  z_only_of_levi_curve levi_curve hermitian_part_levi
end Formalism.FourierDecayAlt.P
