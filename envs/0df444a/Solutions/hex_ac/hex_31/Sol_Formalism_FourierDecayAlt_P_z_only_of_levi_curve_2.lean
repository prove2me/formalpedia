-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.z_only_of_levi_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:19.304095+00:00
-- url     : https://prove2.me/submissions/3af62211-2f29-4481-8aea-00dedab8b779

import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
import Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
import Definitions.hex_66.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeOperatorClass
import Definitions.hex_7d.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfLeviCurve
import Theorems.hex_06.hex_85.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zOnly_of_parts
import Theorems.hex_80.hex_db.Thm_Formalism_FourierDecayAlt_P_right_derivative_operator_class
import Theorems.hex_5f.hex_d7.Thm_Formalism_FourierDecayAlt_P_wirtinger_slice_smooth
import Theorems.hex_41.hex_4a.Thm_Formalism_FourierDecayAlt_P_xiMem_statement
import Theorems.hex_ae.hex_84.Thm_Formalism_FourierDecayAlt_P_xi_coefficient
import Theorems.hex_4a.hex_cd.Thm_Formalism_FourierDecayAlt_P_xi_coefficient_vector
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_xi_smooth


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
theorem _root_.solution (hC : WirtingerOperators.CurveLevi) (hH : WirtingerOperators.HpartLevi) : LevelPointCoordinates.ZOnly :=
  WirtingerOperators.zOnly_of_parts hC hH xi_coefficient xi_coefficient_vector xiMem_statement xi_smooth
    right_derivative_operator_class wirtinger_slice_smooth
end Formalism.FourierDecayAlt.P
