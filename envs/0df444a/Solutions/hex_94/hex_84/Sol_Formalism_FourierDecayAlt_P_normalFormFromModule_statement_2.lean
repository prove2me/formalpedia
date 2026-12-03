-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.normalFormFromModule_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:52.168142+00:00
-- url     : https://prove2.me/submissions/40123c1b-14cd-435b-b8a0-3247818da9cb

import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Theorems.hex_c6.hex_a6.Thm_Formalism_FourierDecayAlt_P_actual_hypotheses_of_parts
import Theorems.hex_ee.hex_60.Thm_Formalism_FourierDecayAlt_P_actual_pre_level
import Theorems.hex_ec.hex_c5.Thm_Formalism_FourierDecayAlt_P_level_coordinates_commute
import Theorems.hex_4b.hex_b4.Thm_Formalism_FourierDecayAlt_P_normal_form_from_module
import Theorems.hex_2c.hex_c0.Thm_Formalism_FourierDecayAlt_P_theorem_S_ring
import Theorems.hex_46.hex_2f.Thm_Formalism_FourierDecayAlt_P_types_complete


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
theorem _root_.solution : Formalism.FourierDecayAlt.Q.NormalFormFromModule :=
  normal_form_from_module theorem_S_ring actual_pre_level actual_hypotheses_of_parts
    level_coordinates_commute types_complete
end Formalism.FourierDecayAlt.P
