-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.actual_spectral_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:40.046677+00:00
-- url     : https://prove2.me/submissions/b9f5aac3-53b1-43b0-847b-7be948178f9b

import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Theorems.hex_c6.hex_a6.Thm_Formalism_FourierDecayAlt_P_actual_hypotheses_of_parts
import Theorems.hex_56.hex_b0.Thm_Formalism_FourierDecayAlt_P_actual_start
import Theorems.hex_fa.hex_e9.Thm_Formalism_FourierDecayAlt_P_leading_term_alt
import Theorems.hex_ec.hex_c5.Thm_Formalism_FourierDecayAlt_P_level_coordinates_commute
import Theorems.hex_d0.hex_e8.Thm_Formalism_FourierDecayAlt_P_spectral_two_by_two
import Theorems.hex_46.hex_2f.Thm_Formalism_FourierDecayAlt_P_types_complete
import Theorems.hex_6f.hex_4a.Thm_Formalism_FourierDecayAlt_P_zeta_commutes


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
theorem _root_.solution : Formalism.FourierDecayAlt.NF.ActualSHyp :=
  actual_hypotheses_of_parts actual_start zeta_commutes leading_term_alt spectral_two_by_two
    level_coordinates_commute types_complete
end Formalism.FourierDecayAlt.P
