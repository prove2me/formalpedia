-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_operator_A_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:43.545484+00:00
-- url     : https://prove2.me/submissions/89ac5980-00a2-4907-99a7-7d8765954d90

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_cc.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPolyProp
import Definitions.hex_7c.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSAGrp
import Definitions.hex_d3.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSARad
import Definitions.hex_f3.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSALoc
import Definitions.hex_bd.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpADone
import Theorems.hex_31.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSOpAv_of_parts
import Theorems.hex_e9.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_action_locality
import Theorems.hex_36.hex_90.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_group_action
import Theorems.hex_b3.hex_49.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_polynomial_property
import Theorems.hex_26.hex_86.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_radial_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSOpAv :=
  rDSOpAv_of_parts spectral_polynomial_property spectral_group_action spectral_radial_action spectral_action_locality
end Formalism.FourierDecayAlt.P.CutSE
