-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.thmPActualCpt_of_stepExp0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:59:06.479479+00:00
-- url     : https://prove2.me/submissions/797b5234-dc90-4a8e-9525-4fd96ecadc3d

import Definitions.hex_04.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneSquareIntegrableGeneral
import Definitions.hex_bd.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHChk
import Definitions.hex_d5.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfStepSquare
import Theorems.hex_ec.hex_29.Thm_Formalism_FourierDecayAlt_P5_HerD_theorem_P_compact_of_step_density
import Theorems.hex_df.hex_fb.Thm_Formalism_FourierDecayAlt_P_level_transport_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (h0 : StepExp0) : ThmPActualCpt :=
  theorem_P_compact_of_step_density Formalism.FourierDecayAlt.P.level_transport_hermitian h0
end Formalism.FourierDecayAlt.P5.HerD
