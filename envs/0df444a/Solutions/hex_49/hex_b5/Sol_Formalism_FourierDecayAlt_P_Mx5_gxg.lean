-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx5.gxg
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:49:47.906114+00:00
-- url     : https://prove2.me/submissions/f17bb7e3-4c6d-4111-832d-2c99e07a0d37

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Theorems.hex_b4.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_ggi
import Theorems.hex_7f.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_gg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx5
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx5
theorem _root_.solution (f : Ty P → ℂ) (Z : A P) : ggA P * kap P f * (ggiA P * Z) = kap P f * Z := by rw [← kap_gg, mul_assoc, ← mul_assoc (ggA P), gg_ggi, one_mul]
end Formalism.FourierDecayAlt.P.Mx5
