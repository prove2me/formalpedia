-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDSPolyProp_of_nice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:44.76804+00:00
-- url     : https://prove2.me/submissions/e7aa2435-4d8f-4532-9e2e-64dfefc57879

import Definitions.hex_e1.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrp
import Definitions.hex_cc.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPolyProp
import Definitions.hex_56.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSNicePoly
import Theorems.hex_e6.hex_80.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_nice_polynomial
import Theorems.hex_e7.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutSE_opProp1_of_poly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSPolyProp := fun k r Wp Wq _ _ _ _ _ _ D _ _ Θ hΘ hC =>
  opProp1_of_poly spectral_nice_polynomial D hΘ hC
end Formalism.FourierDecayAlt.P.CutSE
