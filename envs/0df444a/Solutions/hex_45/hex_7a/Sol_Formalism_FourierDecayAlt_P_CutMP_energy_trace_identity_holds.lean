-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.energy_trace_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:30.783915+00:00
-- url     : https://prove2.me/submissions/e62f68aa-aa14-47e6-bf47-553140938b27

import Definitions.hex_8b.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAsm
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_52.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAdmLen
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_2c.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyTr
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_energyTr_of_betaFrame
import Theorems.hex_28.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_En_beta_frame_identity_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : EnergyTr := energyTr_of_betaFrame En.beta_frame_identity_holds
end Formalism.FourierDecayAlt.P.CutMP
