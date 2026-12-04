-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBO.pStdOfHeads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:04:00.934637+00:00
-- url     : https://prove2.me/submissions/ac4306ce-9976-407e-a0b9-e25c0ccd9b14

import Definitions.hex_6e.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Theorems.hex_ee.hex_5d.Thm_Formalism_FourierDecayAlt_P_PBO_pStdOfParts
import Theorems.hex_4c.hex_35.Thm_Formalism_FourierDecayAlt_P_exists_zeta_normalized_haar
import Theorems.hex_16.hex_f6.Thm_Formalism_FourierDecayAlt_P_module_form_eq_radial_form_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.PBO
theorem _root_.solution : PStdOfHeads := fun hRH hHT =>
  pStdOfParts hRH hHT Formalism.FourierDecayAlt.P.module_form_eq_radial_form_one Formalism.FourierDecayAlt.P.exists_zeta_normalized_haar
end Formalism.FourierDecayAlt.P.PBO
