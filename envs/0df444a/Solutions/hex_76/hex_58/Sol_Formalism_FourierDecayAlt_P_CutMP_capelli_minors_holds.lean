-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.capelli_minors_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:07:46.671476+00:00
-- url     : https://prove2.me/submissions/220bbb4e-b02a-4603-9309-c5b1052a74d7

import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Definitions.hex_84.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapARep
import Definitions.hex_17.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapToda
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Definitions.hex_e4.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaV
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Theorems.hex_33.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_jDCapA_of_todaV
import Theorems.hex_56.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_jda_capelli_toda_mirror_proof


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
theorem _root_.solution : JDCapA := jDCapA_of_todaV jda_capelli_toda_mirror_proof
end Formalism.FourierDecayAlt.P.CutMP
