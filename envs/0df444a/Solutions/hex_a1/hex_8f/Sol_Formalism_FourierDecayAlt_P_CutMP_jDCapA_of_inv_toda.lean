-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_inv_toda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:45:12.23538+00:00
-- url     : https://prove2.me/submissions/febb0876-888e-4134-b3d4-7fcbcef016ea

import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Definitions.hex_84.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapARep
import Definitions.hex_17.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapToda
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Definitions.hex_e4.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaV
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Theorems.hex_5f.hex_47.Thm_Formalism_FourierDecayAlt_P_CutMP_capelli_representation_holds
import Theorems.hex_1e.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_jDAGrp_of_parts
import Theorems.hex_f5.hex_b3.Thm_Formalism_FourierDecayAlt_P_CutMP_jDCapA_of_grp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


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
theorem _root_.solution (hI : JDACapInv) (hT : JDACapToda) (hTv : JDACapTodaV) : JDCapA :=
  jDCapA_of_grp (jDAGrp_of_parts capelli_representation_holds hI hT hTv)
end Formalism.FourierDecayAlt.P.CutMP
