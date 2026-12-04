-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jda_capelli_toda_mirror_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:38.309858+00:00
-- url     : https://prove2.me/submissions/a4c000da-383b-4c89-ab60-3516c819fe61

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_d1.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCoef
import Definitions.hex_ea.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpAll
import Definitions.hex_b7.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrd
import Definitions.hex_e4.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaV
import Theorems.hex_78.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_toda_group_action_holds
import Theorems.hex_d1.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutMP_jDACapTodaV_of_parts
import Theorems.hex_bf.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_toda_coefficient_holds
import Theorems.hex_6c.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_toda_coordinate_holds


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
theorem _root_.solution : JDACapTodaV :=
  jDACapTodaV_of_parts toda_coefficient_holds TVG.toda_group_action_holds toda_coordinate_holds
end Formalism.FourierDecayAlt.P.CutMP
