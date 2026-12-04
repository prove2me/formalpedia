-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.self_adjoint_section_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:35:55.859522+00:00
-- url     : https://prove2.me/submissions/5ad6e7ee-e72b-4aeb-9d01-64fa2ff96f04

import Definitions.hex_56.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SelfAdjointDescentHolds
import Definitions.hex_d1.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecRad
import Definitions.hex_1c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecCover
import Definitions.hex_eb.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecAsm
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
import Theorems.hex_56.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_radial_section_holds
import Theorems.hex_12.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sASection_of_parts
import Theorems.hex_82.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_self_adjoint_cover_holds
import Theorems.hex_0c.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_self_adjoint_descent_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : Formalism.FourierDecayAlt.P.CutMP.JA.SA.SASection :=
  Formalism.FourierDecayAlt.P.CutMP.JA.SA.sASection_of_parts Formalism.FourierDecayAlt.P.CutMP.JA.SA.radial_section_holds
    Formalism.FourierDecayAlt.P.CutMP.JA.SA.self_adjoint_descent_holds Formalism.FourierDecayAlt.P.CutMP.JA.SA.self_adjoint_cover_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
