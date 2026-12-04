-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.jAFFStable_of_adjComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:38:09.733557+00:00
-- url     : https://prove2.me/submissions/db96c1e1-a927-4524-9279-3df246dff01d

import Definitions.hex_12.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAsm
import Definitions.hex_a9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableGerm
import Definitions.hex_ca.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableLoc
import Definitions.hex_98.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableEquivOps
import Definitions.hex_e6.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableOfAdj
import Theorems.hex_ae.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_equivariant_operators_holds
import Theorems.hex_91.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_extension_locality_holds
import Theorems.hex_ec.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_germ_operators_holds
import Theorems.hex_95.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_jAFFStable_of_parts
import Theorems.hex_34.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_positive_domain_condition_holds
import Theorems.hex_32.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_smooth_operators_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
open Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem _root_.solution (hA : AdjComm) : JAFFStable :=
  jAFFStable_of_parts germ_operators_holds extension_locality_holds smooth_operators_holds hA equivariant_operators_holds positive_domain_condition_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS
