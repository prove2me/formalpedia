-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAPairL_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:10:03.493927+00:00
-- url     : https://prove2.me/submissions/b2b148e3-73c2-4580-b22e-d3d78e711c23

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_4e.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_43.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLZero
import Definitions.hex_47.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLAsm
import Theorems.hex_ec.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sAPairOne_of_parts
import Theorems.hex_6a.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sAPairL_of_one
import Theorems.hex_e2.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_self_adjoint_zero_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution (hF : JAFFStable) (hL : SALocal) (hE : SAExh) (hJC : SAJCommC) (hB3 : CompactSupportClassMembership) : SAPairL :=
  sAPairL_of_one hF (sAPairOne_of_parts self_adjoint_zero_holds hL hE hJC hB3)
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
