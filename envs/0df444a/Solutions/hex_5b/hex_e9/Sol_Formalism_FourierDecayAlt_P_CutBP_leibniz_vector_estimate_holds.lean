-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.leibniz_vector_estimate_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:07:07.043419+00:00
-- url     : https://prove2.me/submissions/210dd191-d3bb-4725-ae14-780ad671d508

import Definitions.hex_c0.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
import Definitions.hex_44.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibOps
import Definitions.hex_39.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibBd
import Definitions.hex_87.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibVLin
import Definitions.hex_fc.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibExp
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Theorems.hex_35.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_leibniz_bound_holds
import Theorems.hex_da.hex_32.Thm_Formalism_FourierDecayAlt_P_CutBP_leibniz_expansion_holds
import Theorems.hex_bf.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeibOps_of
import Theorems.hex_d2.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeibV_of
import Theorems.hex_b2.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_linearity_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : NFLeibV :=
  nfLeibV_of (nfLeibOps_of leibniz_expansion_holds) leibniz_bound_holds vector_linearity_holds
end Formalism.FourierDecayAlt.P.CutBP
