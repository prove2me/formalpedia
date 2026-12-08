-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:14:19.231596+00:00
-- url     : https://prove2.me/submissions/39791385-b06e-4503-9661-72b971530d71

import Definitions.hex_f2.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolQuad
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Theorems.hex_3b.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of
import Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolQuadAll_of
import Theorems.hex_79.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_middle_all_levels_holds
import Theorems.hex_d7.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutBP_top_middle_all_levels_holds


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
theorem _root_.solution (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFPolFormAll :=
  nfPolFormAll_of (nfPolQuadAll_of hMeas hApx) pairing_middle_all_levels_holds top_middle_all_levels_holds
end Formalism.FourierDecayAlt.P.CutBP
