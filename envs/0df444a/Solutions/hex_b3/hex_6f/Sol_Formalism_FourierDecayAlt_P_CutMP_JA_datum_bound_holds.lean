-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.datum_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:01.170954+00:00
-- url     : https://prove2.me/submissions/5901c152-0946-4841-adae-5d85ff24ed86

import Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_59.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapFinal
import Theorems.hex_13.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_ChainPf_chain_bound_holds
import Theorems.hex_be.hex_9b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumBd_of_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : DatumBd := datumBd_of_chain SSn.ChainPf.chain_bound_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
