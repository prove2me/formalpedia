-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.thmPActualCpt_of_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:05:29.844427+00:00
-- url     : https://prove2.me/submissions/ddc61478-f335-4747-bc12-15dcadee9417

import Definitions.hex_16.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpecAsm
import Definitions.hex_bd.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpADone
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Definitions.hex_dd.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSXiTest
import Definitions.hex_d9.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPairDone
import Definitions.hex_b3.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_TopSpec
import Definitions.hex_9c.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopR
import Theorems.hex_49.hex_13.Thm_Formalism_FourierDecayAlt_P_CutSE_rDIdentSpec_of_R
import Theorems.hex_13.hex_7d.Thm_Formalism_FourierDecayAlt_P_CutSE_thmPActualCpt_of_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hR : RDSOpR) (hRv : RDSOpRv) : Formalism.FourierDecayAlt.P5.ThmPActualCpt :=
  thmPActualCpt_of_spec (rDIdentSpec_of_R hR hRv)
end Formalism.FourierDecayAlt.P.CutSE
