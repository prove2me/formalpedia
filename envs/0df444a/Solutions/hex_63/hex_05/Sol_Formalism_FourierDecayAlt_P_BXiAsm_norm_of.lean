-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.BXiAsm.norm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:07.645408+00:00
-- url     : https://prove2.me/submissions/558ee9ce-33b3-47d6-a138-4b8f140bf150

import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Theorems.hex_9c.hex_bf.Thm_Formalism_FourierDecayAlt_P_BXiAsm_closed_of
import Theorems.hex_f3.hex_47.Thm_Formalism_FourierDecayAlt_Final_conjugation_invariance_all
import Theorems.hex_41.hex_b1.Thm_Formalism_FourierDecayAlt_Final_dilation_jacobian_all
import Theorems.hex_ec.hex_fd.Thm_Formalism_FourierDecayAlt_Final_integral_bound_all
import Theorems.hex_e7.hex_b3.Thm_Formalism_FourierDecayAlt_Final_lemma_b_norm_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BXiAsm
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P.BXiAsm
theorem _root_.solution (hX : XiExists) : LemmaBNorm :=
  Formalism.FourierDecayAlt.Final.lemma_b_norm_of_parts (closed_of hX) Formalism.FourierDecayAlt.Final.conjugation_invariance_all Formalism.FourierDecayAlt.Final.dilation_jacobian_all
    Formalism.FourierDecayAlt.Final.integral_bound_all
end Formalism.FourierDecayAlt.P.BXiAsm
