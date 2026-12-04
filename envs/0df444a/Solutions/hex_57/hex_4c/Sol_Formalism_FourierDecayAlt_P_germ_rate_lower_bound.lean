-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_rate_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:58.927955+00:00
-- url     : https://prove2.me/submissions/76141fa5-90d2-4740-9073-a03dfa36a732

import Definitions.hex_ec.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceAtApply
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_a9.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralCutoff
import Definitions.hex_10.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceGermPoints
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Theorems.hex_e6.hex_aa.Thm_Formalism_FourierDecayAlt_P_germ_at_place
import Theorems.hex_09.hex_fd.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_germRateLowB_of
import Theorems.hex_1d.hex_4d.Thm_Formalism_FourierDecayAlt_P_germ_constant
import Theorems.hex_60.hex_be.Thm_Formalism_FourierDecayAlt_P_germ_null_set_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : GermRateSplit.GermRateLowB :=
  FormNormSumIdentities.germRateLowB_of germ_at_place germ_null_set_compact germ_constant
end Formalism.FourierDecayAlt.P
