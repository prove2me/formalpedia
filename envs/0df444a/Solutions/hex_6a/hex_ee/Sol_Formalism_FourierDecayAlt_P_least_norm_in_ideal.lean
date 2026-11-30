-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.least_norm_in_ideal
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:53:31.182264+00:00
-- url     : https://prove2.me/submissions/6e29e1e1-16ba-4910-8f22-b3f8d6171939

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Theorems.hex_d1.hex_f7.Thm_Formalism_FourierDecayAlt_P_S6x2_powConjStable
import Theorems.hex_a6.hex_c6.Thm_Formalism_FourierDecayAlt_P_S6x2_between
import Theorems.hex_dd.hex_31.Thm_Formalism_FourierDecayAlt_P_S6x2_normIdl
import Theorems.hex_ed.hex_9a.Thm_Formalism_FourierDecayAlt_P_S6x2_leastNorm
import Theorems.hex_2a.hex_1f.Thm_Formalism_FourierDecayAlt_P_dual_third_group_holds
import Theorems.hex_cc.hex_dd.Thm_Formalism_FourierDecayAlt_P_norm_lower_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.S6 Formalism.FourierDecayAlt.P.S6x2
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.S6.LeastNorm :=
  leastNorm dual_third_group_holds norm_lower_bound powConjStable between normIdl
end Formalism.FourierDecayAlt.P
