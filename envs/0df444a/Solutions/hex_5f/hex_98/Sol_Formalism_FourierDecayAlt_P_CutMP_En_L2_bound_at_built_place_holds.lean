-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.En.L2_bound_at_built_place_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:49.589751+00:00
-- url     : https://prove2.me/submissions/ce953d5a-f55d-4a19-b903-c7fcaf573445

import Definitions.hex_8b.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAsm
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Theorems.hex_0c.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_En_l2BoundAtBuiltPlace_of_cvInCC
import Theorems.hex_af.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_En_coefficient_vector_in_L2_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
namespace Formalism.FourierDecayAlt.P.CutMP.En
theorem _root_.solution : L2BoundAtTowerPlace := l2BoundAtBuiltPlace_of_cvInCC coefficient_vector_in_L2_class
end Formalism.FourierDecayAlt.P.CutMP.En
