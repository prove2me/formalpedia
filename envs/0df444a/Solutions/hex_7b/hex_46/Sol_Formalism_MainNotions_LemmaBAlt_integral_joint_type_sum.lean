-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.integral_joint_type_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:47:32.211858+00:00
-- url     : https://prove2.me/submissions/73474bdb-af4d-4743-883d-4247cca47313

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Theorems.hex_0e.hex_14.Thm_Formalism_MainNotions_LemmaBAlt_hjb_pf
import Theorems.hex_ae.hex_31.Thm_Formalism_MainNotions_LemmaBAlt_hjc_pf
import Theorems.hex_93.hex_91.Thm_Formalism_MainNotions_LemmaBAlt_integral_joint_type_sum_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h14 : JointComponentsPaths D) (h16 : PairedPathIndependence D) : IntegralJointTypeSum D :=
  integral_joint_type_sum_of_parts D h16 (hjb_pf D) (hjc_pf D h14)
end Formalism.MainNotions.LemmaBAlt
