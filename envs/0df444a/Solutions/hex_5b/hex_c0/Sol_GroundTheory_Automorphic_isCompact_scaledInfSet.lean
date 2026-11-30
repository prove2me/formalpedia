-- Prove2me | solution 1 for GroundTheory.Automorphic.isCompact_scaledInfSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:25.41796+00:00
-- url     : https://prove2.me/submissions/9537c160-9c07-4480-8eb1-5cc60c8d289c

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_24.hex_a4.Thm_GroundTheory_Global_isCompact_closure_fundamentalSetInfinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}
namespace GroundTheory.Automorphic
theorem _root_.solution (M : ℕ) : IsCompact (scaledInfSet K M) :=
  (GroundTheory.Global.isCompact_closure_fundamentalSetInfinite K).image (continuous_const_mul _)
end GroundTheory.Automorphic
