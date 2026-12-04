-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.integral_inv_archGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:53:09.070475+00:00
-- url     : https://prove2.me/submissions/c20d692c-dd12-4b1e-a2d1-bca2ff0f8a44

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Theorems.hex_ea.hex_91.Thm_GroundTheory_Automorphic_AutomorphicForm_isInvInvariant_archGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Filter Set IsDedekindDomain NumberField
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : archGroup K n → E) :
    ∫ a, f a⁻¹ ∂ν = ∫ a, f a ∂ν := by
  have := isInvInvariant_archGroup ν
  exact integral_inv_eq_self f ν
end GroundTheory.Automorphic.AutomorphicForm
