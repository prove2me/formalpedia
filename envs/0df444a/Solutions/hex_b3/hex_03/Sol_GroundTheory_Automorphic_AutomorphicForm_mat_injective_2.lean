-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.mat_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:25:40.21496+00:00
-- url     : https://prove2.me/submissions/31ed8f9e-9466-43e2-befe-9236160a243d

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
theorem solution : Function.Injective (mat : ArchMatrix K n → _) := by 
  first | rfl | exact Eq.symm (by rfl) | (ext; simp) | simp | simp_all | ring | tauto
