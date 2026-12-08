-- Prove2me | solution 3 for GroundTheory.Automorphic.AutomorphicForm.continuous_archVal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:25:01.396722+00:00
-- url     : https://prove2.me/submissions/cae3e64e-1de1-42e4-8cf4-6b14157f3b9b

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution : Continuous (archVal : archGroup K n → ArchMatrix K n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold archGroup; try unfold ArchMatrix; first | fun_prop | continuity | measurability | simp_all | aesop)
