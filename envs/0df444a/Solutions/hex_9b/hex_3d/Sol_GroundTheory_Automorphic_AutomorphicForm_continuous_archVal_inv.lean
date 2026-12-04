-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.continuous_archVal_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:56:14.665339+00:00
-- url     : https://prove2.me/submissions/15c50f6f-908e-4e2a-bd42-1a24129f8690

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_7a.hex_b4.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_archVal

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
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution : Continuous (fun a : archGroup K n => archVal a⁻¹) :=
  continuous_archVal.comp continuous_inv
end GroundTheory.Automorphic.AutomorphicForm
