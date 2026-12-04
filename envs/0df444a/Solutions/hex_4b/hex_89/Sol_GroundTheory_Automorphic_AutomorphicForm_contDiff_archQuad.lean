-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.contDiff_archQuad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:00.963307+00:00
-- url     : https://prove2.me/submissions/ee5737b0-05b8-470f-89aa-ea5dc992e99d

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_cb.hex_db.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_eq
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add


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
theorem _root_.solution : ContDiff ℝ ⊤ (archQuad : ArchMatrix K n → ℝ) := by
  have e : (archQuad : ArchMatrix K n → ℝ) = fun X =>
      ∑ v : {w : InfinitePlace K // IsReal w}, ∑ i, ∑ j, ‖entryReal i j v X‖ ^ 2 +
      ∑ v : {w : InfinitePlace K // IsComplex w}, ∑ i, ∑ j, ‖entryComplex i j v X‖ ^ 2 :=
    funext archQuad_eq
  rw [e]
  refine ContDiff.add ?_ ?_
  · exact ContDiff.sum fun v _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_norm_sq ℝ).comp (entryReal i j v).contDiff
  · exact ContDiff.sum fun v _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_norm_sq ℝ).comp (entryComplex i j v).contDiff
end GroundTheory.Automorphic.AutomorphicForm
