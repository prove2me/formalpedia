-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archQuad_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:43:02.094093+00:00
-- url     : https://prove2.me/submissions/18c794eb-81e4-4c54-83c9-3ad758105729

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_cb.hex_db.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_eq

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
theorem _root_.solution (t : ℝ) (X : ArchMatrix K n) : archQuad (t • X) = t ^ 2 * archQuad X := by
  rw [archQuad_eq, archQuad_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, _root_.norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, _root_.norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
end GroundTheory.Automorphic.AutomorphicForm
