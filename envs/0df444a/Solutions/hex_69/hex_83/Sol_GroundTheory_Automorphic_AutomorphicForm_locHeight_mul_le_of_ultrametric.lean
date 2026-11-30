-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_mul_le_of_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:27.134628+00:00
-- url     : https://prove2.me/submissions/6cc4dffe-d0a0-4b2b-a9b0-9108f857bc86

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_a0.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_inv_apply_le_locHeight
import Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution [IsUltrametricDist E] (g h : GL (Fin n) E) :
    locHeight (g * h) ≤ locHeight g * locHeight h := by
  have hg := one_le_locHeight g
  have hh := one_le_locHeight h
  have key : ∀ (a b : Matrix (Fin n) (Fin n) E) (A B : ℝ), (∀ i j, ‖a i j‖ ≤ A) →
      (∀ i j, ‖b i j‖ ≤ B) → 1 ≤ A → 1 ≤ B → ∀ i j, ‖(a * b) i j‖ ≤ A * B := by
    intro a b A B hA hB hA1 hB1 i j
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) (le_trans zero_le_one hA1)
  refine locHeight_le (one_le_mul_of_one_le_of_one_le hg hh) (fun i j => ?_) fun i j => ?_
  · rw [Units.val_mul]
    exact key _ _ _ _ (norm_apply_le_locHeight g) (norm_apply_le_locHeight h) hg hh i j
  · rw [mul_inv_rev, Units.val_mul, mul_comm (locHeight g)]
    exact key _ _ _ _ (norm_inv_apply_le_locHeight h) (norm_inv_apply_le_locHeight g) hh hg i j
end GroundTheory.Automorphic.AutomorphicForm
