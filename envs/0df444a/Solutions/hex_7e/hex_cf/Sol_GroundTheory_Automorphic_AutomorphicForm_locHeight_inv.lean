-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:24.868782+00:00
-- url     : https://prove2.me/submissions/6f432065-c05e-4ba8-8019-18c59ac5bd6f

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
theorem _root_.solution (g : GL (Fin n) E) : locHeight g⁻¹ = locHeight g := by
  refine le_antisymm (locHeight_le (one_le_locHeight g) (fun i j => norm_inv_apply_le_locHeight g i j)
    fun i j => ?_) (locHeight_le (one_le_locHeight _) (fun i j => ?_) fun i j => ?_)
  · rw [inv_inv]; exact norm_apply_le_locHeight g i j
  · have := norm_inv_apply_le_locHeight g⁻¹ i j
    rwa [inv_inv] at this
  · exact norm_apply_le_locHeight g⁻¹ i j
end GroundTheory.Automorphic.AutomorphicForm
