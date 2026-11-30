-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.norm_inv_apply_le_locHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:16:59.918361+00:00
-- url     : https://prove2.me/submissions/b81ca472-666b-4a21-9a9c-ca341cb838c3

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height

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
theorem _root_.solution (g : GL (Fin n) E) (i j : Fin n) :
    ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j‖ ≤ locHeight g := by
  refine le_trans ?_ (le_max_right _ _)
  have := Finset.le_sup (f := fun p : Fin n × Fin n =>
    max ‖(g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊
      ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊) (Finset.mem_univ (i, j))
  exact le_trans (le_max_right _ _) (NNReal.coe_le_coe.2 this)
end GroundTheory.Automorphic.AutomorphicForm
