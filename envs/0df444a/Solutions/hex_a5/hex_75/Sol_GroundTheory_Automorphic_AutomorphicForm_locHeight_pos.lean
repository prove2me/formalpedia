-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:26:25.338499+00:00
-- url     : https://prove2.me/submissions/1ffac15f-0719-4cf3-b48c-e2dc07943e3c

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight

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
theorem _root_.solution (g : GL (Fin n) E) : 0 < locHeight g :=
  lt_of_lt_of_le one_pos (one_le_locHeight g)
end GroundTheory.Automorphic.AutomorphicForm
