-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.alternant_staircase_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:13.110078+00:00
-- url     : https://prove2.me/submissions/cb061135-d9a3-4aa8-a31a-04eddbf82854

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_fa.hex_85.Thm_GroundTheory_Automorphic_Spherical_coeff_alternant_staircase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution : alternant (staircase n) ≠ 0 := by
  intro h
  have := coeff_alternant_staircase (n := n)
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact zero_ne_one this
end GroundTheory.Automorphic.Spherical
