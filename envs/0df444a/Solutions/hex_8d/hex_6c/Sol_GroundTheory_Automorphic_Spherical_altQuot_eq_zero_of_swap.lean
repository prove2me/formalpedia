-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.altQuot_eq_zero_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:50:17.466384+00:00
-- url     : https://prove2.me/submissions/2aeeaeb2-f4d2-4247-b435-05e32dae3b67

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_00.hex_2a.Thm_GroundTheory_Automorphic_Spherical_antisymm_eq_zero_of_swap
import Theorems.hex_61.hex_e7.Thm_GroundTheory_Automorphic_Spherical_altQuot_eq_of_mul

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
theorem _root_.solution {i j : Fin n} (hij : i ≠ j) {p : LaurentRing n}
    (h : permAct (Equiv.swap i j) p = p) : altQuot p = 0 :=
  altQuot_eq_of_mul (by rw [mul_zero, antisymm_eq_zero_of_swap hij h])
end GroundTheory.Automorphic.Spherical
