-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.altQuot_eq_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:48:58.981079+00:00
-- url     : https://prove2.me/submissions/d2ca1636-dee0-42aa-82fa-a819a71abfd8

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_52.hex_38.Thm_GroundTheory_Automorphic_Spherical_alternant_staircase_ne_zero
import Theorems.hex_fe.hex_b0.Thm_GroundTheory_Automorphic_Spherical_alternant_mul_altQuot
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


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
theorem _root_.solution {p q : LaurentRing n} (h : alternant (staircase n) * q = antisymm n p) :
    altQuot p = q :=
  mul_left_cancel₀ alternant_staircase_ne_zero ((alternant_mul_altQuot p).trans h.symm)
end GroundTheory.Automorphic.Spherical
