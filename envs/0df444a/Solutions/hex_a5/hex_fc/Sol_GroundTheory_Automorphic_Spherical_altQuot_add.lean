-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.altQuot_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:50:16.566173+00:00
-- url     : https://prove2.me/submissions/5aee82f2-f921-4bac-aace-2856a6a81451

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_fe.hex_b0.Thm_GroundTheory_Automorphic_Spherical_alternant_mul_altQuot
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
theorem _root_.solution (p q : LaurentRing n) : altQuot (p + q) = altQuot p + altQuot q :=
  altQuot_eq_of_mul (by rw [mul_add, alternant_mul_altQuot, alternant_mul_altQuot, map_add])
end GroundTheory.Automorphic.Spherical
