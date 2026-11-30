-- Prove2me | solution 1 for UpperTheory.Reformulated.B.P6.r96a.ennreal_sqrt_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:54.0388+00:00
-- url     : https://prove2.me/submissions/42497abc-0bf7-4770-9683-2088626f9b21

import Mathlib
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq
import Theorems.hex_45.hex_bb.Thm_UpperTheory_Reformulated_B_P6_r96a_ennreal_sqrt_mul_sqrt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r96a
open scoped MeasureTheory ENNReal LE HPow NPow Monoid Semiring CommSemiring HMul Distrib OfNat
namespace UpperTheory.Reformulated.B.P6.r96a
theorem _root_.solution (x : ENNReal) : (x ^ (1/2 : ℝ)) ^ 2 = x := by
  rw [sq]; exact ennreal_sqrt_mul_sqrt x
end UpperTheory.Reformulated.B.P6.r96a
