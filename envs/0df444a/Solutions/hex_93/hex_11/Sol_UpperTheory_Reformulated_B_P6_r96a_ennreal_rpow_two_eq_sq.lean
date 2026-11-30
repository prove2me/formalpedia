-- Prove2me | solution 1 for UpperTheory.Reformulated.B.P6.r96a.ennreal_rpow_two_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:54.009274+00:00
-- url     : https://prove2.me/submissions/776775fe-54b0-4720-a7b5-2476654dda10

import Mathlib
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq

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
theorem _root_.solution (x : ENNReal) : x ^ (2:ℝ) = x ^ 2 := by
  rw [← ENNReal.rpow_natCast]; norm_num
end UpperTheory.Reformulated.B.P6.r96a
