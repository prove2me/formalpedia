-- Prove2me | solution 2 for UpperTheory.Reformulated.B.P6.r96a.ennreal_rpow_two_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:06.241589+00:00
-- url     : https://prove2.me/submissions/289c3f2f-d2df-488d-8ca6-293ef8b61396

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
theorem solution (x : ENNReal) : x ^ (2:ℝ) = x ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
