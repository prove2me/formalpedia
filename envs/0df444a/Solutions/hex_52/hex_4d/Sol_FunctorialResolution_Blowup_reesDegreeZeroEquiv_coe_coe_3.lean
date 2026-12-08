-- Prove2me | solution 3 for FunctorialResolution.Blowup.reesDegreeZeroEquiv_coe_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:39.90701+00:00
-- url     : https://prove2.me/submissions/aa92f7f4-ad3b-4c02-bcf8-371479740270

import Mathlib
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open FunctorialResolution FunctorialResolution.Blowup
variable {R : Type*} [CommRing R]
theorem solution (I : Ideal R) (r : R) :
    ((reesDegreeZeroEquiv I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Polynomial.C; first | rfl | simp_all | ring | omega | grind | aesop)
