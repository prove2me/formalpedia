-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsQuaternionPGL_eq_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:41:08.65217+00:00
-- url     : https://prove2.me/submissions/e6b56669-f09b-40ef-89c9-3585bd8eaaef

import Definitions.hex_ef.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSQuaternionRing
import Definitions.hex_a0.hex_09.Def_QEC_Coding_ExpanderCodes_LPSQuaternionReduction
set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
variable {p : ℕ}
theorem solution
    (a : LPSResiduePrime p) (t : LPSQuaternion) (ht : t.norm = p) :
    lpsQuaternionPGL a t ht =
      lpsQuaternionAwayPGL a.q (lpsQuaternionAwayElement a t ht) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
