-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsQuaternionPGL_eq_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:32:55.714485+00:00
-- url     : https://prove2.me/submissions/96cb3938-3543-4847-960f-73341226ca57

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lpsQuaternionPGL; try unfold lpsQuaternionAwayPGL; try unfold a.q; first | rfl | ring | abel | norm_num | simp_all | grind)
