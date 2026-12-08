-- Prove2me | solution 3 for GlobalTheory.Capelli.rowOp_eq_colOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:59.644937+00:00
-- url     : https://prove2.me/submissions/7cedd853-ac7e-4cf5-9d1b-d115dfde9b48

import Mathlib
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.Capelli
variable {K σ : Type*} [CommRing K]
variable {I J I' J' : Type*}
theorem solution [Fintype J] (z : I × J → σ) (a b : I) :
    rowOp K z a b = colOp K (fun w : J × I => z w.swap) a b := by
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
  | (try unfold w.swap; first | rfl | ring | abel | norm_num | simp_all | grind)
