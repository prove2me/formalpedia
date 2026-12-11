-- Prove2me | solution 1 for SU2Migdal.chebU_eval_succ2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:14:31.1682+00:00
-- url     : https://prove2.me/submissions/2e3c7928-cb5c-4ebb-af38-1f72e874469d

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem pEval_add' (w : Int) (p q : Poly) : pEval (pAdd p q) w = pEval p w + pEval q w := by
  induction p generalizing q with
  | nil => simp [pEval, pAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [pEval, pAdd]
    | cons b qs => simp [pEval, pAdd, ih, Int.mul_add]; omega

theorem pEval_neg' (w : Int) (p : Poly) : pEval (pNeg p) w = - pEval p w := by
  induction p with
  | nil => simp [pEval, pNeg]
  | cons a ps ih => simp [pEval, pNeg, ih, Int.mul_neg]; omega

theorem pEval_scale' (w c : Int) (p : Poly) : pEval (pScale c p) w = c * pEval p w := by
  induction p with
  | nil => simp [pEval, pScale]
  | cons a ps ih => simp [pEval, pScale, ih, Int.mul_add, Int.mul_left_comm]

theorem solution (n : Nat) (w : Int) :
    pEval (chebU (n + 2)) w = 2 * w * pEval (chebU (n + 1)) w - pEval (chebU n) w := by
  show pEval (pSub (pScale 2 (pMulX (chebU (n + 1)))) (chebU n)) w = _
  simp only [pSub, pEval_add', pEval_neg', pEval_scale', pMulX, pEval]
  rw [Int.sub_eq_add_neg, Int.zero_add, Int.mul_assoc]
