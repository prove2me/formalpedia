-- Prove2me | solution 2 for SU2Migdal.pDerivAux_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:13:57.354392+00:00
-- url     : https://prove2.me/submissions/47cc8971-68cb-443a-a862-389ebcb573e3

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem pAdd_nil (p : Poly) : pAdd p [] = p := by cases p <;> rfl

theorem aux_scale (c k : Int) (p : Poly) : pDerivAux k (pScale c p) = pScale c (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pDerivAux, pScale]
  | cons a ps ih => simp [pDerivAux, pScale, ih, Int.mul_left_comm]

theorem aux_neg (k : Int) (p : Poly) : pDerivAux k (pNeg p) = pNeg (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pDerivAux, pNeg]
  | cons a ps ih => simp [pDerivAux, pNeg, ih, Int.mul_neg]

theorem aux_add (k : Int) (p q : Poly) : pDerivAux k (pAdd p q) = pAdd (pDerivAux k p) (pDerivAux k q) := by
  induction p generalizing k q with
  | nil => simp [pDerivAux, pAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [pDerivAux, pAdd]
    | cons b qs => simp [pDerivAux, pAdd, ih, Int.mul_add]

theorem aux_shift (k : Int) (p : Poly) : pDerivAux (k + 1) p = pAdd p (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pDerivAux, pAdd]
  | cons a ps ih =>
    simp only [pDerivAux, pAdd, ih (k + 1)]
    congr 1
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

theorem solution (k : Int) (p : Poly) :
    pDerivAux (k + 1) p = pAdd p (pDerivAux k p) := aux_shift k p
