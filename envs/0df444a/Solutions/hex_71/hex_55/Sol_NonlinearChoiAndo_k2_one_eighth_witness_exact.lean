-- Prove2me | solution 1 for NonlinearChoiAndo.k2_one_eighth_witness_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:21:38.789684+00:00
-- url     : https://prove2.me/submissions/9351af12-2fc9-47cd-9658-6fddb1ddff21

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (p q : Int) :
    let V1 : Mat2 := ⟨p, 0, 0, q⟩
    let V2 : Mat2 := ⟨0, p, q, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.tr + C.tr * C.tr - 2 * (B.tr * B.tr) = 2 * ((p * p + q * q) * (p * p + q * q)) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 * (p * p * (p * p - q * q)) := by
  dsimp only [Mat2.mul, Mat2.trans, Mat2.tr, Mat2.sq]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  have h1 : p * p * (p * p - q * q) = p * p * (p * p) - p * p * (q * q) :=
    Int.mul_sub (p * p) (p * p) (q * q)
  have h2 : p * q * (q * p) = p * p * (q * q) := by
    calc p * q * (q * p)
        = p * q * (p * q) := by rw [Int.mul_comm q p]
      _ = p * (q * (p * q)) := Int.mul_assoc p q (p * q)
      _ = p * (p * (q * q)) := by rw [Int.mul_left_comm q p q]
      _ = p * p * (q * q) := (Int.mul_assoc p p (q * q)).symm
  rw [h1, h2]
  constructor <;> omega
