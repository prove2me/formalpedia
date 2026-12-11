-- Prove2me | solution 1 for QuantumChemotaxis.T03_anti_enaqt_deriv_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:58:53.897362+00:00
-- url     : https://prove2.me/submissions/52f87c08-5937-4c87-ac15-5a50e11389f7

theorem solution (A d y : Int) :
    y * (A * A - d * d) = y * ((A - d) * (A + d)) := by
  have h : (A - d) * (A + d) = A * A - d * d := by
    simp only [Int.sub_mul, Int.mul_add]
    have ec : d * A = A * d := Int.mul_comm d A
    omega
  rw [h]
