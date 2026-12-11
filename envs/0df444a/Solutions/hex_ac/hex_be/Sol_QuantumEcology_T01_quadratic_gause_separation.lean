-- Prove2me | solution 1 for QuantumEcology.T01_quadratic_gause_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:13:09.097351+00:00
-- url     : https://prove2.me/submissions/ab6a69f6-d127-4a8c-aa5b-c6bab21b1a62

theorem solution (d : Int) (hd : d ≥ 2) :
    d * d > d := by
  have h : (d - 1) * d ≥ 2 := by
    have h1 : d - 1 ≥ 1 := by omega
    have := Int.mul_le_mul h1 hd (by decide : (0 : Int) ≤ 2) (by omega)
    omega
  rw [Int.sub_mul, Int.one_mul] at h
  omega
