-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:53:42.670245+00:00
-- url     : https://prove2.me/submissions/9812c443-319b-4d79-86e5-c2ceb420f7a3

theorem solution (x : Int) : x * x ≥ 0 := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : -x ≥ 0 := by omega
    have h2 : (-x) * (-x) ≥ 0 := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    omega
