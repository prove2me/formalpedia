-- Prove2me | solution 1 for QuantumEcology.T09_dephasing_commutator_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:15:16.868123+00:00
-- url     : https://prove2.me/submissions/c7cdedc6-a3b6-4d6a-b99e-79bcd76c4861

import Theorems.hex_53.hex_8c.Thm_QuantumEcology_sq_nonneg

open QuantumEcology

theorem solution (y2 s1 s3 : Int) (htr : s1 + s3 ≥ 0) :
    2 * (y2 * y2) * (s1 + s3) ≥ 0 := by
  have hy2 : y2 * y2 ≥ 0 := sq_nonneg y2
  exact Int.mul_nonneg (by omega) htr
