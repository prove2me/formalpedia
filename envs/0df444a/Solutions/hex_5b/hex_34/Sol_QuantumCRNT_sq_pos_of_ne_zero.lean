-- Prove2me | solution 1 for QuantumCRNT.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:34:38.560352+00:00
-- url     : https://prove2.me/submissions/b680020c-b22d-4933-b0fc-bdf481abb09a

import Theorems.hex_24.hex_fc.Thm_QuantumCRNT_sq_nonneg_int

open QuantumCRNT

theorem solution (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  have hge := sq_nonneg_int a
  have hne : a * a ≠ 0 := Int.mul_ne_zero ha ha
  omega
