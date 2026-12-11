-- Prove2me | solution 1 for QuantumChemotaxis.T02_anti_enaqt_global_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:58:37.458381+00:00
-- url     : https://prove2.me/submissions/eabf3a83-25ba-44c6-99d8-f5d5afda62ae

import Theorems.hex_80.hex_2f.Thm_QuantumChemotaxis_T01_anti_enaqt_amgm_identity
import Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg

open QuantumChemotaxis

theorem solution (A d y : Int) (hy : 0 ≤ y) :
    2 * d * (A * A + A * y + d * d) ≤ (A * A + d * d) * (2 * d + y) := by
  have h := T01_anti_enaqt_amgm_identity A d y
  have hnn : 0 ≤ y * ((A - d) * (A - d)) := mul_sq_nonneg y (A - d) hy
  omega
