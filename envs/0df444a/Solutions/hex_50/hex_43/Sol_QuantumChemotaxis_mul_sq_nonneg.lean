-- Prove2me | solution 1 for QuantumChemotaxis.mul_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:58:03.878402+00:00
-- url     : https://prove2.me/submissions/8767c093-4840-473b-98a8-5110bea6b61e

import Theorems.hex_83.hex_84.Thm_QuantumChemotaxis_sq_nonneg

open QuantumChemotaxis

theorem solution (a x : Int) (ha : 0 ≤ a) : 0 ≤ a * (x * x) :=
  Int.mul_nonneg ha (sq_nonneg x)
