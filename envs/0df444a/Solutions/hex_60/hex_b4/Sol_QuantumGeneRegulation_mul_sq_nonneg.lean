-- Prove2me | solution 1 for QuantumGeneRegulation.mul_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:02:23.512051+00:00
-- url     : https://prove2.me/submissions/8498f1d8-52a1-4ca1-971c-9a9a8d808dcc

import Theorems.hex_47.hex_98.Thm_QuantumGeneRegulation_sq_nonneg

open QuantumGeneRegulation

theorem solution (a x : Int) (ha : 0 ≤ a) : 0 ≤ a * (x * x) :=
  Int.mul_nonneg ha (sq_nonneg x)
