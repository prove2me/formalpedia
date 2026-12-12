-- Prove2me | solution 1 for QuantumKineticProofreading.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:34:38.665737+00:00
-- url     : https://prove2.me/submissions/0cb6e4a7-e788-4094-ae6a-978046dc63ce

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
