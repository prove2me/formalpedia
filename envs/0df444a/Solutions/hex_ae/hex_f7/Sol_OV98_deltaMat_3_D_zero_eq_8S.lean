-- Prove2me | solution 1 for OV98.deltaMat_3_D_zero_eq_8S
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:53:59.085076+00:00
-- url     : https://prove2.me/submissions/9271cee9-39a8-4f39-aa2e-c76e00421e43

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_d7.hex_af.Thm_OV98_deltaMat_3_sym_boundary

open OV98

theorem solution (d1 d2 d3 x y z : Int)
    (hdet : detMat 3 (sym3 d1 d2 d3 x y z) = 0)
    (hD : d1 * d2 * d3 = 0) :
    deltaMat 3 (sym3 d1 d2 d3 x y z) = 8 * (d1 * (z * z) + d2 * (y * y) + d3 * (x * x)) ∧
    (deltaMat 3 (sym3 d1 d2 d3 x y z) = 0 ↔ d1 * (z * z) + d2 * (y * y) + d3 * (x * x) = 0) := by
  have hb := deltaMat_3_sym_boundary d1 d2 d3 x y z hdet
  rw [hD] at hb
  constructor
  · omega
  · constructor <;> intro h <;> omega
