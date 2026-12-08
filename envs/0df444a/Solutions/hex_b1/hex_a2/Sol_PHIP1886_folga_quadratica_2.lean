-- Prove2me | solution 2 for PHIP1886.folga_quadratica
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:12.294554+00:00
-- url     : https://prove2.me/submissions/67941145-3b0f-442d-a16c-0465b7220e96

import Mathlib
import Definitions.hex_73.hex_49.Def_RHPF28_PHIP1886_559e0c85eff3
open MeasureTheory Set
open PHIP1886
theorem solution (s T : Int) : s * s + T * T - 2 * T * s = (s - T) ^ 2 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
