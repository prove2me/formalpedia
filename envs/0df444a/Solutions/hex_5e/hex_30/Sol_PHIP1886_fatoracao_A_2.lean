-- Prove2me | solution 2 for PHIP1886.fatoracao_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:34.060889+00:00
-- url     : https://prove2.me/submissions/3d54e465-edf4-4cb9-880f-ff60bdfd80ae

import Mathlib
import Definitions.hex_73.hex_49.Def_RHPF28_PHIP1886_559e0c85eff3
open MeasureTheory Set
open PHIP1886
theorem solution (T W : Int) : 4 * T ^ 2 - W ^ 2 = (2 * T - W) * (2 * T + W) := by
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
