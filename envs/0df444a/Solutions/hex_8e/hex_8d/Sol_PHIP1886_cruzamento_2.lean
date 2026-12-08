-- Prove2me | solution 2 for PHIP1886.cruzamento
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:41.613796+00:00
-- url     : https://prove2.me/submissions/fa1d6b98-012e-40f2-8c16-a429dfa3584a

import Mathlib
import Definitions.hex_73.hex_49.Def_RHPF28_PHIP1886_559e0c85eff3
open MeasureTheory Set
open PHIP1886
theorem solution (α β : Int) : 2 * (β - α) * β - (β ^ 2 - α ^ 2) = (β - α) ^ 2 := by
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
