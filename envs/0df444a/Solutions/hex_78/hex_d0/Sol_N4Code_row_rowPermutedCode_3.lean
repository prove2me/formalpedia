-- Prove2me | solution 3 for N4Code.row_rowPermutedCode
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:01.684186+00:00
-- url     : https://prove2.me/submissions/d9b65a12-d5f0-469f-8f1d-32639c05ad42

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (j : Fin 4) :
    row (rowPermutedCode ρ C) j = row C (ρ j) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold row; try unfold rowPermutedCode; first | rfl | omega | ring | norm_num | simp_all | grind)
