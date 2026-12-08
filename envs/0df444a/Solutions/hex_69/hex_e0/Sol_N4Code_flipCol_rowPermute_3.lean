-- Prove2me | solution 3 for N4Code.flipCol_rowPermute
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:29.887596+00:00
-- url     : https://prove2.me/submissions/ac88750d-bc45-4042-9363-3cafb59cf960

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (ρ : Equiv (Fin 4) (Fin 4)) (c : Column) :
    flipCol (rowPermute ρ c) = rowPermute ρ (flipCol c) := by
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
  | (try unfold flipCol; try unfold rowPermute; first | rfl | omega | ring | norm_num | simp_all | grind)
