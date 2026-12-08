-- Prove2me | solution 3 for SZ.rec2_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:04.743275+00:00
-- url     : https://prove2.me/submissions/52d0808a-a9b9-444e-8b0b-d9da28f90263

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Tactic.LinearCombination
import Definitions.hex_86.hex_e5.Def_SZ_Trace
set_option autoImplicit false
open SZ
theorem solution (A B t₀ t₁ : ℤ) (n : ℕ) :
    rec2 A B t₀ t₁ (n + 2) = A * rec2 A B t₀ t₁ (n + 1) + B * rec2 A B t₀ t₁ n := by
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
  | (try unfold rec2; first | rfl | omega | ring | norm_num | simp_all | grind)
