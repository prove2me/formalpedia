-- Prove2me | solution 2 for SZ.rec2_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:00:39.965326+00:00
-- url     : https://prove2.me/submissions/7825ce32-5964-47a9-b175-8d474f8d6f2f

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Tactic.LinearCombination
import Definitions.hex_86.hex_e5.Def_SZ_Trace
set_option autoImplicit false
open SZ
theorem solution (A B t₀ t₁ : ℤ) (n : ℕ) :
    rec2 A B t₀ t₁ (n + 2) = A * rec2 A B t₀ t₁ (n + 1) + B * rec2 A B t₀ t₁ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
