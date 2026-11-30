-- Prove2me | solution 1 for N4Code.two_mul_lt_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:30.135908+00:00
-- url     : https://prove2.me/submissions/46a4799f-b543-482f-b798-7dac41253ba0

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {a b : ℕ} (hodd : Odd b) (hle : 2 * a ≤ b) : 2 * a < b := by
  rcases hodd with ⟨q, hq⟩
  have hle' : 2 * a ≤ 2 * q + 1 := by omega
  have hle2 : 2 * a ≤ 2 * q := by
    by_cases h : 2 * a = 2 * q + 1
    · have hodd' : Odd (2 * a) := by rw [h]; exact ⟨q, by omega⟩
      have heven : Even (2 * a) := ⟨a, by ring⟩
      exact False.elim ((Nat.not_even_iff_odd.mpr hodd') heven)
    · omega
  have hlt : 2 * a < 2 * q + 1 := Nat.lt_succ_of_le hle2
  rw [← hq] at hlt
  exact hlt
end N4Code
