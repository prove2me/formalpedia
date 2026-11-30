-- Prove2me | solution 1 for N4Code.count0_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:41.821475+00:00
-- url     : https://prove2.me/submissions/654e1095-c216-4f86-9dda-b1a4d730221c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_98.hex_0b.Thm_N4Code_count0_le
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') : count C 0 = count C' 0 := by
  have hsym := equivalent_symm h
  rcases h with ⟨ρ, p, f, hh⟩
  have hle : count C 0 ≤ count C' 0 := count0_le hC hC' hh
  rcases hsym with ⟨ρ', p', f', hh'⟩
  have hle' : count C' 0 ≤ count C 0 := count0_le hC' hC hh'
  exact le_antisymm hle hle'
end N4Code
