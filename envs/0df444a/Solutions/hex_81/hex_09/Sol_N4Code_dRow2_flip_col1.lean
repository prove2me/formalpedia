-- Prove2me | solution 1 for N4Code.dRow2_flip_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:05.501655+00:00
-- url     : https://prove2.me/submissions/e6b4ae62-a6f3-4e53-aa50-e831288513bb

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ec.hex_22.Thm_N4Code_dRow_flip_col1_false
import Theorems.hex_12.hex_88.Thm_N4Code_col1_bit2

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) :
    (y t = true → dRow C 2 (flipBit t y) = dRow C 2 y - 1) ∧
      (y t = false → dRow C 2 (flipBit t y) = dRow C 2 y + 1) := by
  simpa using dRow_flip_col1_false C t y hcol ⟨2, by decide⟩ col1_bit2
end N4Code
