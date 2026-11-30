-- Prove2me | solution 1 for N4Code.dOp_eq_min_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:18.086289+00:00
-- url     : https://prove2.me/submissions/44d96bee-7b46-489e-a1b3-5bf0778ac193

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7c.hex_2d.Thm_N4Code_dRow_flip_col1_true
import Theorems.hex_ec.hex_22.Thm_N4Code_dRow_flip_col1_false
import Theorems.hex_52.hex_0a.Thm_N4Code_col1_bit3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1)
    (hyt : y t = true) :
    dOp C t y = min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) := by
  unfold dOp dO
  change min (dRow C ⟨0, by decide⟩ (flipBit t y))
      (min (dRow C ⟨1, by decide⟩ (flipBit t y)) (dRow C ⟨3, by decide⟩ (flipBit t y))) =
    min (dRow C ⟨0, by decide⟩ y - 1) (min (dRow C ⟨1, by decide⟩ y - 1)
      (dRow C ⟨3, by decide⟩ y + 1))
  rw [((dRow_flip_col1_false C t y hcol ⟨0, by decide⟩ (by decide)).1 hyt),
    ((dRow_flip_col1_false C t y hcol ⟨1, by decide⟩ (by decide)).1 hyt),
    ((dRow_flip_col1_true C t y hcol ⟨3, by decide⟩ col1_bit3).1 hyt)]
end N4Code
