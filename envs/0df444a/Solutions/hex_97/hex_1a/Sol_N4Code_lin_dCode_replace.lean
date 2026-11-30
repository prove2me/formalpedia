-- Prove2me | solution 1 for N4Code.lin_dCode_replace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:28.464575+00:00
-- url     : https://prove2.me/submissions/135a9817-24ea-4250-bb9e-681c519bc18f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_61.hex_7d.Thm_N4Code_lin_dRow_replace_eq
import Theorems.hex_49.hex_0f.Thm_N4Code_lin_dRow_replace_flip

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col3) :
    dCode (replaceColumn C t col5) y = min (linO C y) (linPp C t y) := by
  unfold dCode linO linPp linP
  change min (dRow (replaceColumn C t col5) ⟨0, by decide⟩ y)
      (min (dRow (replaceColumn C t col5) ⟨1, by decide⟩ y)
        (min (dRow (replaceColumn C t col5) ⟨2, by decide⟩ y)
          (dRow (replaceColumn C t col5) ⟨3, by decide⟩ y))) =
    min (min (dRow C ⟨0, by decide⟩ y) (dRow C ⟨3, by decide⟩ y))
      (min (dRow C ⟨1, by decide⟩ (flipBit t y)) (dRow C ⟨2, by decide⟩ (flipBit t y)))
  rw [lin_dRow_replace_eq C t y hcol ⟨0, by decide⟩ (by decide) (by decide),
    lin_dRow_replace_flip C t y hcol ⟨1, by decide⟩ (by decide),
    lin_dRow_replace_flip C t y hcol ⟨2, by decide⟩ (by decide),
    lin_dRow_replace_eq C t y hcol ⟨3, by decide⟩ (by decide) (by decide)]
  omega
end N4Code
