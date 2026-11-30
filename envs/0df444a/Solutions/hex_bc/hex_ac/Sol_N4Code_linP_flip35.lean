-- Prove2me | solution 1 for N4Code.linP_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:46.964731+00:00
-- url     : https://prove2.me/submissions/ddb3744f-46d1-4a07-9d4b-c75679859b8e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_aa.hex_eb.Thm_N4Code_w3_flip35
import Theorems.hex_29.hex_20.Thm_N4Code_w5_flip35
import Theorems.hex_ba.hex_8c.Thm_N4Code_w6_flip35
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    linP (linearCode n3 n5 n6) (flip35 y) = linP (linearCode n3 n5 n6) y := by
  unfold linP
  change min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flip35 y))
      (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flip35 y)) =
    min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
      (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y)
  rw [linear_dRow1 (flip35 y), linear_dRow2 (flip35 y), linear_dRow1 y, linear_dRow2 y,
    w3_flip35, w5_flip35, w6_flip35]
  have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 := by
    simpa [linear_count_3] using (w_i_le_count (linearCode n3 n5 n6) 3 y)
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 := by
    simpa [linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
  rw [Nat.sub_sub_self hw5le]
  rw [Nat.sub_sub_self hw3le]
  rw [min_comm]
end N4Code
