-- Prove2me | solution 1 for YM227.sub_add_cancel_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:23:34.569241+00:00
-- url     : https://prove2.me/submissions/007df544-795b-4cb4-9c0e-52f8d876da63

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_3c.hex_fc.Thm_YM227_succ_sub_succ_z

open YM227

theorem solution : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => nomatch h
  | a + 1, b + 1, h => by
    have h' : b <= a := Nat.le_of_succ_le_succ h
    have ih := solution h'
    rw [succ_sub_succ_z a b]
    exact congrArg Nat.succ ih
