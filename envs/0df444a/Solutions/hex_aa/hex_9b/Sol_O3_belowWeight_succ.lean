-- Prove2me | solution 1 for O3.belowWeight_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:35.86838+00:00
-- url     : https://prove2.me/submissions/77d1a8d7-aa72-4f92-b7d6-2c44849b322e

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.belowWeight_one

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M tau : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    belowWeight M tau (k + 1) = belowWeight M tau k / (1 - tau) := by
  cases k with
  | zero => omega
  | succ k =>
      simp only [belowWeight]
      split
      next h =>
        have : k + 1 ≠ 0 := Nat.succ_ne_zero k
        contradiction
      next => rfl
end O3
