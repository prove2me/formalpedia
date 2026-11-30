-- Prove2me | solution 1 for O3.anchorScaleCap_lt_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:55.445255+00:00
-- url     : https://prove2.me/submissions/fa2d9918-3bce-4f65-9225-72ea2bb838f7

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_7a.hex_b9.Thm_O3_anchorScale_succ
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



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M₀ L : ℝ}
    (hM₀ : 0 < M₀) (hM₀L : M₀ ≤ L) :
    anchorScale M₀ (anchorScaleCap M₀ L hM₀) < 2 * L := by
  generalize hcap : anchorScaleCap M₀ L hM₀ = cap
  cases cap with
  | zero =>
      simpa [anchorScale] using hM₀L.trans_lt (by linarith : L < 2 * L)
  | succ n =>
      have hnlt : n < anchorScaleCap M₀ L hM₀ := by
        rw [hcap]
        omega
      have hnot := Nat.find_min (exists_anchor_scale_ge (L := L) hM₀) hnlt
      have hn : anchorScale M₀ n < L := lt_of_not_ge hnot
      rw [anchorScale_succ]
      linarith
end O3
