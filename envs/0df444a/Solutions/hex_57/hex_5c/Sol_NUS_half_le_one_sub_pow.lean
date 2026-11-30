-- Prove2me | solution 1 for NUS.half_le_one_sub_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:37:50.463807+00:00
-- url     : https://prove2.me/submissions/2cd667b6-c482-4cfa-970e-0db12bd4e912

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_d1.hex_ba.Thm_NUS_one_sub_pow_le_inv

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hd : 1 ≤ θ * d) : (1 / 2 : ℝ) ≤ 1 - (1 - θ) ^ d := by
  have h := one_sub_pow_le_inv hθ0 hθ1 d
  have hpos : (0 : ℝ) < 1 + θ * d := by positivity
  have h2 : (1 : ℝ) / (1 + θ * d) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  linarith
end NUS
