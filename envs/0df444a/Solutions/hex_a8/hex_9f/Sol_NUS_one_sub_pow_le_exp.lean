-- Prove2me | solution 1 for NUS.one_sub_pow_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:39:04.0701+00:00
-- url     : https://prove2.me/submissions/3d21f308-7069-4a0f-a746-ad04177b2c1a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (1 - θ) ^ n ≤ Real.exp (-(θ * n)) := by
  have h1 : 1 - θ ≤ Real.exp (-θ) := by
    have := Real.add_one_le_exp (-θ)
    linarith
  calc (1 - θ) ^ n ≤ Real.exp (-θ) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = Real.exp (-(θ * n)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
end NUS
