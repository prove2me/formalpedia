-- Prove2me | solution 1 for addCircle_coe_inj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:40:48.639487+00:00
-- url     : https://prove2.me/submissions/e4610323-b78a-4795-a3bd-0c7911156835

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution {x y : ℝ} (h : (x : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ)))
    (hxy : |x - y| < 1) : x = y := by
  have h0 : ((x - y : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h0
  rw [zsmul_one] at hn
  have h1 : |(n:ℝ)| < 1 := by rw [hn]; exact hxy
  have h2 : |n| < 1 := by exact_mod_cast h1
  have h3 : n = 0 := Int.abs_lt_one_iff.mp h2
  rw [h3] at hn
  simp only [Int.cast_zero] at hn
  linarith
