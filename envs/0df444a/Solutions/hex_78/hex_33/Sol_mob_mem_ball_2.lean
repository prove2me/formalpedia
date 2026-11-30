-- Prove2me | solution 2 for mob_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:38.77115+00:00
-- url     : https://prove2.me/submissions/8823e991-7db9-44f9-b70a-50a44e1a7f7f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_02.hex_14.Thm_norm_mob_lt_one

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mob a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at *
  exact norm_mob_lt_one ha hz
