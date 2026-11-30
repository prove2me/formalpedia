-- Prove2me | solution 1 for relu_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:27:48.706167+00:00
-- url     : https://prove2.me/submissions/2190fc1b-8126-4b00-b2f0-49d134cff8c7

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_17.hex_81.Thm_relu_zero
import Theorems.hex_ac.hex_79.Thm_proj_relu

set_option autoImplicit true
open Function
open Set
theorem _root_.solution : StrictMonoOn relu (Set.Ici 0) := by
  intro x hx y hy h
  simp only [mem_Ici] at hx
  simp only [mem_Ici] at hy
  apply NNReal.coe_lt_coe.mp

  by_cases hx0 : x = 0
  · rw [hx0]
    simp only [NNReal.coe_lt_coe]
    by_cases hy0 : y = 0
    · rw [hy0]
      simp only [lt_self_iff_false]
      linarith
    · have hy' : y > 0 := by linarith
      apply NNReal.coe_lt_coe.mp
      rw [proj_relu hy']
      rw [relu_zero]
      simp only [NNReal.coe_zero]
      assumption
  · have hx' : x > 0 := by exact lt_of_le_of_ne hx fun a => hx0 (id (Eq.symm a))
    rw [proj_relu hx']
    by_cases hy0 : y = 0
    · rw [hy0]
      rw [relu_zero]
      simp only [NNReal.coe_zero, gt_iff_lt]
      linarith
    · have hy' : y > 0 := by linarith
      rw [proj_relu hy']
      assumption
