-- Prove2me | solution 1 for not_icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:57.053641+00:00
-- url     : https://prove2.me/submissions/c4e3485b-de73-4fdc-b8d8-560bf2d00570

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_1c.hex_d9.Thm_icc_not_open

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Icc x y = U) : (U = ∅) := by
  by_cases hxy : (x < y)
  · have h' : ¬ IsOpen (Icc x y)
    apply icc_not_open x y
    exact hxy
    exfalso
    apply h'
    rw [h]
    tauto
  · by_cases hyx : (x > y)
    · have h' : Icc x y = ∅
      exact Icc_eq_empty_of_lt hyx
      rw [h] at h'
      exact h'
    · have hxy' : x ≥ y := le_of_not_gt hxy
      have hyx' : x ≤ y := by exact le_of_not_gt hyx
      have hxx : x = y
      have hxy'' : (x = y) ∨ (y < x) := eq_or_gt_of_not_lt hxy
      have hyx'' : (x = y) ∨ (x < y) := by exact Or.symm (Decidable.lt_or_eq_of_le hyx')
      rcases hyx'' with (h|h)
      exact h
      tauto
      rw [←hxx] at h
      simp only [Icc_self] at h
      rw [←h] at hu
      exfalso
      have c : ¬ IsOpen {x} := not_isOpen_singleton x
      tauto
