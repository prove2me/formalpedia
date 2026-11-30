-- Prove2me | solution 2 for projE0_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:29.901798+00:00
-- url     : https://prove2.me/submissions/896d2879-e418-44cf-930f-58b43afcc2cc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution (v : L2N) (n : ℕ) : projE0 v n = if n = 0 then v 0 else 0 := by
  simp only [projE0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, e0]
  rw [lp.inner_single_left]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp [h]
