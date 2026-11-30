-- Prove2me | solution 1 for projE0_apply
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:28.303622+00:00
-- url     : https://prove2.me/submissions/b0ff123f-8ade-44cf-a6b8-4d50999e421d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem solution (v : L2N) (n : ℕ) : projE0 v n = if n = 0 then v 0 else 0 := by
  simp only [projE0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, e0, lp.inner_single_left, map_one, one_mul, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h, Pi.single_apply]
