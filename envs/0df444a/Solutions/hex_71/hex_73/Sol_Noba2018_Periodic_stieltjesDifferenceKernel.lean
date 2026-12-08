-- Prove2me | solution 1 for Noba2018.Periodic.stieltjesDifferenceKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:00.009114+00:00
-- url     : https://prove2.me/submissions/47ebb09e-d263-40de-8b34-e519c1f50e7f

import Mathlib

open Set
noncomputable section
set_option autoImplicit false

theorem solution (α z u : ℝ) (hα : 0 < α) (hz : 0 < z) (hne : z ≠ α)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (1/(1+(z-1)*u)-1/(1+(α-1)*u))/(z-α) =
      if u = 0 then 0 else -(1/(1+(α-1)*u))/(z+(1-u)/u) := by
  by_cases hu0 : u = 0
  · simp [hu0]
  have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hcα : 0 < 1+(α-1)*u := by nlinarith [mul_pos hα hpos, hu.2]
  have hcz : 0 < 1+(z-1)*u := by nlinarith [mul_pos hz hpos, hu.2]
  have hden : 0 < z+(1-u)/u :=
    add_pos_of_pos_of_nonneg hz (div_nonneg (sub_nonneg.mpr hu.2) hpos.le)
  rw [if_neg hu0]
  let A := 1+(α-1)*u
  let Z := 1+(z-1)*u
  have hZa : z+(1-u)/u = Z/u := by
    dsimp [Z]
    field_simp [hu0] <;> ring
  have hAZ : A-Z = -(z-α)*u := by dsimp [A,Z]; ring
  have hA0 : A ≠ 0 := hcα.ne'
  have hZ0 : Z ≠ 0 := hcz.ne'
  change (1/Z-1/A)/(z-α) = -(1/A)/(z+(1-u)/u)
  rw [hZa]
  calc
    _ = (A-Z)/(Z*A*(z-α)) := by field_simp [hA0,hZ0,sub_ne_zero.mpr hne] <;> ring
    _ = _ := by rw [hAZ]; field_simp [hA0,hZ0,hu0,sub_ne_zero.mpr hne] <;> ring

