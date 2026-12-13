-- Prove2me | solution 1 for RefractedLevy2010.Bridges.stableScaleWExpression
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:39.443037+00:00
-- url     : https://prove2.me/submissions/863ec63b-ee1a-4151-bcfe-436a9313fa67

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_eb.hex_51.Thm_RefractedLevy2010_Bridges_stableScaleDerivative

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem solution (α c δ b x : ℝ) (hα : 1 < α) (hc : 0 < c) (hd : δ < c)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    c*w (stableScale α c) (stableScale α (c-δ)) δ b x 0 =
      1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) +
      c*δ*(α-1)/(c-δ) * (∫ y in b..x,
        (if 0 ≤ x-y then
          1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
          deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) * Real.rpow y (α-2)) := by
  let F (y : ℝ) := (if 0 ≤ x-y then
          1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
          deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) * Real.rpow y (α-2)
  have H : (∫ y in b..x, stableScale α (c-δ) (x-y)*deriv (stableScale α c) y) =
      ((α-1)/(c-δ)) * ∫ y in b..x,F y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro y hy
    have hy0 : 0 < y := (le_min hb hx).trans_lt hy.1
    rw [Bridges.stableScaleDerivative α c y hα hc hy0]
    by_cases ht : 0 ≤ x-y
    · dsimp only [F]
      rw [stableScale,if_neg (not_lt_of_ge ht),if_pos ht]
      simp only [Real.rpow_eq_pow]
      ring
    · have ht' := lt_of_not_ge ht
      dsimp only [F]
      rw [stableScale,if_pos ht',if_neg ht]
      simp only [zero_mul,mul_zero]
  simp only [w,sub_zero]
  rw [H,stableScale,if_neg hx.not_gt]
  let M := mittagLeffler (α-1) (-c*Real.rpow x (α-1))
  let I := ∫ y in b..x,F y
  change c*((1-M)/c+δ*(((α-1)/(c-δ))*I)) = 1-M+c*δ*(α-1)/(c-δ)*I
  field_simp [hc.ne',(sub_pos.mpr hd).ne']
  <;> ring
