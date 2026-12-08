-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_esscher_base_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:20:26.30849+00:00
-- url     : https://prove2.me/submissions/c51cfe9f-d355-4ebe-a02c-cad027569d1c

import Theorems.hex_07.hex_68.Thm_LoeffenRenaud2010_Bridges_scale_window_right_derivative
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem solution (W ψ : ℝ → ℝ) (x q m : ℝ) (hx : 0 ≤ x)
    (hψ0 : ψ 0 = 0) (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hW : ContinuousOn W (Ici 0)) (hn : ∀ y ≥ (0 : ℝ), 0 ≤ W y)
    (hm : MonotoneOn W (Ici 0)) :
    let A := fun r => Real.exp (r*x)*Zscale (q-ψ r) (tiltedScale r W) x
    A 0 = (1 + q * (∫ y in (0 : ℝ)..x, W y)) ∧
    HasDerivWithinAt A (x - m*(∫ y in (0 : ℝ)..x, W y) +
      q*(∫ z in (0 : ℝ)..x, ∫ y in (0 : ℝ)..z, W y)) (Ici 0) 0 := by
  let G (r : ℝ) := ∫ y in (0 : ℝ)..x, Real.exp (r*(-y))*W y
  let J (r : ℝ) := Real.exp (r*x) * G r
  let A (r : ℝ) := Real.exp (r*x)*Zscale (q-ψ r) (tiltedScale r W) x
  have hG0 : G 0 = ∫ y in (0 : ℝ)..x, W y := by simp [G]
  have hJ0 : J 0 = ∫ y in (0 : ℝ)..x, W y := by simp [J,hG0]
  have e : HasDerivWithinAt (fun r : ℝ => Real.exp (r*x)) x (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).exp.hasDerivWithinAt (s:=Ici 0))
  have hd := LoeffenRenaud2010.Bridges.scale_window_right_derivative W x hx hW hn hm
  have hsub : Icc (0 : ℝ) x ⊆ Ici 0 := fun _ h => h.1
  have hIW : IntervalIntegrable W volume 0 x := (hW.mono hsub).intervalIntegrable_of_Icc hx
  have hIy : IntervalIntegrable (fun y : ℝ => y * W y) volume 0 x :=
    ((continuous_id.continuousOn : ContinuousOn (fun y : ℝ => y) (Icc 0 x)).mul
      (hW.mono hsub)).intervalIntegrable_of_Icc hx
  have hDW : (∫ y in (0 : ℝ)..x, (-y)*W y) + x * (∫ y in (0 : ℝ)..x, W y) =
      ∫ y in (0 : ℝ)..x, (x-y)*W y := by
    rw [← intervalIntegral.integral_const_mul]
    have hh : IntervalIntegrable (fun y => (-y)*W y) volume 0 x := by
      simpa only [neg_mul, ← Pi.neg_def] using hIy.neg
    rw [← intervalIntegral.integral_add hh (hIW.const_mul x)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring
  have hJ : HasDerivWithinAt J (∫ y in (0 : ℝ)..x, (x-y)*W y) (Ici 0) 0 := by
    have H : HasDerivWithinAt J
        (x * (∫ y in (0 : ℝ)..x, W y) + ∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0 := by
      simpa only [J, zero_mul, Real.exp_zero, one_mul, hG0] using e.fun_mul hd
    rwa [add_comm, hDW] at H
  have hEq : A = (fun r => Real.exp (r*x) + (q-ψ r)*J r) := by
    funext r
    have hG : G r = ∫ y in (0 : ℝ)..x, tiltedScale r W y := by
      apply intervalIntegral.integral_congr
      intro y _
      simp [tiltedScale,mul_neg,neg_mul]
    simp only [A,Zscale,J,hG]
    ring
  change A 0 = _ ∧ HasDerivWithinAt A _ _ _
  rw [hEq]
  constructor
  · simp [hψ0,hJ0]
  · have H := e.add ((hψ.const_sub q).fun_mul hJ)
    rw [LoeffenRenaud2010.Bridges.scale_window_triangle W x hx hW]
    convert H using 1 <;> try rfl
    simp [hψ0,hJ0,sub_eq_add_neg,add_assoc]
