-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGapFromTiltV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:06:20.615714+00:00
-- url     : https://prove2.me/submissions/bd667030-d6dc-4e28-ba21-d21909398c7b

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Kyprianou.Ch09.B1

/-- A scale function with nondecreasing positive-exponential damping has
a nonincreasing Russian gap. If the damping rate is greater than one
and W(0)>0 then the gap crosses zero. This uses no differentiability of W. -/
theorem solution (q θ : ℝ) (W : ℝ → ℝ)
    (hq : 0 < q) (hθ : 1 < θ)
    (hW0 : 0 < W 0)
    (hWp : ∀ v ≥ 0, 0 ≤ W v)
    (hWc : ContinuousOn W (Ici 0))
    (hWm : MonotoneOn (fun y => Real.exp (-θ * y) * W y) (Ici 0)) :
    AntitoneOn (fun y => scaleZ q W y - q * W y) (Ici 0) ∧
      ∃ y : ℝ, 0 ≤ y ∧ scaleZ q W y ≤ q * W y := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hdom (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) :
      W u ≤ W v * Real.exp (θ * (u-v)) := by
    have h := mul_le_mul_of_nonneg_left (hWm hu hv huv) (Real.exp_nonneg (θ*u))
    have e0 : θ*u + -θ*u = 0 := by ring
    have e1 : θ*u + -θ*v = θ*(u-v) := by ring
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, e0, e1,
      Real.exp_zero, one_mul, mul_comm (Real.exp (θ*(u-v))) (W v)] at h
    exact h
  have hI (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable W volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc huv (hWc.mono (fun _ hx => hu.trans hx.1))
  have hU (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      (∫ s in u..v, W s) ≤ (W v / θ) * (1-Real.exp (θ * (u-v))) := by
    let H : ℝ → ℝ := fun s => W v / θ * Real.exp (θ * (s-v))
    have hc : Continuous H := by
      dsimp [H]; fun_prop
    have hd' : ∀ s ∈ Ioo u v, HasDerivAt H (W v * Real.exp (θ * (s-v))) s := by
      intro s _
      have hd : HasDerivAt (fun r => θ * (r - v)) θ s := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const v).const_mul θ
      apply (hd.exp.const_mul (W v / θ)).congr_deriv
      field_simp [hθ0.ne']
      <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hc.continuousOn hd'
      ((show Continuous (fun s => W v * Real.exp (θ*(s-v))) by fun_prop).intervalIntegrable u v)
    calc
      (∫ s in u..v, W s) ≤ ∫ s in u..v, W v * Real.exp (θ * (s-v)) :=
        intervalIntegral.integral_mono_on huv (hI u v hu huv)
          ((show Continuous (fun s => W v * Real.exp (θ*(s-v))) by fun_prop).intervalIntegrable u v)
          (fun s hs => hdom s v (hu.trans hs.1) (hu.trans huv) hs.2)
      _ = _ := by rw [hi]; simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  have hanti : AntitoneOn (fun y => scaleZ q W y - q * W y) (Ici 0) := by
    intro u hu v hv huv
    have hIle := hU u v hu huv
    have hPos : 0 ≤ 1-Real.exp (θ * (u-v)) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ0.le (sub_nonpos.mpr huv))
    have hWu := hdom u v hu hv huv
    have hD : (∫ s in u..v, W s) ≤ W v - W u := by
      calc
        _ ≤ (W v / θ) * (1-Real.exp (θ*(u-v))) := hIle
        _ ≤ W v * (1-Real.exp (θ*(u-v))) :=
          mul_le_mul_of_nonneg_right (div_le_self (hWp v hv) hθ.le) hPos
        _ ≤ _ := by linarith
    have he := (intervalIntegral.integral_add_adjacent_intervals (hI 0 u le_rfl hu)
      (hI u v hu huv)).symm
    simp only [scaleZ, max_eq_left (Set.mem_Ici.mp hv), max_eq_left (Set.mem_Ici.mp hu), he]
    linarith [mul_le_mul_of_nonneg_left hD hq.le]
  refine ⟨hanti,?_⟩
  let c := q * (1 - 1 / θ)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hq (sub_pos.mpr ((div_lt_iff₀ hθ0).2 (by simpa using hθ)))
  have hEW : Tendsto (fun v => Real.exp (θ*v) * W 0) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hθ0)).atTop_mul_const hW0
  have hWG : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hEW
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    have h := hdom 0 v le_rfl hv hv
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (θ*v))
    have he : θ*v + θ*(0-v) = 0 := by ring
    rw [mul_left_comm, ← Real.exp_add, he, Real.exp_zero, mul_one] at hh
    exact hh
  obtain ⟨y, hy, hWy⟩ := (show ∀ᶠ y in atTop, 0 ≤ y ∧ 1/c ≤ W y from by
    filter_upwards [eventually_ge_atTop (0 : ℝ), tendsto_atTop.1 hWG (1/c)] with y h h'
    exact ⟨h,h'⟩).exists
  have hcy : 1 ≤ c * W y := by
    simpa only [mul_comm] using (div_le_iff₀ hc).1 hWy
  have hA := hU 0 y le_rfl hy
  have hB : (∫ s in (0 : ℝ)..y, W s) ≤ W y / θ := by
    exact hA.trans (mul_le_of_le_one_right (div_nonneg (hWp y hy) hθ0.le)
      (sub_le_self _ (Real.exp_nonneg _)))
  refine ⟨y, hy,?_⟩
  simp only [scaleZ, max_eq_left hy]
  dsimp [c] at hcy
  rw [show q*(1-1/θ)*W y = q * W y - q * (W y / θ) by ring] at hcy
  linarith [mul_le_mul_of_nonneg_left hB hq.le]
