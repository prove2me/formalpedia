-- Prove2me | solution 1 for MindUploadingTheory.eligibility_trace_handoff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T22:13:21.828921+00:00
-- url     : https://prove2.me/submissions/5b910a34-b7fd-4a13-9f59-9862c76252a8

import Mathlib
open MeasureTheory

theorem solution
    (η τ D T : ℝ) (hη : 0 ≤ η) (hτ : 0 < τ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (e₁ e₂ w₁ w₂ ψ d : ℝ → ℝ)
    (hd : ContinuousOn d (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, |d t| ≤ D)
    (he₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₁ (-e₁ t / τ + ψ t) t)
    (he₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt e₂ (-e₂ t / τ + ψ t) t)
    (hw₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt w₁ (η * d t * e₁ t) t)
    (hw₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt w₂ (η * d t * e₂ t) t)
    (hw0 : w₁ 0 = w₂ 0) :
    (w₁ T - w₂ T =
      η * (e₁ 0 - e₂ 0) * (∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ))) ∧
    |w₁ T - w₂ T| ≤ η * D * τ * |e₁ 0 - e₂ 0| := by
  -- u t = (e₁ - e₂) t = u 0 * exp(-t/τ)
  have hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => (e₁ s - e₂ s) * Real.exp (s / τ)) 0 t := by
    intro t ht
    have h1 := ((he₁ t ht).sub (he₂ t ht)).mul ((hasDerivAt_id t).div_const τ).exp
    refine h1.congr_deriv ?_
    simp only [id, Pi.sub_apply]
    ring
  have hconst : ∀ t ∈ Set.Icc 0 T, (e₁ t - e₂ t) * Real.exp (t / τ) = e₁ 0 - e₂ 0 := by
    intro t ht
    have := constant_of_has_deriv_right_zero (f := fun s => (e₁ s - e₂ s) * Real.exp (s / τ))
      (a := 0) (b := T)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) t ht
    simpa using this
  have hu : ∀ t ∈ Set.Icc 0 T, e₁ t - e₂ t = (e₁ 0 - e₂ 0) * Real.exp (-t / τ) := by
    intro t ht
    have h := hconst t ht
    have : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    calc e₁ t - e₂ t = (e₁ t - e₂ t) * (Real.exp (t / τ) * Real.exp (-t / τ)) := by
          rw [mul_comm (Real.exp (t/τ)), this]; ring
      _ = _ := by rw [← mul_assoc, h]
  have hcont : ContinuousOn (fun t => d t * Real.exp (-t / τ)) (Set.Icc 0 T) :=
    hd.mul (by fun_prop)
  have hint : IntervalIntegrable (fun t => η * (e₁ 0 - e₂ 0) * (d t * Real.exp (-t / τ))) volume 0 T :=
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hT]; exact continuousOn_const.mul hcont))
  have hFTC : w₁ T - w₂ T = ∫ t in (0 : ℝ)..T, η * (e₁ 0 - e₂ 0) * (d t * Real.exp (-t / τ)) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => w₁ s - w₂ s)
      (f' := fun t => η * (e₁ 0 - e₂ 0) * (d t * Real.exp (-t / τ))) (a := 0) (b := T)
      (fun x hx => by
        rw [Set.uIcc_of_le hT] at hx
        have := (hw₁ x hx).sub (hw₂ x hx)
        have e := hu x hx
        have h2 : η * (e₁ 0 - e₂ 0) * (d x * Real.exp (-x / τ)) = η * d x * e₁ x - η * d x * e₂ x := by
          have : η * (e₁ 0 - e₂ 0) * (d x * Real.exp (-x / τ)) = η * d x * ((e₁ 0 - e₂ 0) * Real.exp (-x / τ)) := by ring
          rw [this, ← e]; ring
        rw [h2]; exact this) hint
    simpa [hw0] using this.symm
  have hmain : w₁ T - w₂ T =
      η * (e₁ 0 - e₂ 0) * (∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)) := by
    rw [hFTC, intervalIntegral.integral_const_mul]
  refine ⟨hmain, ?_⟩
  rw [hmain]
  have hb : |∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)| ≤ D * τ := by
    have h1 : |∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)| ≤ ∫ t in (0 : ℝ)..T, D * Real.exp (-t / τ) := by
      refine intervalIntegral.abs_integral_le_integral_abs hT |>.trans ?_
      refine intervalIntegral.integral_mono_on hT ?_ ?_ ?_
      · exact (hcont.abs).intervalIntegrable_of_Icc hT
      · exact (by fun_prop : Continuous fun t : ℝ => D * Real.exp (-t / τ)).intervalIntegrable _ _
      · intro t ht
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le
    have h2 : ∫ t in (0 : ℝ)..T, D * Real.exp (-t / τ) = D * (τ * (1 - Real.exp (-T / τ))) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have : ∀ t : ℝ, Real.exp (-t / τ) = Real.exp ((-τ⁻¹) * t) := by
        intro t; congr 1; field_simp
      simp_rw [this]
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by simp [hτ.ne'])]
      simp only [integral_exp, mul_zero, Real.exp_zero]
      rw [smul_eq_mul]
      rw [inv_neg, inv_inv]; ring
    have h3 : 0 ≤ Real.exp (-T / τ) := (Real.exp_pos _).le
    refine h1.trans ?_
    rw [h2]
    have : D * (τ * (1 - Real.exp (-T / τ))) ≤ D * τ := by
      have := mul_nonneg hD (mul_nonneg hτ.le h3)
      nlinarith
    exact this
  rw [abs_mul, abs_mul, abs_of_nonneg hη]
  calc η * |e₁ 0 - e₂ 0| * |∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)|
      ≤ η * |e₁ 0 - e₂ 0| * (D * τ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
