-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-03T07:48:49.93917+00:00
-- url     : https://prove2.me/submissions/5bbc5591-69bc-4258-bc6b-de6e4f580bfe

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter Topology

/-- The step countermodel: `2` before `1`, `1` from `1` on. -/
noncomputable def stepf (x : ℝ) : ℝ := if x < 1 then 2 else 1

theorem stepf_eventuallyEq_of_lt {x : ℝ} (h : x < 1) :
    stepf =ᶠ[𝓝 x] fun _ => (2 : ℝ) :=
  Filter.Eventually.mono (Iio_mem_nhds h) fun y hy => if_pos hy

theorem stepf_eventuallyEq_of_gt {x : ℝ} (h : 1 < x) :
    stepf =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
  Filter.Eventually.mono (Ioi_mem_nhds h) fun y hy =>
    if_neg (not_lt.2 (le_of_lt hy))

theorem stepf_not_differentiableAt_one : ¬ DifferentiableAt ℝ stepf 1 := by
  intro hd
  have hc : Tendsto stepf (𝓝 1) (𝓝 (stepf 1)) := hd.continuousAt
  have heq : stepf =ᶠ[𝓝[<] 1] fun _ => (2 : ℝ) :=
    eventually_nhdsWithin_of_forall fun y hy => if_pos hy
  have hleft : Tendsto stepf (𝓝[<] 1) (𝓝 (2 : ℝ)) :=
    (tendsto_congr' heq).2 tendsto_const_nhds
  have hlim : Tendsto stepf (𝓝[<] 1) (𝓝 (stepf 1)) :=
    hc.mono_left nhdsWithin_le_nhds
  have h12 : stepf 1 = 2 := tendsto_nhds_unique hlim hleft
  have h11 : stepf 1 = 1 := if_neg (lt_irrefl 1)
  rw [h11] at h12
  norm_num at h12

theorem stepf_deriv : deriv stepf = 0 := by
  funext x
  rcases lt_trichotomy x 1 with h | h | h
  · rw [Filter.EventuallyEq.deriv_eq (stepf_eventuallyEq_of_lt h)]
    simp
  · subst h
    exact deriv_zero_of_not_differentiableAt stepf_not_differentiableAt_one
  · rw [Filter.EventuallyEq.deriv_eq (stepf_eventuallyEq_of_gt h)]
    simp

theorem stepf_iteratedDeriv_succ : ∀ k : ℕ, iteratedDeriv (k + 1) stepf = 0 := by
  intro k
  induction k with
  | zero => rw [iteratedDeriv_one]; exact stepf_deriv
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    simp

theorem stepf_hyp :
    ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k stepf x := by
  intro k x _hx
  cases k with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul]
    by_cases h : x < 1
    · have h2 : stepf x = 2 := if_pos h
      rw [h2]
      norm_num
    · have h1 : stepf x = 1 := if_neg h
      rw [h1]
      norm_num
  | succ k =>
    rw [stepf_iteratedDeriv_succ k]
    simp

theorem solution :
    ¬ (∀ f : ℝ → ℝ,
      (∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x) →
      ∃ σ : Measure ℝ, σ (Set.Iic 0) = 0 ∧
        ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ) := by
  intro h
  obtain ⟨σ, _hσ0, hσeq⟩ := h stepf stepf_hyp
  -- The representing identity at points left of the jump gives the value `2`.
  have hval : ∀ x : ℝ, 0 < x → x < 1 →
      (∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ) = 2 := by
    intro x hx0 hx1
    rw [← hσeq x hx0]
    exact if_pos hx1
  -- … and the value `1` at the jump point itself.
  have hval1 : (∫ t in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * t) ∂σ) = 1 := by
    rw [← hσeq 1 one_pos]
    exact if_neg (lt_irrefl 1)
  -- Integrability of the dominator `t ↦ exp (-t / 2)`: at `x = 1 / 2` the
  -- integral equals `2 ≠ 0`, so it cannot be the junk value of a
  -- non-integrable integrand.
  have hInt : Integrable (fun t => Real.exp (-(1 / 2 : ℝ) * t))
      (σ.restrict (Set.Ici 0)) := by
    by_contra hni
    have h2 := hval (1 / 2) (by norm_num) (by norm_num)
    rw [MeasureTheory.integral_undef hni] at h2
    norm_num at h2
  -- The sequence `xₙ = 1 - 1 / (n + 2)` increases to `1` from below.
  set xn : ℕ → ℝ := fun n => 1 - 1 / (n + 2 : ℝ) with hxn
  have hxn_ge : ∀ n, (1 / 2 : ℝ) ≤ xn n := by
    intro n
    have hle : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hxn]
    linarith
  have hxn_lt : ∀ n, xn n < 1 := by
    intro n
    simp only [hxn]
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    linarith
  have hxn_pos : ∀ n, 0 < xn n :=
    fun n => lt_of_lt_of_le (by norm_num) (hxn_ge n)
  have hxn_lim : Tendsto xn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat (2 : ℕ))
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] at hc
      exact hc
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop
        (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub h0
    rw [hxn]
    simpa using hsub
  -- Dominated convergence: the representing integral is continuous at `1`.
  have hDCT : Tendsto
      (fun n => ∫ t in Set.Ici (0 : ℝ), Real.exp (-(xn n) * t) ∂σ) atTop
      (𝓝 (∫ t in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * t) ∂σ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun t => Real.exp (-(1 / 2 : ℝ) * t))
    · intro n
      have hcont : Continuous fun t => Real.exp (-(xn n) * t) :=
        Real.continuous_exp.comp (continuous_id.const_mul (-(xn n)))
      exact hcont.aestronglyMeasurable
    · exact hInt
    · intro n
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici]
        with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.2
      have ht0 : (0 : ℝ) ≤ t := ht
      have hmul := mul_le_mul_of_nonneg_right (hxn_ge n) ht0
      rw [neg_mul, neg_mul]
      exact neg_le_neg hmul
    · apply Filter.Eventually.of_forall
      intro t
      apply (Real.continuous_exp.tendsto _).comp
      exact (hxn_lim.neg).mul tendsto_const_nhds
  -- But the integral along `xₙ` is constantly `2`, while at `1` it is `1`.
  have hconst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop
      (𝓝 (∫ t in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * t) ∂σ)) :=
    hDCT.congr fun n => hval (xn n) (hxn_pos n) (hxn_lt n)
  have hlim2 := tendsto_nhds_unique hconst tendsto_const_nhds
  rw [hval1] at hlim2
  norm_num at hlim2
