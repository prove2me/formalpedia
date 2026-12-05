-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_bernstein_deriv
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T08:05:42.161072+00:00
-- url     : https://prove2.me/submissions/b7c2bbef-4f6b-4402-868a-69f32428f83c

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH),
    ContDiffOn ℝ (⊤ : ℕ∞) κ (Set.Ioi 0) ∧
    (∀ θ : ℝ, 0 < θ →
      deriv κ θ = d0 + ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ θ : ℝ, 0 < θ →
      iteratedDeriv k κ θ =
        (-1 : ℝ) ^ (k + 1) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-θ * x) ∂νH) := by
  intro a0 d0 νH κ hνH0 hνHint hκrep
  -- Abbreviations: μ is νH restricted to (0,∞); F and G are the integral functions.
  set μ : Measure ℝ := νH.restrict (Set.Ioi 0) with hμdef
  set F : ℝ → ℝ := fun θ => ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH with hFdef
  set G : ℕ → ℝ → ℝ := fun k θ => ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-θ * x) ∂νH with hGdef
  set κt : ℝ → ℝ := fun θ => a0 + d0 * θ + F θ with hκtdef
  have hminInt : Integrable (fun x : ℝ => min x 1) μ := hνHint
  have hexp_le_one : ∀ y : ℝ, y ≤ 0 → Real.exp y ≤ 1 :=
    fun y hy => by simpa using Real.exp_monotone hy
  -- The key dominator bound: for m ≥ 1, c ≤ θ, x > 0,
  -- x^m * exp(-θx) ≤ C * min x 1 with C = max 1 ((m+1)! / c^(m+1)).
  have hbound : ∀ (m : ℕ) (c θ : ℝ), 1 ≤ m → 0 < c → c ≤ θ → ∀ x : ℝ, 0 < x →
      x ^ m * Real.exp (-θ * x) ≤ max 1 ((Nat.factorial (m + 1) : ℝ) / c ^ (m + 1)) * min x 1 := by
    intro m c θ hm hc hcθ x hx
    set C : ℝ := max 1 ((Nat.factorial (m + 1) : ℝ) / c ^ (m + 1)) with hCdef
    have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
    have hCnn : (0 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) / c ^ (m + 1) :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le _)
    have hexple : Real.exp (-θ * x) ≤ Real.exp (-c * x) := by
      apply Real.exp_le_exp.mpr
      have : c * x ≤ θ * x := mul_le_mul_of_nonneg_right hcθ hx.le
      linarith
    by_cases hx1 : x ≤ 1
    · have h1 : x ^ m * Real.exp (-θ * x) ≤ x ^ m := by
        apply mul_le_of_le_one_right (pow_nonneg hx.le m)
        apply hexp_le_one
        have : (0:ℝ) ≤ θ * x := mul_nonneg (le_trans hc.le hcθ) hx.le
        linarith
      have h2 : x ^ m ≤ x := by
        have h : x ^ m ≤ x ^ 1 := pow_le_pow_of_le_one hx.le hx1 (by exact_mod_cast hm)
        simpa using h
      rw [min_eq_left hx1]
      calc x ^ m * Real.exp (-θ * x) ≤ x := le_trans h1 h2
        _ ≤ C * x := by
          apply le_mul_of_one_le_left hx.le hC1
    · have hx1' : (1:ℝ) ≤ x := le_of_lt (lt_of_not_ge hx1)
      rw [min_eq_right hx1']
      have hfac : (c * x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp (c * x) := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hx.le) (m + 2))
        apply Finset.single_le_sum (f := fun k => (c * x) ^ k / (Nat.factorial k : ℝ))
          (fun k _ => by positivity)
        simp only [Finset.mem_range]
        omega
      have hkey : (c * x) ^ (m + 1) * Real.exp (-c * x) ≤ (Nat.factorial (m + 1) : ℝ) := by
        have hfac2 : (c * x) ^ (m + 1) ≤ (Nat.factorial (m + 1) : ℝ) * Real.exp (c * x) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at hfac
          linarith [hfac]
        have hprod : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
          have e : -c * x = -(c * x) := by ring
          rw [e, ← Real.exp_add]
          simp
        calc (c * x) ^ (m + 1) * Real.exp (-c * x)
            ≤ ((Nat.factorial (m + 1) : ℝ) * Real.exp (c * x)) * Real.exp (-c * x) :=
              mul_le_mul_of_nonneg_right hfac2 (Real.exp_pos _).le
          _ = (Nat.factorial (m + 1) : ℝ) * (Real.exp (c * x) * Real.exp (-c * x)) := by ring
          _ = (Nat.factorial (m + 1) : ℝ) := by rw [hprod, mul_one]
      have hexp2 : Real.exp (-c * x) ≤ (Nat.factorial (m + 1) : ℝ) / (c * x) ^ (m + 1) := by
        rw [le_div_iff₀ (pow_pos (mul_pos hc hx) _)]
        calc Real.exp (-c * x) * (c * x) ^ (m + 1)
            = (c * x) ^ (m + 1) * Real.exp (-c * x) := by ring
          _ ≤ (Nat.factorial (m + 1) : ℝ) := hkey
      have h3 : x ^ m * Real.exp (-θ * x) ≤ x ^ m * ((Nat.factorial (m + 1) : ℝ) / (c * x) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans hexple hexp2) (pow_nonneg hx.le m)
      have h4 : x ^ m * ((Nat.factorial (m + 1) : ℝ) / (c * x) ^ (m + 1)) = ((Nat.factorial (m + 1) : ℝ) / c ^ (m + 1)) / x := by
        rw [mul_pow]
        field_simp
        ring
      have h5 : ((Nat.factorial (m + 1) : ℝ) / c ^ (m + 1)) / x ≤ (Nat.factorial (m + 1) : ℝ) / c ^ (m + 1) :=
        div_le_self hCnn hx1'
      calc x ^ m * Real.exp (-θ * x) ≤ ((Nat.factorial (m + 1) : ℝ) / c ^ (m + 1)) / x := by
            rw [← h4]; exact h3
        _ ≤ (Nat.factorial (m + 1) : ℝ) / c ^ (m + 1) := h5
        _ ≤ C * 1 := by
          rw [mul_one]; exact le_max_right _ _
  -- Measurability helpers.
  have hmeasG : ∀ (k : ℕ) (θ : ℝ),
      AEStronglyMeasurable (fun x : ℝ => x ^ k * Real.exp (-θ * x)) μ := by
    intro k θ
    apply Measurable.aestronglyMeasurable
    exact (measurable_id.pow_const k).mul
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id)))
  have hmeasF : ∀ θ : ℝ,
      AEStronglyMeasurable (fun x : ℝ => 1 - Real.exp (-θ * x)) μ := by
    intro θ
    apply Measurable.aestronglyMeasurable
    exact measurable_const.sub
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id)))
  -- Integrability of the G-integrand at θ > 0, for k ≥ 1.
  have hintG : ∀ (k : ℕ) (θ : ℝ), 1 ≤ k → 0 < θ →
      Integrable (fun x : ℝ => x ^ k * Real.exp (-θ * x)) μ := by
    intro k θ hk hθ
    set C : ℝ := max 1 ((Nat.factorial (k + 1) : ℝ) / θ ^ (k + 1)) with hCdef
    apply Integrable.mono' (hminInt.const_mul C) (hmeasG k θ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le k) (Real.exp_pos _).le)]
    have h := hbound k θ θ hk hθ le_rfl x hx0
    -- h : x^k * exp(-θ*x) ≤ max 1 ((k+1)!/θ^(k+1)) * min x 1 ; goal matches after unfolding C
    exact h
  -- Integrability of the F-integrand at θ > 0.
  have hintF : ∀ θ : ℝ, 0 < θ →
      Integrable (fun x : ℝ => 1 - Real.exp (-θ * x)) μ := by
    intro θ hθ
    set C : ℝ := max 1 θ with hCdef
    apply Integrable.mono' (hminInt.const_mul C) (hmeasF θ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hexp_le : Real.exp (-θ * x) ≤ 1 :=
      hexp_le_one _ (by have : (0:ℝ) ≤ θ * x := mul_nonneg hθ.le hx0.le; linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - Real.exp (-θ * x))]
    by_cases hx1 : x ≤ 1
    · rw [min_eq_left hx1]
      have hle : 1 - Real.exp (-θ * x) ≤ θ * x := by
        have h := Real.add_one_le_exp (-(θ * x))
        have e : -(θ * x) = -θ * x := by ring
        rw [e] at h
        linarith
      calc 1 - Real.exp (-θ * x) ≤ θ * x := hle
        _ ≤ C * x := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          exact le_max_right _ _
    · have hx1' : (1:ℝ) ≤ x := le_of_lt (lt_of_not_ge hx1)
      rw [min_eq_right hx1']
      calc 1 - Real.exp (-θ * x) ≤ 1 := by
            have := (Real.exp_pos (-θ * x)).le; linarith
        _ ≤ C * 1 := by rw [mul_one]; exact le_max_left _ _
  -- Pointwise derivative of the exponential factor.
  have hexpDeriv : ∀ (x θ : ℝ),
      HasDerivAt (fun θ' : ℝ => Real.exp (-θ' * x)) (Real.exp (-θ * x) * (-x)) θ := by
    intro x θ
    have h1 : HasDerivAt (fun θ' : ℝ => (-θ') * x) (-x) θ := by
      have h := ((hasDerivAt_id θ).neg).mul_const x
      simpa using h
    exact h1.exp
  have hGintegrandDeriv : ∀ (k : ℕ) (x θ : ℝ),
      HasDerivAt (fun θ' : ℝ => x ^ k * Real.exp (-θ' * x))
        (-(x ^ (k + 1) * Real.exp (-θ * x))) θ := by
    intro k x θ
    have h := (hexpDeriv x θ).const_mul (x ^ k)
    apply h.congr_deriv
    rw [pow_succ]; ring
  have hFintegrandDeriv : ∀ (x θ : ℝ),
      HasDerivAt (fun θ' : ℝ => 1 - Real.exp (-θ' * x))
        (x * Real.exp (-θ * x)) θ := by
    intro x θ
    have h := (hasDerivAt_const θ (1:ℝ)).sub (hexpDeriv x θ)
    apply h.congr_deriv
    ring
  -- Differentiation under the integral: G.
  have hGderiv : ∀ (k : ℕ) (θ0 : ℝ), 1 ≤ k → 0 < θ0 →
      HasDerivAt (G k) (-(G (k + 1) θ0)) θ0 := by
    intro k θ0 hk hθ0
    set c : ℝ := θ0 / 2 with hcdef
    have hc : 0 < c := by linarith
    set C : ℝ := max 1 ((Nat.factorial (k + 1 + 1) : ℝ) / c ^ (k + 1 + 1)) with hCdef
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun θ x : ℝ => x ^ k * Real.exp (-θ * x))
      (F' := fun θ x : ℝ => -(x ^ (k + 1) * Real.exp (-θ * x)))
      (s := Metric.ball θ0 c) (bound := fun x : ℝ => C * min x 1)
      (Metric.ball_mem_nhds θ0 hc)
      (by filter_upwards with θ; exact hmeasG k θ)
      (hintG k θ0 hk hθ0)
      (by
        have := hmeasG (k + 1) θ0
        exact this.neg)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx θ hθ
        have hx0 : 0 < x := hx
        have hθc : c ≤ θ := by
          have hmem : dist θ θ0 < c := Metric.mem_ball.mp hθ
          rw [Real.dist_eq] at hmem
          have := (abs_lt.mp hmem).1
          linarith
        rw [Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le _) (Real.exp_pos _).le)]
        exact hbound (k + 1) c θ (by omega) hc hθc x hx0)
      (hminInt.const_mul C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx θ hθ
        exact hGintegrandDeriv k x θ)
    have h2 := h.2
    rw [integral_neg] at h2
    -- h2 : HasDerivAt (fun θ => ∫ a, (fun θ x => ...) θ a ∂μ) (-∫ ...) θ0
    exact h2
  -- Differentiation under the integral: F.
  have hFderiv : ∀ θ0 : ℝ, 0 < θ0 → HasDerivAt F (G 1 θ0) θ0 := by
    intro θ0 hθ0
    set c : ℝ := θ0 / 2 with hcdef
    have hc : 0 < c := by linarith
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun θ x : ℝ => 1 - Real.exp (-θ * x))
      (F' := fun θ x : ℝ => x * Real.exp (-θ * x))
      (s := Metric.ball θ0 c)
      (bound := fun x : ℝ => max 1 ((Nat.factorial (1 + 1) : ℝ) / c ^ (1 + 1)) * min x 1)
      (Metric.ball_mem_nhds θ0 hc)
      (by filter_upwards with θ; exact hmeasF θ)
      (hintF θ0 hθ0)
      (by
        have := hmeasG 1 θ0
        simpa using this)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx θ hθ
        have hx0 : 0 < x := hx
        have hθc : c ≤ θ := by
          have hmem : dist θ θ0 < c := Metric.mem_ball.mp hθ
          rw [Real.dist_eq] at hmem
          have := (abs_lt.mp hmem).1
          linarith
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)]
        have hb := hbound 1 c θ le_rfl hc hθc x hx0
        simpa using hb)
      (hminInt.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx θ hθ
        exact hFintegrandDeriv x θ)
    have h2 := h.2
    simpa [hFdef, hGdef] using h2
  -- Derivative of κt.
  have hκtderiv : ∀ θ0 : ℝ, 0 < θ0 → HasDerivAt κt (d0 + G 1 θ0) θ0 := by
    intro θ0 hθ0
    have hlin : HasDerivAt (fun θ : ℝ => d0 * θ) d0 θ0 := by
      have h := (hasDerivAt_id θ0).const_mul d0
      rwa [mul_one] at h
    have h1 : HasDerivAt (fun θ : ℝ => a0 + d0 * θ) d0 θ0 := by
      have h := hlin.add_const a0
      have e : (fun θ : ℝ => a0 + d0 * θ) =ᶠ[nhds θ0] (fun θ => d0 * θ + a0) :=
        Filter.Eventually.of_forall fun θ => by ring
      exact e.hasDerivAt_iff.mpr h
    have h2 := h1.add (hFderiv θ0 hθ0)
    have e : κt =ᶠ[nhds θ0] ((fun θ : ℝ => a0 + d0 * θ) + F) :=
      Filter.Eventually.of_forall fun θ => by simp [hκtdef]
    exact e.hasDerivAt_iff.mpr h2
  -- κ agrees with κt on Ici 0, hence eventually near any θ > 0.
  have hκeq : ∀ θ : ℝ, 0 < θ → κ =ᶠ[nhds θ] κt := by
    intro θ hθ
    have hmem : Set.Ioi (0:ℝ) ∈ nhds θ := isOpen_Ioi.mem_nhds hθ
    filter_upwards [hmem] with θ' hθ'
    have hθ'0 : (0:ℝ) ≤ θ' := le_of_lt hθ'
    simp [hκrep θ' hθ'0, hκtdef, hFdef, hμdef]
  -- Formula for iterated derivatives of κ, k ≥ 1.
  have hformula : ∀ k : ℕ, 1 ≤ k → ∀ θ : ℝ, 0 < θ →
      iteratedDeriv k κ θ =
        (if k = 1 then d0 else 0) + (-1 : ℝ) ^ (k + 1) * G k θ := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk θ hθ
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add]
        have hd : deriv κ θ = d0 + G 1 θ := by
          have h1 : deriv κ θ = deriv κt θ :=
            Filter.EventuallyEq.deriv_eq (hκeq θ hθ)
          rw [h1]
          exact (hκtderiv θ hθ).deriv
        simp [iteratedDeriv_one, hd]
      · have hk1 : 1 ≤ k := by omega
        have hstep : iteratedDeriv (k + 1) κ θ =
            deriv (fun θ' => (if k = 1 then d0 else 0) + (-1 : ℝ) ^ (k + 1) * G k θ') θ := by
          rw [iteratedDeriv_succ]
          apply Filter.EventuallyEq.deriv_eq
          have hmem : Set.Ioi (0:ℝ) ∈ nhds θ := isOpen_Ioi.mem_nhds hθ
          filter_upwards [hmem] with θ' hθ'
          exact ih hk1 θ' hθ'
        rw [hstep]
        have hderivH : HasDerivAt
            (fun θ' => (if k = 1 then d0 else 0) + (-1 : ℝ) ^ (k + 1) * G k θ')
            ((-1 : ℝ) ^ (k + 1) * (-(G (k + 1) θ))) θ := by
          have h := ((hGderiv k θ hk1 hθ).const_mul ((-1 : ℝ) ^ (k + 1))).add_const
            (if k = 1 then d0 else 0)
          have e : (fun θ' => (if k = 1 then d0 else 0) + (-1 : ℝ) ^ (k + 1) * G k θ')
              =ᶠ[nhds θ] (fun θ' => (-1 : ℝ) ^ (k + 1) * G k θ' +
                (if k = 1 then d0 else 0)) :=
            Filter.Eventually.of_forall fun θ' => by ring
          exact e.hasDerivAt_iff.mpr h
        rw [hderivH.deriv]
        have hk2 : (k + 1 : ℕ) ≠ 1 := by omega
        rw [if_neg hk2]
        simp only [zero_add]
        have e : (-1 : ℝ) ^ (k + 1) * (-(G (k + 1) θ)) =
            (-1 : ℝ) ^ (k + 1 + 1) * G (k + 1) θ := by
          rw [pow_succ]; ring
        rw [e]
  -- Conclusions (2) and (3).
  have hconcl2 : ∀ θ : ℝ, 0 < θ →
      deriv κ θ = d0 + ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH := by
    intro θ hθ
    have h := hformula 1 le_rfl θ hθ
    rw [iteratedDeriv_one] at h
    have e : G 1 θ = ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH := by
      simp [hGdef, pow_one]
    rw [e] at h
    simpa using h
  have hconcl3 : ∀ k : ℕ, 2 ≤ k → ∀ θ : ℝ, 0 < θ →
      iteratedDeriv k κ θ =
        (-1 : ℝ) ^ (k + 1) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-θ * x) ∂νH := by
    intro k hk θ hθ
    have h := hformula k (by omega) θ hθ
    rw [h]
    have hk1 : k ≠ 1 := by omega
    rw [if_neg hk1]
    simp only [zero_add]
    rfl
  -- ContDiffOn: simultaneous induction on n.
  have hCD : ∀ n : ℕ, ContDiffOn ℝ n κt (Set.Ioi 0) ∧
      ∀ k : ℕ, 1 ≤ k → ContDiffOn ℝ n (G k) (Set.Ioi 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun k hk => ?_⟩
      · have h0 : ContDiffOn ℝ (0 : ℕ) κt (Set.Ioi 0) :=
          contDiffOn_zero.mpr fun θ hθ => (hκtderiv θ hθ).continuousAt.continuousWithinAt
        exact h0
      · have h0 : ContDiffOn ℝ (0 : ℕ) (G k) (Set.Ioi 0) :=
          contDiffOn_zero.mpr fun θ hθ => (hGderiv k θ hk hθ).continuousAt.continuousWithinAt
        exact h0
    | succ n ih =>
      obtain ⟨ihκ, ihG⟩ := ih
      have hdiffκ : DifferentiableOn ℝ κt (Set.Ioi 0) :=
        fun θ hθ => (hκtderiv θ hθ).differentiableAt.differentiableWithinAt
      have hderivκ : ContDiffOn ℝ n (deriv κt) (Set.Ioi 0) := by
        apply ContDiffOn.congr (f := fun θ => d0 + G 1 θ)
        · exact contDiffOn_const.add (ihG 1 le_rfl)
        · intro θ hθ
          exact (hκtderiv θ hθ).deriv
      have hκ : ContDiffOn ℝ (n + 1) κt (Set.Ioi 0) := by
        have h := (contDiffOn_succ_iff_deriv_of_isOpen (s := Set.Ioi (0:ℝ)) isOpen_Ioi).mpr
          ⟨hdiffκ, by simp, hderivκ⟩
        simpa using h
      refine ⟨hκ, fun k hk => ?_⟩
      have hdiffG : DifferentiableOn ℝ (G k) (Set.Ioi 0) :=
        fun θ hθ => (hGderiv k θ hk hθ).differentiableAt.differentiableWithinAt
      have hderivG : ContDiffOn ℝ n (deriv (G k)) (Set.Ioi 0) := by
        apply ContDiffOn.congr (f := fun θ => -(G (k + 1) θ))
        · exact (ihG (k + 1) (by omega)).neg
        · intro θ hθ
          exact (hGderiv k θ hk hθ).deriv
      have h := (contDiffOn_succ_iff_deriv_of_isOpen (s := Set.Ioi (0:ℝ)) isOpen_Ioi).mpr
        ⟨hdiffG, by simp, hderivG⟩
      simpa using h
  have hCDtop : ContDiffOn ℝ (⊤ : ℕ∞) κt (Set.Ioi 0) := by
    exact contDiffOn_infty.mpr fun n => (hCD n).1
  have hCDκ : ContDiffOn ℝ (⊤ : ℕ∞) κ (Set.Ioi 0) := by
    apply ContDiffOn.congr hCDtop
    intro θ hθ
    have hθ0 : (0:ℝ) ≤ θ := le_of_lt hθ
    simp [hκrep θ hθ0, hκtdef, hFdef, hμdef]
  exact ⟨hCDκ, hconcl2, hconcl3⟩
