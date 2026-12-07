-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_psi_c1_on_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:17:09.232517+00:00
-- url     : https://prove2.me/submissions/b4508ddf-227b-4077-a31e-dd44807988f9

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The second-order min-function is integrable against any branching
mechanism's jump measure, by the `second_order_integrable` field. -/
private lemma min_one_sq_integrable (T : Mechanism.Parameters) :
    Integrable (fun z : ℝ≥0 => min (1 : ℝ) ((z : ℝ) ^ 2)) T.jumps := by
  have hmeas : Measurable (fun z : ℝ≥0 => min (1 : ℝ) ((z : ℝ) ^ 2)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z : ℝ≥0 =>
    le_min zero_le_one (sq_nonneg _)))]
  have heq : (∫⁻ z : ℝ≥0, ENNReal.ofReal (min (1 : ℝ) ((z : ℝ) ^ 2)) ∂ T.jumps)
      = ∫⁻ z : ℝ≥0, min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps := by
    apply lintegral_congr_ae
    filter_upwards with z
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  rw [heq]
  exact T.second_order_integrable

/-- Pointwise domination of the derivative integrand on `δ ≤ x ≤ M`:
for small jumps it is at most `M • z²`, for large jumps at most `1 / (e • δ)`. -/
private lemma derivIntegrand_norm_le {δ M x : ℝ} (hδ : 0 < δ) (hxδ : δ ≤ x) (hxM : x ≤ M)
    (z : ℝ≥0) :
    ‖-(z : ℝ) * Real.exp (-x * (z : ℝ)) + (if z < 1 then (z : ℝ) else 0)‖
      ≤ max M (1 / (Real.exp 1 * δ)) * min (1 : ℝ) ((z : ℝ) ^ 2) := by
  have hc0 : (0 : ℝ) ≤ (z : ℝ) := NNReal.coe_nonneg _
  have hx0 : (0 : ℝ) ≤ x := le_trans hδ.le hxδ
  by_cases hz : z < 1
  · have hc1 : (z : ℝ) < 1 := by exact_mod_cast hz
    have hmin : min (1 : ℝ) ((z : ℝ) ^ 2) = (z : ℝ) ^ 2 := by
      apply min_eq_right
      calc (z : ℝ) ^ 2 = (z : ℝ) * (z : ℝ) := by ring
        _ ≤ (z : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left (le_of_lt hc1) hc0
        _ = (z : ℝ) := mul_one _
        _ ≤ 1 := le_of_lt hc1
    rw [hmin]
    have hexp_le : Real.exp (-x * (z : ℝ)) ≤ 1 := by
      have h : -x * (z : ℝ) ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hx0 hc0)
      calc Real.exp (-x * (z : ℝ)) ≤ Real.exp 0 := Real.exp_le_exp.mpr h
        _ = 1 := Real.exp_zero
    have hle : 1 - Real.exp (-x * (z : ℝ)) ≤ x * (z : ℝ) := by
      have h := Real.add_one_le_exp (-x * (z : ℝ))
      linarith
    have hform : -(z : ℝ) * Real.exp (-x * (z : ℝ)) + (if z < 1 then (z : ℝ) else 0)
        = (z : ℝ) * (1 - Real.exp (-x * (z : ℝ))) := by
      rw [if_pos hz]; ring
    rw [hform, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-x * (z : ℝ))))]
    calc (z : ℝ) * (1 - Real.exp (-x * (z : ℝ)))
        ≤ (z : ℝ) * (x * (z : ℝ)) := mul_le_mul_of_nonneg_left hle hc0
      _ = x * (z : ℝ) ^ 2 := by ring
      _ ≤ M * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hxM (sq_nonneg _)
      _ ≤ max M (1 / (Real.exp 1 * δ)) * (z : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hc1 : (1 : ℝ) ≤ (z : ℝ) := by
      have h : (1 : ℝ≥0) ≤ z := not_lt.mp hz
      exact_mod_cast h
    have hmin : min (1 : ℝ) ((z : ℝ) ^ 2) = 1 := by
      apply min_eq_left
      nlinarith [hc1, hc0, mul_nonneg (show (0 : ℝ) ≤ (z : ℝ) - 1 by linarith)
        (show (0 : ℝ) ≤ (z : ℝ) + 1 by linarith)]
    rw [hmin, if_neg hz]
    have hnorm : ‖-(z : ℝ) * Real.exp (-x * (z : ℝ)) + 0‖
        = (z : ℝ) * Real.exp (-x * (z : ℝ)) := by
      rw [add_zero, Real.norm_eq_abs,
        abs_of_nonpos (by
          have : (0 : ℝ) ≤ (z : ℝ) * Real.exp (-x * (z : ℝ)) :=
            mul_nonneg hc0 (Real.exp_pos _).le
          linarith)]
      ring
    rw [hnorm]
    have h1 : (z : ℝ) * Real.exp (-x * (z : ℝ)) ≤ (z : ℝ) * Real.exp (-δ * (z : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hxδ hc0)
    have hy : (δ * (z : ℝ)) * Real.exp (-(δ * (z : ℝ))) ≤ 1 / Real.exp 1 := by
      have h3 : δ * (z : ℝ) ≤ Real.exp (δ * (z : ℝ)) / Real.exp 1 := by
        have h := Real.add_one_le_exp (δ * (z : ℝ) - 1)
        rw [Real.exp_sub] at h
        have h' : δ * (z : ℝ) - 1 + 1 = δ * (z : ℝ) := by ring
        rw [h'] at h
        exact h
      have h4 : δ * (z : ℝ) * Real.exp 1 ≤ Real.exp (δ * (z : ℝ)) :=
        (le_div_iff₀ (Real.exp_pos 1)).mp h3
      have h5 : (δ * (z : ℝ)) * (Real.exp (δ * (z : ℝ)))⁻¹ ≤ 1 / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        have hrw : δ * (z : ℝ) * (Real.exp (δ * (z : ℝ)))⁻¹ * Real.exp 1
            = (δ * (z : ℝ) * Real.exp 1) * (Real.exp (δ * (z : ℝ)))⁻¹ := by ring
        rw [hrw, mul_inv_le_iff₀ (Real.exp_pos _)]
        simpa using h4
      rw [Real.exp_neg]
      exact h5
    have h2 : (z : ℝ) * Real.exp (-δ * (z : ℝ)) ≤ 1 / (Real.exp 1 * δ) := by
      have hform : (z : ℝ) * Real.exp (-δ * (z : ℝ))
          = (1 / δ) * ((δ * (z : ℝ)) * Real.exp (-(δ * (z : ℝ)))) := by
        have e : -δ * (z : ℝ) = -(δ * (z : ℝ)) := by ring
        rw [e]
        have hc' : (1 / δ) * (δ * (z : ℝ)) = (z : ℝ) := by field_simp
        calc (z : ℝ) * Real.exp (-(δ * (z : ℝ)))
            = ((1 / δ) * (δ * (z : ℝ))) * Real.exp (-(δ * (z : ℝ))) := by rw [hc']
          _ = (1 / δ) * ((δ * (z : ℝ)) * Real.exp (-(δ * (z : ℝ)))) := by ring
      rw [hform]
      calc (1 / δ) * ((δ * (z : ℝ)) * Real.exp (-(δ * (z : ℝ))))
          ≤ (1 / δ) * (1 / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = 1 / (Real.exp 1 * δ) := by
            rw [one_div, one_div, one_div, ← mul_inv, mul_comm δ (Real.exp 1)]
    calc (z : ℝ) * Real.exp (-x * (z : ℝ))
        ≤ (z : ℝ) * Real.exp (-δ * (z : ℝ)) := h1
      _ ≤ 1 / (Real.exp 1 * δ) := h2
      _ ≤ max M (1 / (Real.exp 1 * δ)) * 1 := by
          rw [mul_one]; exact le_max_right _ _

/-- The derivative integrand is measurable in the jump variable. -/
private lemma derivIntegrand_measurable (x : ℝ) :
    Measurable (fun z : ℝ≥0 => -(z : ℝ) * Real.exp (-x * (z : ℝ))
      + (if z < 1 then (z : ℝ) else 0)) := by
  have hcoe : Measurable (fun z : ℝ≥0 => (z : ℝ)) := NNReal.continuous_coe.measurable
  have h1 : Measurable (fun z : ℝ≥0 => -(z : ℝ) * Real.exp (-x * (z : ℝ))) :=
    hcoe.neg.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hcoe))
  have h2 : Measurable (fun z : ℝ≥0 => if z < 1 then (z : ℝ) else 0) := by
    have hind : Measurable ((Set.Iio (1 : ℝ≥0)).indicator (fun z : ℝ≥0 => (z : ℝ))) :=
      hcoe.indicator measurableSet_Iio
    have heq : (fun z : ℝ≥0 => if z < 1 then (z : ℝ) else (0 : ℝ))
        = (Set.Iio (1 : ℝ≥0)).indicator (fun z : ℝ≥0 => (z : ℝ)) := by
      funext z
      by_cases hz : z < 1 <;> simp [Set.indicator, hz]
    rw [heq]
    exact hind
  exact h1.add h2

/-- The derivative integrand is continuous in the parameter. -/
private lemma derivIntegrand_continuous (z : ℝ≥0) :
    Continuous (fun v : ℝ => -(z : ℝ) * Real.exp (-v * (z : ℝ))
      + (if z < 1 then (z : ℝ) else 0)) := by
  have h1 : Continuous (fun v : ℝ => -(z : ℝ) * Real.exp (-v * (z : ℝ))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
  exact h1.add continuous_const

/-- Differentiating the jump integrand in the parameter, for positive parameter. -/
private lemma jumpIntegrand_hasDerivAt (z : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Mechanism.jumpIntegrand (Real.toNNReal y) z)
      (-(z : ℝ) * Real.exp (-x * (z : ℝ)) + (if z < 1 then (z : ℝ) else 0)) x := by
  have hev : (fun y : ℝ => Mechanism.jumpIntegrand (Real.toNNReal y) z)
      =ᶠ[𝓝 x] (fun y : ℝ => Real.exp (-y * (z : ℝ)) - 1
        + (if z < 1 then y * (z : ℝ) else 0)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [Mechanism.jumpIntegrand]
    rw [Real.coe_toNNReal _ (Set.mem_Ioi.mp hy).le]
  have e1 : HasDerivAt (fun y : ℝ => Real.exp (-y * (z : ℝ)))
      (Real.exp (-x * (z : ℝ)) * (-(z : ℝ))) x := by
    have h : HasDerivAt (fun y : ℝ => -y * (z : ℝ)) (-(z : ℝ)) x := by
      have h2 := ((hasDerivAt_id x).neg).mul_const (z : ℝ)
      simpa using h2
    exact h.exp
  have key : HasDerivAt (fun y : ℝ => Real.exp (-y * (z : ℝ)) - 1
        + (if z < 1 then y * (z : ℝ) else 0))
      (-(z : ℝ) * Real.exp (-x * (z : ℝ)) + (if z < 1 then (z : ℝ) else 0)) x := by
    by_cases hz : z < 1
    · have e2 : HasDerivAt (fun y : ℝ => y * (z : ℝ)) (z : ℝ) x := by
        simpa using (hasDerivAt_id x).mul_const (z : ℝ)
      have e := (e1.sub_const (1 : ℝ)).add e2
      have hfun : (fun y : ℝ => Real.exp (-y * (z : ℝ)) - 1
            + (if z < 1 then y * (z : ℝ) else 0))
          = (fun y : ℝ => (Real.exp (-y * (z : ℝ)) - 1) + y * (z : ℝ)) := by
        funext y
        rw [if_pos hz]
      rw [hfun, if_pos hz]
      convert e using 1 <;> first | rfl | ring
    · have e := (e1.sub_const (1 : ℝ)).add (hasDerivAt_const x (0 : ℝ))
      have hfun : (fun y : ℝ => Real.exp (-y * (z : ℝ)) - 1
            + (if z < 1 then y * (z : ℝ) else 0))
          = (fun y : ℝ => (Real.exp (-y * (z : ℝ)) - 1) + 0) := by
        funext y
        rw [if_neg hz]
      rw [hfun, if_neg hz]
      convert e using 1 <;> first | rfl | ring
  exact key.congr_of_eventuallyEq hev

theorem solution (T : Mechanism.Parameters) :
    (∀ v : ℝ, 0 < v → HasDerivAt (fun x : ℝ => Mechanism.psi T (Real.toNNReal x))
      (-T.drift + (T.gaussianVariance : ℝ) * v +
        ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps) v) ∧
    ContinuousOn (fun v : ℝ => -T.drift + (T.gaussianVariance : ℝ) * v +
        ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps) (Ioi 0) := by
  obtain ⟨hint, _, _⟩ := Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have hbound_int : ∀ v₀ : ℝ, 0 < v₀ →
      Integrable (fun z : ℝ≥0 => max (3 * v₀ / 2) (1 / (Real.exp 1 * (v₀ / 2)))
        * min (1 : ℝ) ((z : ℝ) ^ 2)) T.jumps :=
    fun v₀ _ => (min_one_sq_integrable T).const_mul _
  have hbound : ∀ v₀ : ℝ, 0 < v₀ → ∀ᶠ v in 𝓝 v₀,
      ∀ᵐ (z : ℝ≥0) ∂ T.jumps, ‖-(z : ℝ) * Real.exp (-v * (z : ℝ))
        + (if z < 1 then (z : ℝ) else 0)‖
        ≤ max (3 * v₀ / 2) (1 / (Real.exp 1 * (v₀ / 2))) * min (1 : ℝ) ((z : ℝ) ^ 2) := by
    intro v₀ hv₀
    filter_upwards [Metric.ball_mem_nhds v₀ (show (0 : ℝ) < v₀ / 2 by linarith)] with v hv
    refine Eventually.of_forall (fun z => ?_)
    have hv' : dist v v₀ < v₀ / 2 := hv
    rw [Real.dist_eq] at hv'
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hv'
    exact derivIntegrand_norm_le (show (0 : ℝ) < v₀ / 2 by linarith)
      (by linarith) (by linarith) z
  constructor
  · intro v₀ hv₀
    obtain ⟨-, hIntDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball v₀ (v₀ / 2))
      (F := fun x z => Mechanism.jumpIntegrand (Real.toNNReal x) z)
      (F' := fun (x : ℝ) (z : ℝ≥0) => -(z : ℝ) * Real.exp (-x * (z : ℝ))
        + (if z < 1 then (z : ℝ) else 0))
      (bound := fun (z : ℝ≥0) => max (3 * v₀ / 2) (1 / (Real.exp 1 * (v₀ / 2)))
        * min (1 : ℝ) ((z : ℝ) ^ 2))
      (Metric.ball_mem_nhds v₀ (show (0 : ℝ) < v₀ / 2 by linarith))
      (Eventually.of_forall (fun x => (hint (Real.toNNReal x)).aestronglyMeasurable))
      (hint (Real.toNNReal v₀))
      (derivIntegrand_measurable v₀).aestronglyMeasurable
      (Eventually.of_forall (fun z x hx => by
        have hv' : dist x v₀ < v₀ / 2 := hx
        rw [Real.dist_eq] at hv'
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hv'
        exact derivIntegrand_norm_le (show (0 : ℝ) < v₀ / 2 by linarith)
          (by linarith) (by linarith) z))
      (hbound_int v₀ hv₀)
      (Eventually.of_forall (fun z x hx => by
        have hv' : dist x v₀ < v₀ / 2 := hx
        rw [Real.dist_eq] at hv'
        obtain ⟨hlo, -⟩ := abs_lt.mp hv'
        exact jumpIntegrand_hasDerivAt z (by linarith)))
    have hpsi : (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)) =ᶠ[𝓝 v₀]
        (fun x : ℝ => -(T.killing : ℝ) - T.drift * x
          + (T.gaussianVariance : ℝ) * x ^ 2 / 2
          + ∫ z : ℝ≥0, Mechanism.jumpIntegrand (Real.toNNReal x) z ∂ T.jumps) := by
      filter_upwards [Ioi_mem_nhds hv₀] with x hx
      simp only [Mechanism.psi]
      rw [Real.coe_toNNReal _ (Set.mem_Ioi.mp hx).le]
    have hA : HasDerivAt (fun x : ℝ => -(T.killing : ℝ) - T.drift * x) (-T.drift) v₀ := by
      have h1 : HasDerivAt (fun _ : ℝ => -(T.killing : ℝ)) (0 : ℝ) v₀ :=
        hasDerivAt_const v₀ _
      have h2 : HasDerivAt (fun x : ℝ => T.drift * x) T.drift v₀ := by
        simpa using (hasDerivAt_id v₀).const_mul T.drift
      simpa only [Pi.sub_def, zero_sub] using h1.sub h2
    have hB : HasDerivAt (fun x : ℝ => (T.gaussianVariance : ℝ) * x ^ 2 / 2)
        ((T.gaussianVariance : ℝ) * v₀) v₀ := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v₀) v₀ := by
        simpa using hasDerivAt_pow 2 v₀
      have h3 := (h1.const_mul (T.gaussianVariance : ℝ)).div_const (2 : ℝ)
      convert h3 using 1 <;> first | rfl | ring
    have htot := (hA.add hB).add hIntDeriv
    exact htot.congr_of_eventuallyEq hpsi
  · intro v₀ hv₀
    have hIntCont : ContinuousAt (fun v => ∫ z : ℝ≥0,
        (-(z : ℝ) * Real.exp (-v * (z : ℝ)) + (if z < 1 then (z : ℝ) else 0))
        ∂ T.jumps) v₀ := by
      apply tendsto_integral_filter_of_dominated_convergence
        (bound := fun (z : ℝ≥0) => max (3 * v₀ / 2) (1 / (Real.exp 1 * (v₀ / 2)))
          * min (1 : ℝ) ((z : ℝ) ^ 2))
      · exact Eventually.of_forall (fun v => (derivIntegrand_measurable v).aestronglyMeasurable)
      · exact hbound v₀ hv₀
      · exact hbound_int v₀ hv₀
      · exact Eventually.of_forall (fun z => (derivIntegrand_continuous z).continuousAt)
    have hmain : ContinuousAt (fun v : ℝ => -T.drift + (T.gaussianVariance : ℝ) * v
        + ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps) v₀ := by
      apply ContinuousAt.add
      · apply ContinuousAt.add
        · exact continuousAt_const
        · exact continuousAt_const.mul continuousAt_id
      · exact hIntCont
    exact hmain.continuousWithinAt
