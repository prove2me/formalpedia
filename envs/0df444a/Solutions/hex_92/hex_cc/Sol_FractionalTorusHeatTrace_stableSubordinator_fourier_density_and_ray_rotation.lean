-- Prove2me | solution 1 for FractionalTorusHeatTrace.stableSubordinator_fourier_density_and_ray_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T10:53:08.041524+00:00
-- url     : https://prove2.me/submissions/a1e61517-00b5-4519-a1f2-d35d45b420f8

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Lift a real `HasDerivAt` through `Complex.ofReal : ℝ → ℂ`. -/
private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf).congr_deriv (by simp)

/-- Real-valued MVT constancy on `[a, b]` lifted to `ℂ`. -/
private lemma complex_eq_of_continuousOn_Icc_hasDerivAt_zero
    {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  have hre : (f b).re = (f a).re := by
    have hcont_re : ContinuousOn (fun x => (f x).re) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn hcont
    have hderiv_re : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).re) 0 x := by
      intro x hx
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx)).congr_deriv (by simp)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).re)
      (fun _ => (0 : ℝ)) hab hcont_re hderiv_re
    have h0 : ((f b).re - (f a).re) / (b - a) = 0 := hslope.symm
    have hsub : (f b).re - (f a).re = 0 := (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  have him : (f b).im = (f a).im := by
    have hcont_im : ContinuousOn (fun x => (f x).im) (Set.Icc a b) :=
      Complex.continuous_im.comp_continuousOn hcont
    have hderiv_im : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).im) 0 x := by
      intro x hx
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx)).congr_deriv (by simp)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).im)
      (fun _ => (0 : ℝ)) hab hcont_im hderiv_im
    have h0 : ((f b).im - (f a).im) / (b - a) = 0 := hslope.symm
    have hsub : (f b).im - (f a).im = 0 := (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  exact Complex.ext hre him

/-- Universal stretched-exponential integrability: for `q > -1`, `σ > 0`, `c > 0`,
`r ↦ r^q * exp (-c * r^σ)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_rpow_mul_exp_neg_rpow
    (q σ c : ℝ) (hq : -1 < q) (hσ : 0 < σ) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r ^ σ)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ q * Real.exp (-c * r ^ σ)) volume :=
    ((measurable_id.pow_const q).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const σ)))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r ^ σ)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun r : ℝ => r ^ q) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hq)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le q) (Real.exp_pos _).le)]
    have hexp : Real.exp (-c * r ^ σ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hr0.le σ])
    nlinarith [Real.rpow_nonneg hr0.le q]
  have hint_Ioi : IntegrableOn (fun r : ℝ => r ^ q * Real.exp (-c * r ^ σ)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((q + 2) / σ)
    have hNσ : q + 2 ≤ (N : ℝ) * σ := (div_le_iff₀ hσ).mp hN
    have hdom : IntegrableOn (fun r : ℝ => ((N.factorial : ℝ) / c ^ N) * r ^ (-2 : ℝ))
        (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr1 : 1 ≤ r := le_of_lt hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le q) (Real.exp_pos _).le)]
    set x : ℝ := c * r ^ σ
    have hx0 : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hr0 σ)
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    have hxN : x ^ N = c ^ N * r ^ ((N : ℝ) * σ) := by
      dsimp [x]
      rw [mul_pow, ← Real.rpow_natCast (r ^ σ) N, ← Real.rpow_mul hr0.le, mul_comm σ (N : ℝ)]
    have hneg_eq : Real.exp (-c * r ^ σ) = Real.exp (-x) := by dsimp [x]; congr 1; ring
    rw [hneg_eq]
    calc
      r ^ q * Real.exp (-x)
          ≤ r ^ q * ((N.factorial : ℝ) / x ^ N) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hr0.le q)
      _ = ((N.factorial : ℝ) / c ^ N) * (r ^ q / r ^ ((N : ℝ) * σ)) := by
            rw [hxN]; ring
      _ = ((N.factorial : ℝ) / c ^ N) * r ^ (q - (N : ℝ) * σ) := by
            rw [← Real.rpow_sub hr0]
      _ ≤ ((N.factorial : ℝ) / c ^ N) * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (by positivity)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

/-- `r * exp (-c * r^σ) → 0` as `r → +∞` for `σ, c > 0`. -/
private lemma tendsto_mul_exp_neg_rpow_atTop (σ c : ℝ) (hσ : 0 < σ) (hc : 0 < c) :
    Tendsto (fun r : ℝ => r * Real.exp (-c * r ^ σ)) atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / σ)
  have hNσ : 2 ≤ (N : ℝ) * σ := (div_le_iff₀ hσ).mp hN
  have hupper : Tendsto (fun r : ℝ => ((N.factorial : ℝ) / c ^ N) * r⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((N.factorial : ℝ) / c ^ N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    set x : ℝ := c * r ^ σ
    have hx0 : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hr0 σ)
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    have hxN : x ^ N = c ^ N * r ^ ((N : ℝ) * σ) := by
      dsimp [x]
      rw [mul_pow, ← Real.rpow_natCast (r ^ σ) N, ← Real.rpow_mul hr0.le, mul_comm σ (N : ℝ)]
    have hneg_eq : Real.exp (-c * r ^ σ) = Real.exp (-x) := by dsimp [x]; congr 1; ring
    rw [hneg_eq]
    calc
      r * Real.exp (-x)
          ≤ r * ((N.factorial : ℝ) / x ^ N) := mul_le_mul_of_nonneg_left hexp_le hr0.le
      _ = ((N.factorial : ℝ) / c ^ N) * (r ^ (1 : ℝ) / r ^ ((N : ℝ) * σ)) := by
            rw [hxN, Real.rpow_one]; ring
      _ = ((N.factorial : ℝ) / c ^ N) * r ^ (1 - (N : ℝ) * σ) := by
            rw [← Real.rpow_sub hr0]
      _ ≤ ((N.factorial : ℝ) / c ^ N) * r ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) (by positivity)
      _ = ((N.factorial : ℝ) / c ^ N) * r⁻¹ := by rw [Real.rpow_neg_one]

/-- 1D Gaussian Fourier transform via ODE (zero `cpow` dependence):
for `a > 0` and `t : ℝ`,
`∫ η : ℝ, exp (-a η^2 - I η t) = √(π / a) * exp (-t^2 / (4 a))`. -/
private lemma integral_cexp_neg_mul_sq_sub_I_mul (a t : ℝ) (ha : 0 < a) :
    ∫ η : ℝ, Complex.exp (-((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (t : ℂ)) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-(t ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  have hint_abs_sq : Integrable (fun η : ℝ => |η| * Real.exp (-a * η ^ 2)) volume := by
    have hbase : Integrable (fun η : ℝ => Real.exp (-(a / 2) * η ^ 2)) volume :=
      integrable_exp_neg_mul_sq (half_pos ha)
    refine (hbase.const_mul (1 / Real.sqrt (a / 2))).mono'
      ((continuous_abs.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
      (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg η) (Real.exp_pos _).le)]
    have hsq : Real.sqrt (a / 2) * |η| ≤ Real.exp ((a / 2) * η ^ 2) := by
      have h1 := Real.add_one_le_exp ((a / 2) * η ^ 2)
      have hnonneg : 0 ≤ (Real.sqrt (a / 2) * |η| - 1) ^ 2 := sq_nonneg _
      have hsq2 : (Real.sqrt (a / 2) * |η|) ^ 2 = (a / 2) * η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (half_pos ha).le, sq_abs]
      nlinarith
    have hmul : |η| * Real.exp (-a * η ^ 2) ≤ (1 / Real.sqrt (a / 2)) * Real.exp (-(a / 2) * η ^ 2) := by
      have hrt : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (half_pos ha)
      have hle : |η| ≤ (1 / Real.sqrt (a / 2)) * Real.exp ((a / 2) * η ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hrt, mul_comm]; exact hsq
      have h2 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-a * η ^ 2)).le
      have hexp : Real.exp ((a / 2) * η ^ 2) * Real.exp (-a * η ^ 2) = Real.exp (-(a / 2) * η ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        |η| * Real.exp (-a * η ^ 2)
            ≤ (1 / Real.sqrt (a / 2)) * Real.exp ((a / 2) * η ^ 2) * Real.exp (-a * η ^ 2) := h2
        _ = (1 / Real.sqrt (a / 2)) * (Real.exp ((a / 2) * η ^ 2) * Real.exp (-a * η ^ 2)) := by ring
        _ = (1 / Real.sqrt (a / 2)) * Real.exp (-(a / 2) * η ^ 2) := by rw [hexp]
    exact hmul
  let H : ℝ → ℂ := fun s =>
    ∫ η : ℝ, Complex.exp (-((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (s : ℂ))
  have hnorm_E : ∀ (s η : ℝ),
      ‖Complex.exp (-((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (s : ℂ))‖ =
        Real.exp (-a * η ^ 2) := by
    intro s η
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.sub_re, Complex.mul_re, pow_two]
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (-(s / (2 * a) : ℂ) * H s) s := by
    intro s
    let F : ℝ → ℝ → ℂ := fun r η =>
      Complex.exp (-((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (r : ℂ))
    let F' : ℝ → ℝ → ℂ := fun r η => (-Complex.I * (η : ℂ)) * F r η
    have hdiff_F : ∀ (η r : ℝ), HasDerivAt (fun x : ℝ => F x η) (F' r η) r := by
      intro η r
      have harg : HasDerivAt (fun x : ℝ => -((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (x : ℂ))
          (-Complex.I * (η : ℂ)) r := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) r :=
          hasDerivAt_ofReal_comp (hasDerivAt_id r)
        have h2 : HasDerivAt (fun x : ℝ => Complex.I * (η : ℂ) * (x : ℂ)) (Complex.I * (η : ℂ)) r := by
          simpa using h1.const_mul (Complex.I * (η : ℂ))
        exact ((hasDerivAt_const r (-((a : ℂ) * (η : ℂ) ^ 2))).sub h2).congr_deriv (by ring)
      have hexp := (Complex.hasDerivAt_exp _).scomp r harg
      exact hexp.congr_deriv (by simp [F, F', smul_eq_mul])
    have hF_cont : ∀ r : ℝ, Continuous (F r) := fun r => by fun_prop
    have hF_int : ∀ r : ℝ, Integrable (F r) volume := by
      intro r
      refine (integrable_exp_neg_mul_sq ha).mono' (hF_cont r).aestronglyMeasurable
        (ae_of_all _ fun η => by rw [hnorm_E])
    have hF'_meas : AEStronglyMeasurable (F' s) volume :=
      ((by fun_prop : Continuous (F' s))).aestronglyMeasurable
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := F) (F' := F') (bound := fun η : ℝ => |η| * Real.exp (-a * η ^ 2))
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun r => (hF_int r).aestronglyMeasurable)
      (hF_int s) hF'_meas
      (ae_of_all _ fun η r _ => by
        dsimp [F']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_E])
      hint_abs_sq
      (ae_of_all _ fun η r _ => hdiff_F η r)
    -- Integration by parts on `ℝ`: `∫ (-2a η - I s) * F s η dη = 0`
    let G' : ℝ → ℂ := fun η => (-2 * (a : ℂ) * (η : ℂ) - Complex.I * (s : ℂ)) * F s η
    have hG_deriv : ∀ η : ℝ, HasDerivAt (fun x : ℝ => F s x) (G' η) η := by
      intro η
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) η :=
        hasDerivAt_ofReal_comp (hasDerivAt_id η)
      have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (η : ℂ)) η := by
        exact (h1.pow 2).congr_deriv (by simp)
      have harg : HasDerivAt (fun x : ℝ => -((a : ℂ) * (x : ℂ) ^ 2) - Complex.I * (x : ℂ) * (s : ℂ))
          (-2 * (a : ℂ) * (η : ℂ) - Complex.I * (s : ℂ)) η := by
        have ha_sq := (hsq.const_mul (a : ℂ)).neg
        have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (s : ℂ)) (Complex.I * (s : ℂ)) η := by
          have := (h1.const_mul Complex.I).mul_const (s : ℂ)
          simpa using this
        exact (ha_sq.sub hlin).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_exp _).scomp η harg).congr_deriv (by simp [F, G', smul_eq_mul])
    have hG'_cont : Continuous G' := by fun_prop
    have hG'_int : Integrable G' volume := by
      have h1 : Integrable (fun η : ℝ => (2 * a) * (|η| * Real.exp (-a * η ^ 2)) +
          |s| * Real.exp (-a * η ^ 2)) volume :=
        (hint_abs_sq.const_mul (2 * a)).add ((integrable_exp_neg_mul_sq ha).const_mul |s|)
      refine h1.mono' hG'_cont.aestronglyMeasurable (ae_of_all _ fun η => ?_)
      dsimp [G']
      rw [norm_mul, hnorm_E]
      have htri : ‖-2 * (a : ℂ) * (η : ℂ) - Complex.I * (s : ℂ)‖ ≤ 2 * a * |η| + |s| := by
        calc
          ‖-2 * (a : ℂ) * (η : ℂ) - Complex.I * (s : ℂ)‖
              ≤ ‖-2 * (a : ℂ) * (η : ℂ)‖ + ‖Complex.I * (s : ℂ)‖ := norm_sub_le _ _
          _ = 2 * a * |η| + |s| := by
                rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                  Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
      have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (-a * η ^ 2)).le
      calc
        ‖-2 * (a : ℂ) * (η : ℂ) - Complex.I * (s : ℂ)‖ * Real.exp (-a * η ^ 2)
            ≤ (2 * a * |η| + |s|) * Real.exp (-a * η ^ 2) := hmul
        _ = 2 * a * (|η| * Real.exp (-a * η ^ 2)) + |s| * Real.exp (-a * η ^ 2) := by ring
    have hG'_zero : ∫ η : ℝ, G' η = 0 := by
      have htend_lhs : Tendsto (fun n : ℕ => ∫ η in (-((n : ℝ) + 1))..((n : ℝ) + 1), G' η)
          atTop (nhds (∫ η : ℝ, G' η)) := by
        have hrew : ∀ n : ℕ, ∫ η in (-((n : ℝ) + 1))..((n : ℝ) + 1), G' η =
            ∫ η : ℝ, (Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator G' η := by
          intro n
          rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
            integral_indicator measurableSet_Ioc]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun η => ‖G' η‖)
          (fun n => hG'_int.aestronglyMeasurable.indicator measurableSet_Ioc)
          hG'_int.norm
          (fun n => ae_of_all _ fun η => by
            by_cases h : η ∈ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
          (ae_of_all _ fun η => ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt |η|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hle : |η| < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hmem : η ∈ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
          rw [abs_lt] at hle; exact ⟨hle.1, hle.2.le⟩
        exact Set.indicator_of_mem hmem G'
      have htend_rhs : Tendsto (fun n : ℕ => ∫ η in (-((n : ℝ) + 1))..((n : ℝ) + 1), G' η)
          atTop (nhds 0) := by
        have hftc : ∀ n : ℕ, ∫ η in (-((n : ℝ) + 1))..((n : ℝ) + 1), G' η =
            F s ((n : ℝ) + 1) - F s (-((n : ℝ) + 1)) := by
          intro n
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun η _ => hG_deriv η) (hG'_int.intervalIntegrable)
        simp_rw [hftc]
        have hzero_side : ∀ c : ℝ, c ≠ 0 → Tendsto (fun n : ℕ => F s (c * ((n : ℝ) + 1))) atTop (nhds 0) := by
          intro c hc
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm' : ∀ n : ℕ, ‖F s (c * ((n : ℝ) + 1))‖ = Real.exp (-a * (c * ((n : ℝ) + 1)) ^ 2) :=
            fun n => hnorm_E s (c * ((n : ℝ) + 1))
          simp_rw [hnorm']
          have hpow : Tendsto (fun n : ℕ => -a * (c * ((n : ℝ) + 1)) ^ 2) atTop atBot := by
            have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
            have h3 : Tendsto (fun n : ℕ => (a * c ^ 2) * ((n : ℝ) + 1) ^ 2) atTop atTop :=
              h2.const_mul_atTop (mul_pos ha (sq_pos_of_ne_zero hc))
            have h4 := Filter.tendsto_neg_atTop_atBot.comp h3
            exact h4.congr fun n => by dsimp only [Function.comp_def]; ring
          exact Real.tendsto_exp_atBot.comp hpow
        have h1 : Tendsto (fun n : ℕ => F s ((n : ℝ) + 1)) atTop (nhds 0) := by
          simpa using hzero_side 1 one_ne_zero
        have h2 : Tendsto (fun n : ℕ => F s (-((n : ℝ) + 1))) atTop (nhds 0) := by
          simpa using hzero_side (-1) (by norm_num)
        simpa using h1.sub h2
      exact tendsto_nhds_unique htend_lhs htend_rhs
    -- Deduce `∫ F' s η dη = -(s / (2 a)) * H s`
    have hrel : ∫ η : ℝ, F' s η = -(s / (2 * a) : ℂ) * H s := by
      have hcomb : ∀ η : ℝ, F' s η = (Complex.I / (2 * (a : ℂ))) * G' η -
          ((s : ℂ) / (2 * (a : ℂ))) * F s η := by
        intro η
        dsimp [F', G']
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        field_simp [haC]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (F s η * (s : ℂ)) * hI2
      have hInt_F' : ∫ η : ℝ, F' s η =
          (Complex.I / (2 * (a : ℂ))) * (∫ η : ℝ, G' η) -
          ((s : ℂ) / (2 * (a : ℂ))) * (∫ η : ℝ, F s η) := by
        simp_rw [hcomb]
        rw [integral_sub (hG'_int.const_mul _) ((hF_int s).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hInt_F', hG'_zero, mul_zero, zero_sub]
      dsimp [H, F]
      push_cast
      ring
    rw [← hrel]
    exact hparam.2
  -- Solve `H'(s) = -(s / (2a)) H(s)` via `K(s) = exp(s^2 / (4a)) * H(s)`
  let K : ℝ → ℂ := fun s => Complex.exp (((s ^ 2 / (4 * a) : ℝ) : ℂ)) * H s
  have hK_deriv : ∀ s : ℝ, HasDerivAt K 0 s := by
    intro s
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * a)) (s / (2 * a)) s :=
      ((hasDerivAt_pow 2 s).div_const (4 * a)).congr_deriv (by
        simp only [Nat.cast_ofNat]
        field_simp [ha.ne']
        ring)
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((x ^ 2 / (4 * a) : ℝ) : ℂ)))
        (((s / (2 * a) : ℝ) : ℂ) * Complex.exp (((s ^ 2 / (4 * a) : ℝ) : ℂ))) s :=
      ((Complex.hasDerivAt_exp _).scomp s (hasDerivAt_ofReal_comp hpoly)).congr_deriv
        (by simp [smul_eq_mul])
    exact (hexp.mul (hH_deriv s)).congr_deriv (by push_cast; ring)
  have hKt : K t = K 0 :=
    is_const_of_deriv_eq_zero
      (fun s => (hK_deriv s).differentiableAt)
      (fun s => (hK_deriv s).deriv) t 0
  have hH0 : H 0 = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    dsimp [H]
    have hrew : (fun η : ℝ => Complex.exp (-((a : ℂ) * (η : ℂ) ^ 2) - Complex.I * (η : ℂ) * (0 : ℂ))) =
        fun η : ℝ => ((Real.exp (-a * η ^ 2) : ℝ) : ℂ) := by
      funext η
      simp only [mul_zero, sub_zero, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hrew, integral_complex_ofReal, integral_gaussian a]
  dsimp [K] at hKt
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_div, Complex.ofReal_zero, Complex.exp_zero,
    one_mul, hH0] at hKt
  have hmul := congrArg (fun z : ℂ => Complex.exp (-((t ^ 2 / (4 * a) : ℝ) : ℂ)) * z) hKt
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
  change H t = _
  rw [hmul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm]

/-- Characteristic function of the `(α/2)`-stable subordinator measure for `η > 0`:
`∫ u, exp (I * η * u) dμ(u) = exp (-η^(α/2) * exp (-I * (π * α / 4)))`. -/
private lemma stableSubordinator_charFun_pos
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (η : ℝ) (hη : 0 < η) :
    ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ =
      Complex.exp (-((η ^ (α / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ))) := by
  haveI : IsProbabilityMeasure μ := hμ.isProb
  have hae_pos : ∀ᵐ u ∂μ, 0 < u := by
    rw [ae_iff]; simpa [Set.Iic, not_lt] using hμ.supported_pos
  let U : Set ℂ := { z : ℂ | 0 < z.re }
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro z hz w hw a b ha hb hab
    change 0 < z.re at hz
    change 0 < w.re at hw
    change 0 < (a • z + b • w).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; nlinarith
    · nlinarith
  let F : ℂ → ℂ := fun z => ∫ u : ℝ, Complex.exp (-z * (u : ℂ)) ∂μ
  let G : ℂ → ℂ := fun z => Complex.exp (-Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.log z))
  -- 1. `F` is holomorphic on `U`
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    let δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀_re
    let S : Set ℂ := Metric.ball z₀ δ
    have hS_nhds : S ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
    have hS_re : ∀ z ∈ S, δ ≤ z.re := by
      intro z hz
      have hdist : ‖z - z₀‖ < δ := by
        simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have := (abs_lt.mp (lt_of_le_of_lt hre_le hdist)).1
      dsimp [δ] at this ⊢
      linarith
    have hF_int : ∀ z ∈ S, Integrable (fun u : ℝ => Complex.exp (-z * (u : ℂ))) μ := by
      intro z hz
      refine Integrable.of_bound
        ((by fun_prop : Continuous (fun u : ℝ => Complex.exp (-z * (u : ℂ))))).aestronglyMeasurable
        1 ?_
      filter_upwards [hae_pos] with u hu
      rw [Complex.norm_exp]
      have hre : (-z * (u : ℂ)).re = -z.re * u := by simp [Complex.mul_re]
      rw [hre]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hS_re z hz])
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ)
      (F := fun (z : ℂ) (u : ℝ) => Complex.exp (-z * (u : ℂ)))
      (F' := fun (z : ℂ) (u : ℝ) => -(u : ℂ) * Complex.exp (-z * (u : ℂ)))
      (bound := fun (_ : ℝ) => δ⁻¹)
      (s := S) hS_nhds
      (Filter.eventually_of_mem hS_nhds fun z hz => (hF_int z hz).aestronglyMeasurable)
      (hF_int z₀ (Metric.mem_ball_self hδ))
      ((by fun_prop : Continuous (fun u : ℝ => -(u : ℂ) * Complex.exp (-z₀ * (u : ℂ))))).aestronglyMeasurable
      (by
        filter_upwards [hae_pos] with u hu z hz
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_exp]
        have hre : (-z * (u : ℂ)).re = -z.re * u := by simp [Complex.mul_re]
        rw [hre]
        have hexp_ge : δ * u ≤ Real.exp (z.re * u) := by
          have h1 := Real.add_one_le_exp (z.re * u)
          nlinarith [hS_re z hz]
        have hmul : u * Real.exp (-z.re * u) ≤ δ⁻¹ := by
          rw [show -z.re * u = -(z.re * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_iff₀ (Real.exp_pos _), le_inv_mul_iff₀ hδ]
          exact hexp_ge
        exact hmul)
      (integrable_const δ⁻¹)
      (ae_of_all _ fun u z _ => by
        have h1 : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
          simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ)
        exact ((Complex.hasDerivAt_exp _).comp z h1).congr_deriv (by ring))
    exact hparam.2.differentiableAt.differentiableWithinAt
  -- 2. `G` is holomorphic on `U`
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    have hlog : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hslit
    have h1 := (Complex.hasDerivAt_exp _).comp z (hlog.const_mul ((α / 2 : ℝ) : ℂ))
    have h2 := (Complex.hasDerivAt_exp _).comp z h1.neg
    exact h2.differentiableAt.differentiableWithinAt
  -- 3. `F = G` on `(0, ∞)`
  have hFG_real : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := by
    intro x hx
    have hF_x : F (x : ℂ) = ((Real.exp (-x ^ (α / 2)) : ℝ) : ℂ) := by
      dsimp [F]
      have hrew : (fun u : ℝ => Complex.exp (-(x : ℂ) * (u : ℂ))) =
          fun u : ℝ => ((Real.exp (-x * u) : ℝ) : ℂ) := by
        funext u; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hrew, integral_complex_ofReal, hμ.laplace x hx.le]
    have hG_x : G (x : ℂ) = ((Real.exp (-x ^ (α / 2)) : ℝ) : ℂ) := by
      dsimp [G]
      rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 2
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [hF_x, hG_x]
  -- 4. Identity theorem on `U`
  have hFG_U : Set.EqOn F G U := by
    refine (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hG_diff.analyticOnNhd hU_open) hU_conv.isPreconnected (z₀ := (1 : ℂ)) (by simp [U]) ?_
    have htend : Tendsto (fun n : ℕ => ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds 1) := by
          have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hadd)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
      · change ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ (1 : ℂ)
        intro heq
        have hreal := Complex.ofReal_injective heq
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    exact htend.frequently (Eventually.of_forall fun (n : ℕ) =>
      hFG_real (1 + ((n : ℝ) + 1)⁻¹) (by positivity)).frequently
  -- 5. Boundary limit `z_n = (n+1)⁻¹ - I * η → -I * η` as `n → ∞`
  let zn : ℕ → ℂ := fun n => Complex.ofReal (((n : ℝ) + 1)⁻¹) - Complex.I * (η : ℂ)
  have hzn_U : ∀ n, zn n ∈ U := by
    intro n
    change 0 < (zn n).re
    have hzn_re : (zn n).re = ((n : ℝ) + 1)⁻¹ := by
      simp only [zn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im]; ring
    rw [hzn_re]
    positivity
  have hzn_tend : Tendsto zn atTop (nhds (-Complex.I * (η : ℂ))) := by
    have hre : Tendsto (fun n : ℕ => Complex.ofReal (((n : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
    simpa [zn, neg_mul] using hre.sub tendsto_const_nhds
  have hF_lim : Tendsto (fun n => F (zn n)) atTop
      (nhds (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((by fun_prop : Continuous (fun u : ℝ => Complex.exp (-zn n * (u : ℂ))))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => by
        filter_upwards [hae_pos] with u hu
        rw [Complex.norm_exp]
        have hre : (-zn n * (u : ℂ)).re = -((n : ℝ) + 1)⁻¹ * u := by
          have hzn_re : (zn n).re = ((n : ℝ) + 1)⁻¹ := by
            simp only [zn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              zero_mul, Complex.ofReal_im]; ring
          simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, hzn_re]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]))
      (ae_of_all _ fun u => by
        have h1 : Tendsto (fun n => -zn n * (u : ℂ)) atTop (nhds (Complex.I * (η : ℂ) * (u : ℂ))) := by
          have := (hzn_tend.neg).mul_const (u : ℂ)
          simpa [neg_mul] using this
        exact (Complex.continuous_exp.continuousAt.tendsto).comp h1)
  have hG_lim : Tendsto (fun n => G (zn n)) atTop (nhds (G (-Complex.I * (η : ℂ)))) := by
    have hslit : -Complex.I * (η : ℂ) ∈ Complex.slitPlane := by
      right; simp [hη.ne']
    have hcont : ContinuousAt G (-Complex.I * (η : ℂ)) := by
      have hlog : ContinuousAt Complex.log (-Complex.I * (η : ℂ)) :=
        (Complex.hasDerivAt_log hslit).continuousAt
      exact (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)).neg))
    exact hcont.tendsto.comp hzn_tend
  have heq_G : ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ =
      G (-Complex.I * (η : ℂ)) := by
    have hseq : (fun n => F (zn n)) = fun n => G (zn n) := funext fun n => hFG_U (hzn_U n)
    rw [hseq] at hF_lim
    exact tendsto_nhds_unique hF_lim hG_lim
  rw [heq_G]
  -- Evaluate `G (-I * η)` explicitly
  dsimp [G]
  congr 1
  have hlog_val : Complex.log (-Complex.I * (η : ℂ)) =
      (Real.log η : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    have hnorm : ‖-Complex.I * (η : ℂ)‖ = η := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hη]
    have harg : Complex.arg (-Complex.I * (η : ℂ)) = -(Real.pi / 2) := by
      rw [neg_mul]
      exact Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simp [hη]⟩
    apply Complex.ext
    · simp [Complex.log_re, hnorm]
    · rw [Complex.log_im, harg]
      simp
  rw [hlog_val, mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    show (α / 2) * Real.log η = Real.log η * (α / 2) by ring, ← Real.rpow_def_of_pos hη]
  rw [neg_mul]
  congr 2
  push_cast
  ring

/-- Characteristic function for negative frequencies via complex conjugation. -/
private lemma stableSubordinator_charFun_neg
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (η : ℝ) (hη : 0 < η) :
    ∫ u : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ)) ∂μ =
      starRingEnd ℂ (Complex.exp (-((η ^ (α / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) := by
  haveI : IsProbabilityMeasure μ := hμ.isProb
  have hint : Integrable (fun u : ℝ => Complex.exp (Complex.I * (η : ℂ) * (u : ℂ))) μ := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous (fun u : ℝ => Complex.exp (Complex.I * (η : ℂ) * (u : ℂ))))).aestronglyMeasurable
      1 (ae_of_all _ fun u => ?_)
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hconj : Complex.conjCLE (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ) =
      ∫ u : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * (η : ℂ) * (u : ℂ))) ∂μ :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  rw [← stableSubordinator_charFun_pos α hα0 hα2 μ hμ η hη,
    show (starRingEnd ℂ) (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ) =
      Complex.conjCLE (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) ∂μ) from rfl,
    hconj]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ)) =
    starRingEnd ℂ (Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)))
  rw [← Complex.exp_conj]
  simp [neg_mul]

/-- Ray-rotation identity (Conjunct 4) via 1D differentiation under the integral sign. -/
private lemma ray_rotation_integral_eq
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (u θ : ℝ) (hu : 0 < u) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hangle : (θ + Real.pi / 2) * (α / 2) < Real.pi / 2) :
    (∫ η in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
        ((η ^ (α / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
    ∫ r in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
        ((r ^ (α / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((θ + Real.pi / 2) * (α / 2) : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * (θ : ℂ)) := by
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := half_pos hα0
  let H : ℝ → ℝ → ℂ := fun φ r =>
    Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
      ((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * (φ : ℂ))
  let I : ℝ → ℂ := fun φ => ∫ r in Set.Ioi (0 : ℝ), H φ r
  have hI0 : I 0 = ∫ η in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
        ((η ^ (α / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ))) := by
    dsimp [I, H, σ]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_add]
    congr 2
    · ring
    · congr 3; ring
  rw [← hI0]
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · rfl
  -- Uniform cosine lower bound on `[0, θ]`
  let cθ : ℝ := Real.cos ((θ + Real.pi / 2) * σ)
  have hcθ_pos : 0 < cθ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hangle⟩
  have hnorm_H : ∀ φ ∈ Set.Icc (0 : ℝ) θ, ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖H φ r‖ ≤ Real.exp (-cθ * r ^ σ) := by
    intro φ hφ r hr
    dsimp [H]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-Complex.I * (φ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre1, Real.exp_zero, mul_one]
    have hre_exp : (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
        ((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ))).re =
        -(u * r * Real.sin φ) - r ^ σ * Real.cos ((φ + Real.pi / 2) * σ) := by
      have he1 : Complex.exp (-Complex.I * (φ : ℂ)) =
          (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
        rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      have he2 : Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ)) =
          (Real.cos ((φ + Real.pi / 2) * σ) : ℂ) -
            (Real.sin ((φ + Real.pi / 2) * σ) : ℂ) * Complex.I := by
        rw [show -Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ) =
              ((-((φ + Real.pi / 2) * σ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      rw [he1, he2]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        mul_zero, sub_zero, zero_mul, mul_one, one_mul, neg_zero, add_zero]
      ring
    rw [hre_exp]
    refine Real.exp_le_exp.mpr ?_
    have hφ_le_pi : φ ≤ Real.pi := by linarith [hφ.2, hθpi, Real.pi_pos]
    have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ_le_pi
    have hσ_pos : 0 < α / 2 := half_pos hα0
    have hφσ_lt : (φ + Real.pi / 2) * σ ≤ Real.pi := by
      have h1 : (φ + Real.pi / 2) * σ ≤ (θ + Real.pi / 2) * σ :=
        mul_le_mul_of_nonneg_right (by linarith [hφ.2]) hσ0.le
      have h2 : (θ + Real.pi / 2) * σ < Real.pi / 2 := hangle
      linarith [Real.pi_pos]
    have hθσ_lt : (θ + Real.pi / 2) * σ ≤ Real.pi := by
      have h2 : (θ + Real.pi / 2) * σ < Real.pi / 2 := hangle
      linarith [Real.pi_pos]
    have hcos_ge : cθ ≤ Real.cos ((φ + Real.pi / 2) * σ) := by
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_
        (mul_le_mul_of_nonneg_right (by linarith [hφ.2]) hσ0.le)
      · exact ⟨by nlinarith [hφ.1, Real.pi_pos, hσ0], hφσ_lt⟩
      · exact ⟨by nlinarith [Real.pi_pos, hσ0], hθσ_lt⟩
    have hrσ : 0 ≤ r ^ σ := Real.rpow_nonneg hr.le σ
    have h1 : 0 ≤ u * r * Real.sin φ := mul_nonneg (mul_nonneg hu.le hr.le) hsin
    have h2 : cθ * r ^ σ ≤ r ^ σ * Real.cos ((φ + Real.pi / 2) * σ) := by nlinarith
    linarith
  have hH_meas : ∀ φ : ℝ, AEStronglyMeasurable (H φ) (volume.restrict (Set.Ioi 0)) := by
    intro φ
    refine ((Complex.continuous_exp.measurable.comp ?_).mul measurable_const).aestronglyMeasurable
    exact (((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const σ)).mul measurable_const))
  have hdom0 : IntegrableOn (fun r : ℝ => Real.exp (-cθ * r ^ σ)) (Set.Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow 0 σ cθ (by norm_num) hσ0 hcθ_pos
  -- 1. Continuity of `I` on `[0, θ]`
  have hI_cont : ContinuousOn I (Set.Icc 0 θ) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_of_dominated
      (F := fun φ : Set.Icc (0 : ℝ) θ => H φ.1)
      (bound := fun r => Real.exp (-cθ * r ^ σ))
      (fun φ => hH_meas φ.1)
      (fun φ => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hnorm_H φ.1 φ.2 r hr)
      hdom0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    have hcont_φ : Continuous (fun φ : ℝ => H φ r) := by fun_prop
    exact hcont_φ.comp continuous_subtype_val
  -- 2. `HasDerivAt I 0 φ` for all `φ ∈ (0, θ)`
  have hI_deriv : ∀ φ ∈ Set.Ioo (0 : ℝ) θ, HasDerivAt I 0 φ := by
    intro φ hφ
    let H' : ℝ → ℝ → ℂ := fun ψ r =>
      (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
        Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ)) -
        Complex.I) * H ψ r
    have hdiff_H : ∀ (r ψ : ℝ), HasDerivAt (fun x : ℝ => H x r) (H' ψ r) ψ := by
      intro r ψ
      have hψ : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) ψ :=
        hasDerivAt_ofReal_comp (hasDerivAt_id ψ)
      have he1 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)))
          (-Complex.I * Complex.exp (-Complex.I * (ψ : ℂ))) ψ := by
        exact ((Complex.hasDerivAt_exp _).scomp ψ (hψ.const_mul (-Complex.I))).congr_deriv
          (by simp [smul_eq_mul])
      have hlin : HasDerivAt (fun x : ℝ => ((x + Real.pi / 2) * σ : ℝ)) σ ψ := by
        simpa using ((hasDerivAt_id ψ).add_const (Real.pi / 2)).mul_const σ
      have he2 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (((x + Real.pi / 2) * σ : ℝ) : ℂ)))
          (-Complex.I * (σ : ℂ) * Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ))) ψ := by
        exact ((Complex.hasDerivAt_exp _).scomp ψ ((hasDerivAt_ofReal_comp hlin).const_mul (-Complex.I))).congr_deriv
          (by simp [smul_eq_mul, mul_assoc])
      have harg : HasDerivAt (fun x : ℝ =>
          -Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) -
          ((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (((x + Real.pi / 2) * σ : ℝ) : ℂ)))
          (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
            Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ))) ψ := by
        have h1 := he1.const_mul (-Complex.I * (u : ℂ) * (r : ℂ))
        have h2 := he2.const_mul ((r ^ σ : ℝ) : ℂ)
        refine (h1.sub h2).congr_deriv ?_
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) * hI2
      have hE := (Complex.hasDerivAt_exp _).scomp ψ harg
      exact (hE.mul he1).congr_deriv (by
        dsimp [H', H]
        ring)
    let bound : ℝ → ℝ := fun r => (u * r + σ * r ^ σ + 1) * Real.exp (-cθ * r ^ σ)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := by
      have h1 := (integrableOn_rpow_mul_exp_neg_rpow 1 σ cθ (by norm_num) hσ0 hcθ_pos).const_mul u
      have h2 := (integrableOn_rpow_mul_exp_neg_rpow σ σ cθ (by linarith) hσ0 hcθ_pos).const_mul σ
      have h3 := hdom0
      refine ((h1.add h2).add h3).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      dsimp [bound]; rw [Real.rpow_one]; ring
    have hH'_meas : AEStronglyMeasurable (H' φ) (volume.restrict (Set.Ioi 0)) := by
      refine ((((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).add
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const σ))).mul
          measurable_const)).sub measurable_const).aestronglyMeasurable.mul (hH_meas φ)
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := H) (F' := H') (bound := bound)
      (s := Set.Ioo 0 θ) (isOpen_Ioo.mem_nhds hφ)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hφ) fun ψ _ => hH_meas ψ)
      (hdom0.mono' (hH_meas φ) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
        hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ r hr))
      hH'_meas
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ψ hψ => by
        dsimp [H', bound]
        rw [norm_mul]
        have htri : ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
            Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ)) -
            Complex.I‖ ≤ u * r + σ * r ^ σ + 1 := by
          have he1 : ‖Complex.exp (-Complex.I * (ψ : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          have he2 : ‖Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          calc
            ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
                Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ)) -
                Complex.I‖
                ≤ ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) +
                    Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
                      Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ))‖ +
                  ‖Complex.I‖ := norm_sub_le _ _
            _ ≤ ‖-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ))‖ +
                ‖Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ))‖ + 1 := by
                  rw [Complex.norm_I]; linarith [norm_add_le
                    (-(u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)))
                    (Complex.I * (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) *
                      Complex.exp (-Complex.I * (((ψ + Real.pi / 2) * σ : ℝ) : ℂ)))]
            _ = u * r + σ * r ^ σ + 1 := by
                  simp only [norm_mul, norm_neg, Complex.norm_I, he1, he2, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hr, abs_of_pos hσ0,
                    abs_of_nonneg (Real.rpow_nonneg hr.le σ)]
                  ring
        exact mul_le_mul htri (hnorm_H ψ ⟨hψ.1.le, hψ.2.le⟩ r hr)
          (norm_nonneg _) (by positivity))
      hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ψ _ => hdiff_H r ψ)
    -- Show `∫ r in (0, ∞), H' φ r = 0` via FTC on `r ↦ -I * r * H φ r`
    have hFTC_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt (fun x : ℝ => -Complex.I * (x : ℂ) * H φ x) (H' φ r) r := by
      intro r hr
      have hr1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) r :=
        hasDerivAt_ofReal_comp (hasDerivAt_id r)
      have hrσ : HasDerivAt (fun x : ℝ => ((x ^ σ : ℝ) : ℂ)) ((σ * r ^ (σ - 1) : ℝ) : ℂ) r :=
        hasDerivAt_ofReal_comp (Real.hasDerivAt_rpow_const (p := σ) (Or.inl hr.ne'))
      have harg : HasDerivAt (fun x : ℝ =>
          -Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
          ((x ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ)))
          (-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
            ((σ * r ^ (σ - 1) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ))) r := by
        have h1 : HasDerivAt (fun x : ℝ => -Complex.I * (u : ℂ) * (x : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
            (-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) r := by
          have := (hr1.const_mul (-Complex.I * (u : ℂ))).mul_const (Complex.exp (-Complex.I * (φ : ℂ)))
          simpa [mul_assoc] using this
        have h2 := hrσ.mul_const (Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ)))
        exact h1.sub h2
      have hH_r : HasDerivAt (fun x : ℝ => H φ x)
          ((-Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
            ((σ * r ^ (σ - 1) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ))) * H φ r) r := by
        have hE := (Complex.hasDerivAt_exp _).scomp r harg
        exact (hE.mul_const (Complex.exp (-Complex.I * (φ : ℂ)))).congr_deriv (by
          dsimp [H]; ring)
      have hprod := (hr1.const_mul (-Complex.I)).mul hH_r
      refine hprod.congr_deriv ?_
      dsimp [H']
      have hr_pow : (r : ℂ) * ((σ * r ^ (σ - 1) : ℝ) : ℂ) = (σ : ℂ) * ((r ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        have hreal : r * (σ * r ^ (σ - 1)) = σ * r ^ σ := by
          have h1 : r * r ^ (σ - 1) = r ^ σ := by
            nth_rw 1 [← Real.rpow_one r]
            rw [← Real.rpow_add hr, show (1 : ℝ) + (σ - 1) = σ by ring]
          calc
            r * (σ * r ^ (σ - 1)) = σ * (r * r ^ (σ - 1)) := by ring
            _ = σ * r ^ σ := by rw [h1]
        exact_mod_cast hreal
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        ((u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * H φ r) * hI2 +
        (Complex.I * Complex.exp (-Complex.I * (((φ + Real.pi / 2) * σ : ℝ) : ℂ)) * H φ r) * hr_pow
    have hzero_int : ∫ r in Set.Ioi (0 : ℝ), H' φ r = 0 := by
      have hInt_H' : IntegrableOn (H' φ) (Set.Ioi 0) volume := hparam.1
      have htend_lhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r)
          atTop (nhds (∫ r in Set.Ioi (0 : ℝ), H' φ r)) := by
        have hrew : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r =
            ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)).indicator (H' φ) r := by
          intro n
          have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have h2 : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
            linarith
          have hinter : Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ∩ Set.Ioi (0 : ℝ) =
              Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) :=
            Set.inter_eq_left.mpr fun r hr => lt_trans (by positivity) hr.1
          rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, hinter]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun r => ‖H' φ r‖)
          (fun n => hInt_H'.aestronglyMeasurable.indicator measurableSet_Ioc)
          hInt_H'.norm
          (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
            by_cases h : r ∈ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt (max r r⁻¹)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hr_lt : r < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < r := by
          rw [inv_lt_comm₀ (by positivity) hr]
          exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
        exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hinv_lt, hr_lt.le⟩) (H' φ)
      have htend_rhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r)
          atTop (nhds 0) := by
        have hftc : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), H' φ r =
            (-Complex.I * (((n : ℝ) + 2 : ℝ) : ℂ) * H φ ((n : ℝ) + 2)) -
            (-Complex.I * ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * H φ (((n : ℝ) + 2)⁻¹)) := by
          intro n
          have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [inv_le_one_of_one_le₀ h1]
          have hsub : Set.uIcc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ⊆ Set.Ioi 0 := by
            rw [Set.uIcc_of_le hle]
            intro r hr; exact lt_of_lt_of_le (by positivity) hr.1
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r hr => hFTC_deriv r (hsub hr))
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr
              (hInt_H'.mono_set fun r hr => lt_trans (by positivity) hr.1))
        simp_rw [hftc]
        have ht1 : Tendsto (fun n : ℕ =>
            -Complex.I * (((n : ℝ) + 2 : ℝ) : ℂ) * H φ ((n : ℝ) + 2)) atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            ((tendsto_mul_exp_neg_rpow_atTop σ cθ hσ0 hcθ_pos).comp htop)
            (fun _ => norm_nonneg _) (fun n => ?_)
          have hr0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left (hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ _ hr0) hr0.le
        have ht2 : Tendsto (fun n : ℕ =>
            -Complex.I * ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * H φ (((n : ℝ) + 2)⁻¹)) atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
            (fun _ => norm_nonneg _) (fun n => ?_)
          have hr0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          have hle1 : ‖H φ (((n : ℝ) + 2)⁻¹)‖ ≤ 1 :=
            (hnorm_H φ ⟨hφ.1.le, hφ.2.le⟩ _ hr0).trans
              (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hr0.le σ]))
          nlinarith
        simpa using ht1.sub ht2
      exact tendsto_nhds_unique htend_lhs htend_rhs
    rw [← hzero_int]
    exact hparam.2
  exact (complex_eq_of_continuousOn_Icc_hasDerivAt_zero hθ_pos hI_cont hI_deriv).symm

theorem stableSubordinator_fourier_density_and_ray_rotation_proof
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    Continuous p ∧
    (∀ u : ℝ, 0 ≤ p u) ∧
    μ = volume.withDensity (fun u => ENNReal.ofReal (p u)) ∧
    (∀ (u θ : ℝ), 0 < u → 0 ≤ θ → θ ≤ Real.pi / 2 →
      (θ + Real.pi / 2) * (α / 2) < Real.pi / 2 →
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
      ∫ r in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
          ((r ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((θ + Real.pi / 2) * (α / 2) : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (θ : ℂ))) := by
  dsimp only
  haveI : IsProbabilityMeasure μ := hμ.isProb
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := half_pos hα0
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  let c₀ : ℝ := Real.cos (Real.pi * α / 4)
  have hc₀_pos : 0 < c₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let K0 : ℝ → ℝ → ℂ := fun u η =>
    Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
      ((η ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))
  let p : ℝ → ℝ := fun u => (1 / Real.pi) * (∫ η in Set.Ioi (0 : ℝ), K0 u η).re
  have hnorm_K0 : ∀ (u η : ℝ), 0 < η → ‖K0 u η‖ = Real.exp (-c₀ * η ^ σ) := by
    intro u η _
    dsimp [K0, c₀]
    rw [Complex.norm_exp]
    congr 1
    have he : Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)) =
        (Real.cos (Real.pi * α / 4) : ℂ) - (Real.sin (Real.pi * α / 4) : ℂ) * Complex.I := by
      rw [show -Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ) =
            ((-(Real.pi * α / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [he]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one, Complex.neg_re,
      Complex.neg_im, neg_zero]
    ring
  have hdom0 : IntegrableOn (fun η : ℝ => Real.exp (-c₀ * η ^ σ)) (Set.Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow 0 σ c₀ (by norm_num) hσ0 hc₀_pos
  have hK0_meas : ∀ u : ℝ, AEStronglyMeasurable (K0 u) (volume.restrict (Set.Ioi 0)) := by
    intro u
    refine (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
    exact ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const σ)).mul measurable_const)
  -- 1. Continuity of `p`
  have hp_cont : Continuous p := by
    have hI_cont : Continuous (fun u : ℝ => ∫ η in Set.Ioi (0 : ℝ), K0 u η) :=
      continuous_of_dominated hK0_meas
        (fun u => ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => (hnorm_K0 u η hη).le)
        hdom0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun η _ =>
          Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const))
    exact continuous_const.mul (Complex.continuous_re.comp hI_cont)
  -- Gaussian-smoothed density `q ε x`
  let γ : ℝ → ℝ → ℝ := fun ε t =>
    (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(t ^ 2 / (2 * ε)))
  let q : ℝ → ℝ → ℝ := fun ε x => ∫ y : ℝ, γ ε (x - y) ∂μ
  let M : ℝ := (1 / Real.pi) * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c₀ * η ^ σ)
  have hM_nonneg : 0 ≤ M := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)
  have hq_nonneg : ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ, 0 ≤ q ε x := by
    intro ε hε x
    exact integral_nonneg fun y => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hq_fourier : ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ,
      q ε x = (1 / Real.pi) * (∫ η in Set.Ioi (0 : ℝ),
        ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η).re := by
    intro ε hε x
    -- Pointwise Fourier representation of `γ ε (x - y)`
    have hγ_eq : ∀ y : ℝ, ((γ ε (x - y) : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ η : ℝ, Complex.exp (-((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2 -
            Complex.I * (η : ℂ) * ((x - y : ℝ) : ℂ)) := by
      intro y
      have hI := integral_cexp_neg_mul_sq_sub_I_mul (ε / 2) (x - y) (half_pos hε)
      have hrew_I : (fun η : ℝ => Complex.exp (-((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2 -
            Complex.I * (η : ℂ) * ((x - y : ℝ) : ℂ))) =
          fun η : ℝ => Complex.exp (-(((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2) -
            Complex.I * (η : ℂ) * ((x - y : ℝ) : ℂ)) := by
        funext η; congr 2; ring
      rw [hrew_I, hI]
      dsimp [γ]
      rw [show (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_mul]
      congr 1
      have hdiv : Real.pi / (ε / 2) = 2 * Real.pi / ε := by ring
      have harg : (x - y) ^ 2 / (4 * (ε / 2)) = (x - y) ^ 2 / (2 * ε) := by ring
      rw [hdiv, harg, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) ε]
      have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      field_simp [h2π.ne', hrtε.ne', Real.pi_ne_zero]
      linarith
    let Φ : ℝ → ℝ → ℂ := fun y η =>
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2 -
        Complex.I * (η : ℂ) * ((x - y : ℝ) : ℂ))
    have hΦ_int : Integrable (Function.uncurry Φ) (μ.prod volume) := by
      have hdom_prod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-(ε / 2) * p.2 ^ 2))
          (μ.prod volume) :=
        (integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_mul_sq (half_pos hε))
      refine hdom_prod.mono' ((by fun_prop : Continuous (Function.uncurry Φ))).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      dsimp [Function.uncurry, Φ]
      rw [Complex.norm_exp, one_mul]
      have hre : (-((ε / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 -
          Complex.I * (p.2 : ℂ) * ((x - p.1 : ℝ) : ℂ)).re = -(ε / 2) * p.2 ^ 2 := by
        simp [Complex.sub_re, Complex.mul_re, pow_two]
      rw [hre]
    have hqC : ((q ε x : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ η : ℝ, (Complex.exp (-((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2 - Complex.I * (η : ℂ) * (x : ℂ)) *
            ∫ y : ℝ, Complex.exp (Complex.I * (η : ℂ) * (y : ℂ)) ∂μ) := by
      dsimp [q]
      have hγ_int : Integrable (fun y : ℝ => γ ε (x - y)) μ :=
        Integrable.of_bound ((by fun_prop : Continuous (fun y : ℝ => γ ε (x - y)))).aestronglyMeasurable
          (Real.sqrt (2 * Real.pi * ε))⁻¹ (ae_of_all _ fun y => by
            dsimp [γ]
            rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
            have hle1 : Real.exp (-((x - y) ^ 2 / (2 * ε))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
            nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * ε))])
      rw [show (((∫ y : ℝ, γ ε (x - y) ∂μ : ℝ)) : ℂ) =
          ∫ y : ℝ, ((γ ε (x - y) : ℝ) : ℂ) ∂μ from (Complex.ofRealCLM.integral_comp_comm hγ_int).symm]
      simp_rw [hγ_eq]
      rw [integral_const_mul, integral_integral_swap hΦ_int]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [Φ]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    let Ψ : ℝ → ℂ := fun η =>
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2 - Complex.I * (η : ℂ) * (x : ℂ)) *
        ∫ y : ℝ, Complex.exp (Complex.I * (η : ℂ) * (y : ℂ)) ∂μ
    have hΨ_int : Integrable Ψ volume := by
      have h1 := hΦ_int.integral_prod_right
      refine h1.congr (ae_of_all _ fun η => ?_)
      change (∫ y : ℝ, Φ y η ∂μ) = Ψ η
      dsimp [Ψ, Φ]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hΨ_pos : ∀ η ∈ Set.Ioi (0 : ℝ),
        Ψ η = ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η := by
      intro η hη
      dsimp [Ψ, K0]
      rw [stableSubordinator_charFun_pos α hα0 hα2 μ hμ η hη,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hΨ_neg : ∀ η ∈ Set.Ioi (0 : ℝ),
        Ψ (-η) = starRingEnd ℂ (((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η) := by
      intro η hη
      dsimp [Ψ, K0]
      have hchar : ∫ y : ℝ, Complex.exp (Complex.I * ((-η : ℝ) : ℂ) * (y : ℂ)) ∂μ =
          starRingEnd ℂ (Complex.exp (-((η ^ σ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) := by
        convert stableSubordinator_charFun_neg α hα0 hα2 μ hμ η hη using 2
        ext y; congr 1; push_cast; ring
      rw [hchar, map_mul, Complex.conj_ofReal, Complex.ofReal_exp, ← Complex.exp_conj,
        ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg]
      push_cast; ring
    have hsplit_R : ∫ η : ℝ, Ψ η =
        (∫ η in Set.Iio (0 : ℝ), Ψ η) + (∫ η in Set.Ioi (0 : ℝ), Ψ η) := by
      have h1 : ∫ η : ℝ, Ψ η = (∫ η in Set.Iic (0 : ℝ), Ψ η) + (∫ η in Set.Ioi (0 : ℝ), Ψ η) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hΨ_int.integrableOn hΨ_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
      rw [h1, integral_Iic_eq_integral_Iio]
    have hIio_eq : ∫ η in Set.Iio (0 : ℝ), Ψ η =
        starRingEnd ℂ (∫ η in Set.Ioi (0 : ℝ),
          ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η) := by
      have hneg_sub : ∫ η in Set.Iio (0 : ℝ), Ψ η = ∫ η in Set.Ioi (0 : ℝ), Ψ (-η) := by
        rw [← integral_indicator measurableSet_Iio,
          ← integral_neg_eq_self (fun η => (Set.Iio (0 : ℝ)).indicator Ψ η),
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        by_cases hη : 0 < η
        · have hneg : -η < 0 := neg_lt_zero.mpr hη
          simp [Set.indicator, hη, hneg]
        · have hneg : ¬ (-η < 0) := by linarith
          simp [Set.indicator, hη, hneg]
      rw [hneg_sub, integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hΨ_neg)]
      have hint_pos : IntegrableOn (fun η : ℝ => ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η)
          (Set.Ioi 0) volume :=
        hΨ_int.integrableOn.congr (ae_restrict_of_forall_mem measurableSet_Ioi hΨ_pos)
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_pos
    have hIoi_eq : ∫ η in Set.Ioi (0 : ℝ), Ψ η =
        ∫ η in Set.Ioi (0 : ℝ), ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hΨ_pos)
    have hre_eq := congrArg Complex.re hqC
    rw [Complex.ofReal_re] at hre_eq
    rw [hre_eq]
    change (1 / (2 * (Real.pi : ℂ)) * ∫ η : ℝ, Ψ η).re = _
    rw [hsplit_R, hIio_eq, hIoi_eq]
    set Z : ℂ := ∫ η in Set.Ioi (0 : ℝ), ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η
    have hadd : starRingEnd ℂ Z + Z = ((2 * Z.re : ℝ) : ℂ) := by
      rw [add_comm, Complex.add_conj]
    rw [hadd, show (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [Real.pi_ne_zero]
  have hq_le_M : ∀ (ε : ℝ), 0 < ε → ∀ x : ℝ, q ε x ≤ M := by
    intro ε hε x
    rw [hq_fourier ε hε x]
    dsimp [M]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (∫ η in Set.Ioi (0 : ℝ), ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η).re
          ≤ ‖∫ η in Set.Ioi (0 : ℝ), ((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η‖ :=
            Complex.re_le_norm _
      _ ≤ ∫ η in Set.Ioi (0 : ℝ), ‖((Real.exp (-(ε / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c₀ * η ^ σ) := by
            refine integral_mono_ae ?_ hdom0
              (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => ?_)
            · refine (hdom0.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => ?_)).norm
              · exact (Complex.continuous_ofReal.measurable.comp
                  (Real.continuous_exp.measurable.comp
                    (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable.mul
                  (hK0_meas x)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                  hnorm_K0 x η hη]
                have hle1 : Real.exp (-(ε / 2) * η ^ 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η])
                nlinarith [Real.exp_pos (-c₀ * η ^ σ)]
            · dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                hnorm_K0 x η hη]
              have hle1 : Real.exp (-(ε / 2) * η ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η])
              nlinarith [Real.exp_pos (-c₀ * η ^ σ)]
  have hq_tend_p : ∀ x : ℝ, Tendsto (fun n : ℕ => q (((n : ℝ) + 1)⁻¹) x) atTop (nhds (p x)) := by
    intro x
    have hrew : ∀ n : ℕ, q (((n : ℝ) + 1)⁻¹) x =
        (1 / Real.pi) * (∫ η in Set.Ioi (0 : ℝ),
          ((Real.exp (-(((n : ℝ) + 1)⁻¹ / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η).re :=
      fun n => hq_fourier (((n : ℝ) + 1)⁻¹) (by positivity) x
    simp_rw [hrew]
    refine (continuous_const.mul Complex.continuous_re).continuousAt.tendsto.comp ?_
    refine tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (η : ℝ) => ((Real.exp (-(((n : ℝ) + 1)⁻¹ / 2) * η ^ 2) : ℝ) : ℂ) * K0 x η)
      (bound := fun η => Real.exp (-c₀ * η ^ σ))
      (μ := volume.restrict (Set.Ioi 0))
      (fun n => (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable.mul (hK0_meas x))
      hdom0
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun η hη => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          hnorm_K0 x η hη]
        have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : Real.exp (-(((n : ℝ) + 1)⁻¹ / 2) * η ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η, inv_pos.mpr hpos_n])
        nlinarith [Real.exp_pos (-c₀ * η ^ σ)])
      (ae_restrict_of_forall_mem measurableSet_Ioi fun η _ => by
        have h1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 1)⁻¹ / 2) * η ^ 2) atTop (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa using ((h0.div_const 2).neg).mul_const (η ^ 2)
        have h2 : Tendsto (fun n : ℕ => ((Real.exp (-(((n : ℝ) + 1)⁻¹ / 2) * η ^ 2) : ℝ) : ℂ))
            atTop (nhds 1) := by
          simpa [Function.comp_def] using
            (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h1
        simpa using h2.mul_const (K0 x η))
  -- 2. Nonnegativity of `p`
  have hp_nonneg : ∀ x : ℝ, 0 ≤ p x := fun x =>
    ge_of_tendsto' (hq_tend_p x) (fun n => hq_nonneg _ (by positivity) x)
  have hp_le_M : ∀ x : ℝ, p x ≤ M := fun x =>
    le_of_tendsto' (hq_tend_p x) (fun n => hq_le_M _ (by positivity) x)
  -- 3. Identify `μ = volume.withDensity (fun u => ENNReal.ofReal (p u))`
  have htest_eq : ∀ (g : ℝ → ℝ), Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Integrable g volume → ∫ y : ℝ, g y ∂μ = ∫ x : ℝ, g x * p x := by
    intro g hg_cont hg0 hg1 hg_int
    have htend_rhs : Tendsto (fun n : ℕ => ∫ x : ℝ, g x * q (((n : ℝ) + 1)⁻¹) x)
        atTop (nhds (∫ x : ℝ, g x * p x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => M * g x)
        (fun n => ?_) (hg_int.const_mul M)
        (fun n => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 x) (hq_nonneg _ (by positivity) x))]
          have := mul_le_mul_of_nonneg_left (hq_le_M (((n : ℝ) + 1)⁻¹) (by positivity) x) (hg0 x)
          linarith)
        (ae_of_all _ fun x => (hq_tend_p x).const_mul (g x))
      -- Measurability of `q ε` via continuity
      have hq_cont : Continuous (q (((n : ℝ) + 1)⁻¹)) := by
        refine continuous_of_dominated
          (F := fun x y => γ (((n : ℝ) + 1)⁻¹) (x - y))
          (bound := fun _ => (Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)⁻¹))⁻¹)
          (fun x => (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).pow 2).div_const _).neg)).aestronglyMeasurable)
          (fun x => ae_of_all _ fun y => by
            dsimp [γ]
            have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
            have hle1 : Real.exp (-((x - y) ^ 2 / (2 * ((n : ℝ) + 1)⁻¹))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
            nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * ((n : ℝ) + 1)⁻¹))])
          (integrable_const _)
          (ae_of_all _ fun y => continuous_const.mul (Real.continuous_exp.comp
            (((continuous_id.sub continuous_const).pow 2).div_const _).neg))
      exact (hg_cont.mul hq_cont).aestronglyMeasurable
    have htend_lhs : Tendsto (fun n : ℕ => ∫ x : ℝ, g x * q (((n : ℝ) + 1)⁻¹) x)
        atTop (nhds (∫ y : ℝ, g y ∂μ)) := by
      have hconv_eq : ∀ (ε : ℝ), 0 < ε →
          ∫ x : ℝ, g x * q ε x =
          ∫ y : ℝ, (∫ z : ℝ, g (y + Real.sqrt ε * z) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))) ∂μ := by
        intro ε hε
        have hprod_int : Integrable (fun p : ℝ × ℝ => g p.1 * γ ε (p.1 - p.2)) (volume.prod μ) := by
          have hdom : Integrable (fun p : ℝ × ℝ => g p.1 * (Real.sqrt (2 * Real.pi * ε))⁻¹)
              (volume.prod μ) :=
            hg_int.mul_prod (integrable_const _)
          refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
          · exact ((hg_cont.comp continuous_fst).mul (continuous_const.mul
              (Real.continuous_exp.comp
                ((((continuous_fst.sub continuous_snd).pow 2).div_const (2 * ε)).neg)))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 p.1)
              (mul_nonneg (by positivity) (Real.exp_pos _).le))]
            change g p.1 * ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((p.1 - p.2) ^ 2 / (2 * ε)))) ≤
              g p.1 * (Real.sqrt (2 * Real.pi * ε))⁻¹
            have hle1 : Real.exp (-((p.1 - p.2) ^ 2 / (2 * ε))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
            have hfac : 0 ≤ g p.1 * (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
              exact mul_nonneg (hg0 p.1) (by positivity)
            nlinarith
        have hswap : ∫ x : ℝ, g x * q ε x = ∫ y : ℝ, (∫ x : ℝ, g x * γ ε (x - y)) ∂μ := by
          have h1 : (fun x => g x * q ε x) = fun x => ∫ y : ℝ, g x * γ ε (x - y) ∂μ := by
            funext x
            change g x * ∫ y : ℝ, γ ε (x - y) ∂μ = ∫ y : ℝ, g x * γ ε (x - y) ∂μ
            exact (integral_const_mul (g x) (fun y => γ ε (x - y))).symm
          rw [h1]
          exact integral_integral_swap hprod_int
        rw [hswap]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        -- Substitute `x = y + √ε * z`
        have hshift : ∫ x : ℝ, g x * γ ε (x - y) = ∫ u : ℝ, g (y + u) * γ ε u := by
          have h := integral_add_right_eq_self (μ := volume) (fun u : ℝ => g (y + u) * γ ε u) (-y)
          simpa [sub_eq_add_neg] using h
        rw [hshift]
        have hrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        have hscale := Measure.integral_comp_mul_left (fun u : ℝ => g (y + u) * γ ε u) (Real.sqrt ε)
        have hscale' : ∫ u : ℝ, g (y + u) * γ ε u =
            Real.sqrt ε * ∫ z : ℝ, g (y + Real.sqrt ε * z) * γ ε (Real.sqrt ε * z) := by
          rw [hscale, smul_eq_mul, abs_of_pos (inv_pos.mpr hrtε), ← mul_assoc,
            mul_inv_cancel₀ hrtε.ne', one_mul]
        rw [hscale', ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp [γ]
        rw [mul_pow, Real.sq_sqrt hε.le, Real.sqrt_mul (by positivity) ε, mul_inv]
        have harg : ε * z ^ 2 / (2 * ε) = z ^ 2 / 2 := by field_simp [hε.ne']
        rw [harg]
        field_simp [hrtε.ne']
      simp_rw [fun n : ℕ => hconv_eq (((n : ℝ) + 1)⁻¹) (by positivity)]
      have hstd_gauss : ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) = 1 := by
        rw [integral_const_mul]
        have hg := integral_gaussian (1 / 2 : ℝ)
        have hrew : (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) = fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2) := by
          funext z; congr 1; ring
        rw [hrew, hg, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
      have hstd_int : Integrable (fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) volume := by
        have hrew : (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) = fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2) := by
          funext z; congr 1; ring
        rw [show (fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) =
            fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2) by
              funext z; rw [congr_fun hrew z]]
        exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => ?_) (integrable_const 1)
        (fun n => ae_of_all _ fun y => ?_)
        (ae_of_all _ fun y => ?_)
      · refine (continuous_of_dominated
          (F := fun y z => g (y + Real.sqrt (((n : ℝ) + 1)⁻¹) * z) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))))
          (bound := fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
          (fun y => ((hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (continuous_const.mul (Real.continuous_exp.comp
              (((continuous_pow 2).div_const 2).neg)))).aestronglyMeasurable)
          (fun y => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (mul_nonneg (by positivity) (Real.exp_pos _).le))]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg1 _)
              (mul_nonneg (by positivity) (Real.exp_pos (-(z ^ 2 / 2))).le))
          hstd_int
          (ae_of_all _ fun z => (hg_cont.comp (continuous_id.add continuous_const)).mul continuous_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z =>
          mul_nonneg (hg0 _) (mul_nonneg (by positivity) (Real.exp_pos _).le))]
        calc
          ∫ z : ℝ, g (y + Real.sqrt (((n : ℝ) + 1)⁻¹) * z) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
              ≤ ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
            integral_mono_of_nonneg
              (ae_of_all _ fun z => mul_nonneg (hg0 _) (mul_nonneg (by positivity) (Real.exp_pos _).le))
              hstd_int (ae_of_all _ fun z => by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg1 _)
                  (mul_nonneg (by positivity) (Real.exp_pos (-(z ^ 2 / 2))).le))
          _ = 1 := hstd_gauss
      · have hlim_y : g y = ∫ z : ℝ, g y * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
          rw [integral_const_mul, hstd_gauss, mul_one]
        rw [hlim_y]
        refine tendsto_integral_of_dominated_convergence
          (fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
          (fun n => ((hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (continuous_const.mul (Real.continuous_exp.comp
              (((continuous_pow 2).div_const 2).neg)))).aestronglyMeasurable)
          hstd_int
          (fun n => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (mul_nonneg (by positivity) (Real.exp_pos _).le))]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg1 _)
              (mul_nonneg (by positivity) (Real.exp_pos (-(z ^ 2 / 2))).le))
          (ae_of_all _ fun z => by
            have h0 : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
              have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
              simpa [Function.comp_def, Real.sqrt_inv] using
                Real.continuous_sqrt.continuousAt.tendsto.comp hinv
            have harg : Tendsto (fun n : ℕ => y + Real.sqrt (((n : ℝ) + 1)⁻¹) * z) atTop (nhds y) := by
              simpa using tendsto_const_nhds.add (h0.mul_const z)
            exact (hg_cont.continuousAt.tendsto.comp harg).mul_const _)
    exact tendsto_nhds_unique htend_lhs htend_rhs
  let ν : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (p u))
  have hIoo_eq : ∀ a b : ℝ, a < b → μ (Set.Ioo a b) = ν (Set.Ioo a b) := by
    intro a b hab
    let ramp : ℕ → ℝ → ℝ := fun n x =>
      max 0 (min 1 (min (((n : ℝ) + 1) * (x - a)) (((n : ℝ) + 1) * (b - x))))
    have hramp_cont : ∀ n, Continuous (ramp n) := fun n =>
      continuous_const.max (continuous_const.min
        ((continuous_const.mul (continuous_id.sub continuous_const)).min
          (continuous_const.mul (continuous_const.sub continuous_id))))
    have hramp0 : ∀ n x, 0 ≤ ramp n x := fun _ _ => le_max_left _ _
    have hramp1 : ∀ n x, ramp n x ≤ 1 := fun _ _ => max_le zero_le_one (min_le_left _ _)
    have hramp_zero : ∀ n x, x ∉ Set.Ioo a b → ramp n x = 0 := by
      intro n x hx
      dsimp [ramp]
      have hmin_le : min (((n : ℝ) + 1) * (x - a)) (((n : ℝ) + 1) * (b - x)) ≤ 0 := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with hxa | hbx
        · exact le_trans (min_le_left _ _) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        · exact le_trans (min_le_right _ _) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      rw [min_eq_right (hmin_le.trans zero_le_one), max_eq_left hmin_le]
    have hramp_int : ∀ n, Integrable (ramp n) volume := by
      intro n
      have hdom : Integrable ((Set.Icc a b).indicator (fun _ => (1 : ℝ))) volume :=
        (integrableOn_const (by simp : volume (Set.Icc a b) ≠ ⊤)).integrable_indicator measurableSet_Icc
      refine hdom.mono' (hramp_cont n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hramp0 n x)]
      by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]; exact hramp1 n x
      · rw [hramp_zero n x hx]
        by_cases hx' : x ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hx']; exact zero_le_one
        · rw [Set.indicator_of_notMem hx']
    have hramp_lint : ∀ n,
        ∫⁻ x : ℝ, ENNReal.ofReal (ramp n x) ∂μ = ∫⁻ x : ℝ, ENNReal.ofReal (ramp n x) ∂ν := by
      intro n
      have h1 : Integrable (ramp n) μ :=
        Integrable.of_bound (hramp_cont n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hramp0 n x)]; exact hramp1 n x)
      have h2 : Integrable (fun x => ramp n x * p x) volume :=
        ((hramp_int n).const_mul M).mono' ((hramp_cont n).mul hp_cont).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hramp0 n x) (hp_nonneg x))]
            have := mul_le_mul_of_nonneg_left (hp_le_M x) (hramp0 n x)
            linarith)
      rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => hramp0 n x),
        htest_eq (ramp n) (hramp_cont n) (hramp0 n) (hramp1 n) (hramp_int n),
        ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x => mul_nonneg (hramp0 n x) (hp_nonneg x))]
      dsimp [ν]
      have hf_meas : Measurable (fun u : ℝ => ENNReal.ofReal (p u)) :=
        ENNReal.measurable_ofReal.comp hp_cont.measurable
      have hg_meas : Measurable (fun x : ℝ => ENNReal.ofReal (ramp n x)) :=
        ENNReal.measurable_ofReal.comp (hramp_cont n).measurable
      rw [lintegral_withDensity_eq_lintegral_mul volume hf_meas hg_meas]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hp_nonneg x), mul_comm]
    have hmono : Monotone (fun n x => ENNReal.ofReal (ramp n x)) := by
      intro n m hnm x
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ Set.Ioo a b
      · have hxa : 0 < x - a := sub_pos.mpr hx.1
        have hbx : 0 < b - x := sub_pos.mpr hx.2
        have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
        exact max_le_max_left 0 (min_le_min_left 1 (min_le_min
          (mul_le_mul_of_nonneg_right hle hxa.le) (mul_le_mul_of_nonneg_right hle hbx.le)))
      · rw [hramp_zero n x hx, hramp_zero m x hx]
    have hsup_eq : ∀ x : ℝ, (⨆ n : ℕ, ENNReal.ofReal (ramp n x)) =
        (Set.Ioo a b).indicator 1 x := by
      intro x
      by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        refine le_antisymm (iSup_le fun n => by
            simpa using ENNReal.ofReal_le_ofReal (hramp1 n x)) ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (max (x - a)⁻¹ (b - x)⁻¹)
        refine le_iSup_of_le N ?_
        have h1 : 1 ≤ ((N : ℝ) + 1) * (x - a) := by
          have hxa : 0 < x - a := sub_pos.mpr hx.1
          have : (x - a)⁻¹ < (N : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
          exact ((inv_lt_iff_one_lt_mul₀ hxa).mp this).le
        have h2 : 1 ≤ ((N : ℝ) + 1) * (b - x) := by
          have hbx : 0 < b - x := sub_pos.mpr hx.2
          have : (b - x)⁻¹ < (N : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
          exact ((inv_lt_iff_one_lt_mul₀ hbx).mp this).le
        have hrN : ramp N x = 1 := by
          dsimp [ramp]
          rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
        rw [hrN, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hx]
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        rw [hramp_zero n x hx, ENNReal.ofReal_zero]
    have h1 := lintegral_iSup (μ := μ) (fun n => ENNReal.measurable_ofReal.comp (hramp_cont n).measurable) hmono
    have h2 := lintegral_iSup (μ := ν) (fun n => ENNReal.measurable_ofReal.comp (hramp_cont n).measurable) hmono
    simp_rw [Function.comp_apply, hsup_eq] at h1 h2
    rw [lintegral_indicator_one measurableSet_Ioo] at h1 h2
    rw [h1, h2]
    exact iSup_congr hramp_lint
  have hIio_eq : ∀ c : ℝ, μ (Set.Iio c) = ν (Set.Iio c) := by
    intro c
    have hunion : Set.Iio c = ⋃ n : ℕ, Set.Ioo (c - ((n : ℝ) + 1)) c := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        obtain ⟨N, hN⟩ := exists_nat_gt (c - x)
        exact ⟨N, by linarith, hx⟩
      · rintro ⟨_, _, hx⟩; exact hx
    have hmono : Monotone (fun n : ℕ => Set.Ioo (c - ((n : ℝ) + 1)) c) := by
      intro n m hnm x hx
      have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
      exact ⟨by linarith [hx.1], hx.2⟩
    rw [hunion, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun n => hIoo_eq (c - ((n : ℝ) + 1)) c (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hμ_eq_ν : μ = ν := by
    refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iio) (fun n : ℕ => Set.Iio ((n : ℝ) + 1))
      (borel_eq_generateFrom_Iio (α := ℝ)) ?_ ?_ (fun i => ⟨(i : ℝ) + 1, rfl⟩)
      (fun i => measure_ne_top μ _) ?_
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact ⟨min a b, Set.Iio_inter_Iio.symm⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_gt x
      exact ⟨N, by linarith⟩
    · rintro _ ⟨c, rfl⟩
      exact hIio_eq c
  exact ⟨hp_cont, hp_nonneg, hμ_eq_ν,
    fun u θ hu hθ0 hθpi hangle => ray_rotation_integral_eq α hα0 hα2 u θ hu hθ0 hθpi hangle⟩

end FractionalTorusHeatTrace

theorem solution
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    Continuous p ∧
    (∀ u : ℝ, 0 ≤ p u) ∧
    μ = volume.withDensity (fun u => ENNReal.ofReal (p u)) ∧
    (∀ (u θ : ℝ), 0 < u → 0 ≤ θ → θ ≤ Real.pi / 2 →
      (θ + Real.pi / 2) * (α / 2) < Real.pi / 2 →
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
      ∫ r in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
          ((r ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((θ + Real.pi / 2) * (α / 2) : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (θ : ℂ))) := by
  exact FractionalTorusHeatTrace.stableSubordinator_fourier_density_and_ray_rotation_proof α hα0 hα2 μ hμ
