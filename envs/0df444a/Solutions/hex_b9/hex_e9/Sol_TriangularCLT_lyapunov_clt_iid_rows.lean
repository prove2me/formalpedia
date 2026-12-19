-- Prove2me | solution 1 for TriangularCLT.lyapunov_clt_iid_rows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:24.060932+00:00
-- url     : https://prove2.me/submissions/f6767555-b022-4e32-98b6-dfb80002388a

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Complex

namespace LyapCLTDev

/-- Pointwise Taylor bound: `‖e^{ix} − 1 − ix + x²/2‖ ≤ 4|x|^{2+ζ}` for `0 < ζ ≤ 1`. -/
theorem taylor_bound (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (x : ℝ) :
    ‖cexp (x * I) - 1 - x * I + (x ^ 2 / 2 : ℝ)‖ ≤ 4 * |x| ^ (2 + ζ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [ofReal_zero, zero_mul, Complex.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero, norm_zero, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have hrp : |x| ^ (2 + ζ) = |x| ^ 2 * |x| ^ ζ := by
    rw [Real.rpow_add hxpos, Real.rpow_two]
  by_cases hx : |x| ≤ 1
  · have hz : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
    have hb := Complex.exp_bound hz (n := 3) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + x * I - ((x ^ 2 / 2 : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring_nf
      simp [I_sq]
      ring
    rw [hsum] at hb
    have hnorm : ‖(x : ℂ) * I‖ = |x| := by simp
    rw [hnorm] at hb
    have h3 : |x| ^ 3 ≤ |x| ^ (2 + ζ) := by
      rw [hrp, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc |x| = |x| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |x| ^ ζ := Real.rpow_le_rpow_of_exponent_ge hxpos hx hζ1
    have heq : cexp (x * I) - 1 - x * I + ((x ^ 2 / 2 : ℝ) : ℂ) =
        cexp (x * I) - (1 + x * I - ((x ^ 2 / 2 : ℝ) : ℂ)) := by ring
    rw [heq]
    calc _ ≤ |x| ^ 3 * ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) := hb
      _ ≤ |x| ^ 3 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          norm_num [Nat.factorial]
      _ ≤ 4 * |x| ^ (2 + ζ) := by nlinarith [h3, pow_nonneg hxpos.le 3]
  · push Not at hx
    have h2 : |x| ^ 2 ≤ |x| ^ (2 + ζ) := by
      rw [hrp]
      have : 1 ≤ |x| ^ ζ := Real.one_le_rpow hx.le hζ0.le
      nlinarith [sq_nonneg |x|]
    have he : ‖cexp (x * I)‖ = 1 := by simp
    calc ‖cexp (x * I) - 1 - x * I + ((x ^ 2 / 2 : ℝ) : ℂ)‖
        ≤ ‖cexp (x * I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖ + ‖((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ = 1 + 1 + |x| + x ^ 2 / 2 := by
          rw [he]; simp
      _ ≤ 4 * |x| ^ 2 := by nlinarith [sq_abs x, hx]
      _ ≤ 4 * |x| ^ (2 + ζ) := by linarith


theorem charfun_bound {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (hf : Measurable f) (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hmom : Integrable (fun x => |f x| ^ (2 + ζ)) μ) (hint : Integrable f μ)
    (hsq : Integrable (fun x => f x ^ 2) μ) (hmean : ∫ x, f x ∂μ = 0) (t : ℝ) :
    ‖(∫ x, cexp (((t * f x : ℝ) : ℂ) * I) ∂μ) - (1 - ((t ^ 2 * (∫ x, f x ^ 2 ∂μ) / 2 : ℝ) : ℂ))‖ ≤
      4 * |t| ^ (2 + ζ) * ∫ x, |f x| ^ (2 + ζ) ∂μ := by
  have iE : Integrable (fun x => cexp (((t * f x : ℝ) : ℂ) * I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (hf.const_mul t)).mul_const I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have i1 : Integrable (fun _ : E => (1 : ℂ)) μ := integrable_const _
  have iL : Integrable (fun x => ((t * f x : ℝ) : ℂ) * I) μ :=
    ((hint.const_mul t).ofReal).mul_const I
  have iQ : Integrable (fun x => (((t * f x) ^ 2 / 2 : ℝ) : ℂ)) μ := by
    have : Integrable (fun x => t ^ 2 * f x ^ 2 / 2) μ := (hsq.const_mul (t ^ 2)).div_const 2
    exact (this.congr (Eventually.of_forall fun x =>
      (by ring : t ^ 2 * f x ^ 2 / 2 = (t * f x) ^ 2 / 2))).ofReal
  have hL : ∫ x, ((t * f x : ℝ) : ℂ) * I ∂μ = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, hmean]; simp
  have hQ : ∫ x, (((t * f x) ^ 2 / 2 : ℝ) : ℂ) ∂μ = ((t ^ 2 * (∫ x, f x ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    rw [← integral_const_mul, ← integral_div]
    congr 1; funext x; ring
  have key : (∫ x, cexp (((t * f x : ℝ) : ℂ) * I) ∂μ) - (1 - ((t ^ 2 * (∫ x, f x ^ 2 ∂μ) / 2 : ℝ) : ℂ)) =
      ∫ x, (cexp (((t * f x : ℝ) : ℂ) * I) - 1 - ((t * f x : ℝ) : ℂ) * I +
        (((t * f x) ^ 2 / 2 : ℝ) : ℂ)) ∂μ := by
    rw [integral_add (f := fun x => cexp (((t * f x : ℝ) : ℂ) * I) - 1 - ((t * f x : ℝ) : ℂ) * I)
        (by exact (iE.sub i1).sub iL) iQ,
      integral_sub (f := fun x => cexp (((t * f x : ℝ) : ℂ) * I) - 1) (by exact iE.sub i1) iL,
      integral_sub iE i1, hL, hQ]
    simp only [integral_const, probReal_univ, one_smul, sub_zero]
    ring
  rw [key]
  have hb : ∀ x, ‖cexp (((t * f x : ℝ) : ℂ) * I) - 1 - ((t * f x : ℝ) : ℂ) * I +
      (((t * f x) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 4 * |t| ^ (2 + ζ) * |f x| ^ (2 + ζ) := by
    intro x
    have := taylor_bound ζ hζ0 hζ1 (t * f x)
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at this
    linarith
  calc _ ≤ ∫ x, ‖cexp (((t * f x : ℝ) : ℂ) * I) - 1 - ((t * f x : ℝ) : ℂ) * I +
        (((t * f x) ^ 2 / 2 : ℝ) : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, 4 * |t| ^ (2 + ζ) * |f x| ^ (2 + ζ) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hmom.const_mul _) (Eventually.of_forall hb)
    _ = 4 * |t| ^ (2 + ζ) * ∫ x, |f x| ^ (2 + ζ) ∂μ := integral_const_mul _ _


/-- Characteristic function of a row sum of i.i.d. transformed observations. -/
theorem charFun_rowSum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E)
    (X : ℕ → Ω → E) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ)
    (hind : iIndepFun X P) (f : E → ℝ) (hf : Measurable f) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i ∈ Finset.range n, f (X i ω))) t =
      (∫ x, cexp (((t * f x : ℝ) : ℂ) * I) ∂μ) ^ n := by
  have hind' : iIndepFun (fun i => f ∘ X i) P := hind.comp (fun _ => f) (fun _ => hf)
  have h := (iIndepFun_iff_finset.mp hind' (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (hf.comp (hX i)).aemeasurable)
  have h2 := congrFun h t
  simp only [Function.comp_apply] at h2
  rw [h2, Finset.prod_apply]
  have hi (i : ℕ) : charFun (P.map (f ∘ X i)) t = ∫ x, cexp (((t * f x : ℝ) : ℂ) * I) ∂μ := by
    have hm : P.map (f ∘ X i) = μ.map f := by
      rw [← hlaw i, Measure.map_map hf (hX i)]
    rw [hm, charFun_apply_real, integral_map hf.aemeasurable]
    · congr 1; funext x; push_cast; ring_nf
    · exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.const_mul _).mul_const I)).aestronglyMeasurable
  rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_const, Finset.card_range]


/-- **Lyapunov CLT for triangular arrays with i.i.d. rows.** -/
theorem lyapunov_clt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ)
    (hind : iIndepFun X P) (f : ℕ → E → ℝ) (hf : ∀ n, Measurable (f n))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hmom : ∀ᶠ n in atTop, Integrable (fun x => |f n x| ^ (2 + ζ)) μ)
    (hint : ∀ᶠ n in atTop, Integrable (f n) μ)
    (hsq : ∀ᶠ n in atTop, Integrable (fun x => f n x ^ 2) μ)
    (hmean : ∀ᶠ n in atTop, ∫ x, f n x ∂μ = 0) (v : ℝ)
    (hvar : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 v))
    (hlyap : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, |f n x| ^ (2 + ζ) ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range n, f n (X i ω)) atTop id
      (fun _ => P) (gaussianReal 0 v.toNNReal) := by
  have hv0 : 0 ≤ v := ge_of_tendsto hvar (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun x => sq_nonneg _))
  have hmS (n : ℕ) : Measurable (fun ω => ∑ i ∈ Finset.range n, f n (X i ω)) :=
    Finset.measurable_sum _ fun i _ => (hf n).comp (hX i)
  refine ⟨fun n => (hmS n).aemeasurable, aemeasurable_id,
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_⟩
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
  rw [charFun_gaussianReal]
  simp only [charFun_rowSum P μ X hX hlaw hind _ (hf _)]
  set φ : ℕ → ℂ := fun n => ∫ x, cexp (((t * f n x : ℝ) : ℂ) * I) ∂μ with hφ
  have hlim : cexp (t * (0:ℝ) * I - (v.toNNReal : ℝ) * t ^ 2 / 2) = cexp (-((v * t ^ 2 / 2 : ℝ) : ℂ)) := by
    congr 1; rw [Real.coe_toNNReal _ hv0]; push_cast; ring
  rw [hlim]
  apply tendsto_pow_exp_of_isLittleO_sub_add_div
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- the controlling sequence
  have hT : Tendsto (fun n : ℕ => 4 * |t| ^ (2 + ζ) * ((n : ℝ) * ∫ x, |f n x| ^ (2 + ζ) ∂μ) +
      t ^ 2 / 2 * |(n : ℝ) * (∫ x, f n x ^ 2 ∂μ) - v|) atTop (𝓝 0) := by
    have h1 := hlyap.const_mul (4 * |t| ^ (2 + ζ))
    have h2 := ((hvar.sub_const v).abs).const_mul (t ^ 2 / 2)
    simpa using h1.add h2
  filter_upwards [(hT.eventually (gt_mem_nhds hc)), eventually_gt_atTop 0, hmom, hint, hsq, hmean]
    with n hn hn0 hmom' hint' hsq' hmean'
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb := charfun_bound μ (f n) (hf n) ζ hζ0 hζ1 hmom' hint' hsq' hmean' t
  set σ := ∫ x, f n x ^ 2 ∂μ
  set ρ := ∫ x, |f n x| ^ (2 + ζ) ∂μ
  have hsplit : φ n - (1 + (-((v * t ^ 2 / 2 : ℝ) : ℂ)) / n) =
      (φ n - (1 - ((t ^ 2 * σ / 2 : ℝ) : ℂ))) + (((t ^ 2 / 2 * (v / n - σ)) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have hn1 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / n := by simp
  rw [hsplit, hn1]
  calc ‖(φ n - (1 - ((t ^ 2 * σ / 2 : ℝ) : ℂ))) + (((t ^ 2 / 2 * (v / n - σ)) : ℝ) : ℂ)‖
      ≤ 4 * |t| ^ (2 + ζ) * ρ + |t ^ 2 / 2 * (v / n - σ)| := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add hb le_rfl
    _ = (4 * |t| ^ (2 + ζ) * (n * ρ) + t ^ 2 / 2 * |n * σ - v|) / n := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2 / 2)]
        have : |v / n - σ| = |n * σ - v| / n := by
          rw [show v / n - σ = -(n * σ - v) / n by field_simp; ring, abs_div, abs_neg,
            abs_of_pos hnr]
        rw [this]; field_simp
    _ ≤ c * (1 / n) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hn.le (by positivity)

end LyapCLTDev

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ)
    (hind : iIndepFun X P) (f : ℕ → E → ℝ) (hf : ∀ n, Measurable (f n))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hmom : ∀ᶠ n in atTop, Integrable (fun x => |f n x| ^ (2 + ζ)) μ)
    (hint : ∀ᶠ n in atTop, Integrable (f n) μ)
    (hsq : ∀ᶠ n in atTop, Integrable (fun x => f n x ^ 2) μ)
    (hmean : ∀ᶠ n in atTop, ∫ x, f n x ∂μ = 0) (v : ℝ)
    (hvar : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 v))
    (hlyap : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, |f n x| ^ (2 + ζ) ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range n, f n (X i ω)) atTop id
      (fun _ => P) (gaussianReal 0 v.toNNReal) :=
  LyapCLTDev.lyapunov_clt P μ X hX hlaw hind f hf ζ hζ0 hζ1 hmom hint hsq hmean v hvar hlyap
