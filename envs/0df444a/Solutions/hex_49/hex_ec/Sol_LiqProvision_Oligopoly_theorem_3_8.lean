-- Prove2me | solution 1 for LiqProvision.Oligopoly.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T07:24:15.687034+00:00
-- url     : https://prove2.me/submissions/108ed006-99bc-4475-ac27-05c6233b4b6e

import Mathlib
import Definitions.hex_8b.hex_27.Def_LiqProvision_Oligopoly_Model

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace LiqProvThm38

open LiqProvision.Oligopoly


/-! ### 1. Positive Log-Concave Probability Densities on `ℝ` -/

private structure PosLogConcavePDF (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  integrable : Integrable f volume
  integral_eq_one : ∫ x, f x = 1
  concave_log : ConcaveOn ℝ univ (fun x => Real.log (f x))

private lemma PosLogConcavePDF.of_standing {f : ℝ → ℝ} (hd : IsDensity f) (hlc : LogConcave f) :
    PosLogConcavePDF f :=
  ⟨hd.1, hd.2.1, hd.2.2, hlc⟩

private lemma PosLogConcavePDF.nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) : 0 ≤ f x :=
  (hf.pos x).le

private lemma PosLogConcavePDF.continuous {f : ℝ → ℝ} (hf : PosLogConcavePDF f) : Continuous f := by
  have hlog_c : Continuous (fun x => Real.log (f x)) := by
    rw [← continuousOn_univ]
    have h := hf.concave_log.continuousOn_interior
    simpa [interior_univ] using h
  have heq : f = fun x => Real.exp (Real.log (f x)) := funext fun x => (Real.exp_log (hf.pos x)).symm
  rw [heq]; exact Real.continuous_exp.comp hlog_c

private lemma PosLogConcavePDF.measurable {f : ℝ → ℝ} (hf : PosLogConcavePDF f) : Measurable f :=
  hf.continuous.measurable

private lemma PosLogConcavePDF.exists_exp_decay_abs {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, f x ≤ C * Real.exp (-r * |x|) := by
  -- Find `b > 0` with `f b < f 0`
  have hb_ex : ∃ b > (0 : ℝ), f b < f 0 := by
    by_contra h; push Not at h
    let R : ℝ := 2 / f 0
    have hR : 0 < R := div_pos two_pos (hf.pos 0)
    have h1 : R * f 0 ≤ ∫ x in Ioc (0 : ℝ) R, f x := by
      have hc : ∫ _ in Ioc (0 : ℝ) R, f 0 = R * f 0 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hR.le]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hf.integrable.integrableOn measurableSet_Ioc fun x hx => h x hx.1
    have h2 : ∫ x in Ioc (0 : ℝ) R, f x ≤ ∫ x, f x :=
      setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have hRf : R * f 0 = 2 := div_mul_cancel₀ 2 (hf.pos 0).ne'
    linarith [hf.integral_eq_one]
  -- Find `a < 0` with `f a < f 0`
  have ha_ex : ∃ a < (0 : ℝ), f a < f 0 := by
    by_contra h; push Not at h
    let R : ℝ := 2 / f 0
    have hR : 0 < R := div_pos two_pos (hf.pos 0)
    have h1 : R * f 0 ≤ ∫ x in Ioc (-R) (0 : ℝ), f x := by
      have hc : ∫ _ in Ioc (-R) (0 : ℝ), f 0 = R * f 0 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_neg_eq_add, zero_add,
            ENNReal.toReal_ofReal hR.le]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hf.integrable.integrableOn measurableSet_Ioc fun x hx => by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact le_rfl
          · exact h x hlt
    have h2 : ∫ x in Ioc (-R) (0 : ℝ), f x ≤ ∫ x, f x :=
      setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have hRf : R * f 0 = 2 := div_mul_cancel₀ 2 (hf.pos 0).ne'
    linarith [hf.integral_eq_one]
  obtain ⟨b, hb_pos, hfb⟩ := hb_ex
  obtain ⟨a, ha_neg, hfa⟩ := ha_ex
  let r₁ : ℝ := (Real.log (f 0) - Real.log (f b)) / b
  have hr₁ : 0 < r₁ := div_pos (sub_pos.mpr (Real.log_lt_log (hf.pos b) hfb)) hb_pos
  have hright : ∀ x ≥ b, f x ≤ f 0 * Real.exp (-r₁ * x) := fun x hx => by
    have hx_pos : 0 < x := hb_pos.trans_le hx
    have hθ_nn : 0 ≤ b / x := div_nonneg hb_pos.le hx_pos.le
    have h1θ_nn : 0 ≤ 1 - b / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx)
    have hcomb : (1 - b / x) • (0 : ℝ) + (b / x) • x = b := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx_pos.ne']
    have hconc := hf.concave_log.2 (mem_univ (0 : ℝ)) (mem_univ x) h1θ_nn hθ_nn (sub_add_cancel _ _)
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hlog_le : Real.log (f x) ≤ Real.log (f 0) - r₁ * x := by
      have hmul : b / x * Real.log (f x) ≤ Real.log (f b) - (1 - b / x) * Real.log (f 0) := by linarith
      have h1 : Real.log (f x) ≤ (x / b) * (Real.log (f b) - (1 - b / x) * Real.log (f 0)) := by
        have hxb : 0 < x / b := div_pos hx_pos hb_pos
        have := mul_le_mul_of_nonneg_left hmul hxb.le
        rwa [← mul_assoc, show (x / b) * (b / x) = 1 by field_simp [hb_pos.ne', hx_pos.ne'], one_mul] at this
      have h2 : (x / b) * (Real.log (f b) - (1 - b / x) * Real.log (f 0)) = Real.log (f 0) - r₁ * x := by
        dsimp only [r₁]; field_simp [hb_pos.ne', hx_pos.ne']; ring
      linarith
    calc f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf.pos x)).symm
      _ ≤ Real.exp (Real.log (f 0) - r₁ * x) := Real.exp_le_exp.mpr hlog_le
      _ = f 0 * Real.exp (-r₁ * x) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hf.pos 0), neg_mul]
  let r₂ : ℝ := (Real.log (f 0) - Real.log (f a)) / (-a)
  have hr₂ : 0 < r₂ := div_pos (sub_pos.mpr (Real.log_lt_log (hf.pos a) hfa)) (neg_pos.mpr ha_neg)
  have hleft : ∀ x ≤ a, f x ≤ f 0 * Real.exp (r₂ * x) := fun x hx => by
    have hx_neg : x < 0 := hx.trans_lt ha_neg
    have hθ_nn : 0 ≤ a / x := div_nonneg_of_nonpos ha_neg.le hx_neg.le
    have h1θ_nn : 0 ≤ 1 - a / x := sub_nonneg.mpr ((div_le_one_of_neg hx_neg).mpr hx)
    have hcomb : (1 - a / x) • (0 : ℝ) + (a / x) • x = a := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx_neg.ne]
    have hconc := hf.concave_log.2 (mem_univ (0 : ℝ)) (mem_univ x) h1θ_nn hθ_nn (sub_add_cancel _ _)
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hlog_le : Real.log (f x) ≤ Real.log (f 0) + r₂ * x := by
      have hmul : a / x * Real.log (f x) ≤ Real.log (f a) - (1 - a / x) * Real.log (f 0) := by linarith
      have hxa : 0 < x / a := div_pos_of_neg_of_neg hx_neg ha_neg
      have h1 : Real.log (f x) ≤ (x / a) * (Real.log (f a) - (1 - a / x) * Real.log (f 0)) := by
        have := mul_le_mul_of_nonneg_left hmul hxa.le
        rwa [← mul_assoc, show (x / a) * (a / x) = 1 by field_simp [ha_neg.ne, hx_neg.ne], one_mul] at this
      have h2 : (x / a) * (Real.log (f a) - (1 - a / x) * Real.log (f 0)) = Real.log (f 0) + r₂ * x := by
        dsimp only [r₂]; field_simp [ha_neg.ne, hx_neg.ne]; ring
      linarith
    calc f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf.pos x)).symm
      _ ≤ Real.exp (Real.log (f 0) + r₂ * x) := Real.exp_le_exp.mpr hlog_le
      _ = f 0 * Real.exp (r₂ * x) := by rw [Real.exp_add, Real.exp_log (hf.pos 0)]
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨M₀, _, hM₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ha_neg.le.trans hb_pos.le))
    hf.continuous.continuousOn
  let C : ℝ := max (f 0) (f M₀ * Real.exp (r * max (-a) b))
  have hC : 0 < C := (hf.pos 0).trans_le (le_max_left _ _)
  refine ⟨C, hC, r, hr, fun x => ?_⟩
  rcases le_or_gt x a with hxa | hax
  · have h1 := hleft x hxa
    have h2 : r₂ * x ≤ -r * |x| := by
      rw [abs_of_neg (hxa.trans_lt ha_neg), mul_neg, neg_mul]
      have : r ≤ r₂ := min_le_right _ _
      nlinarith [hxa.trans_lt ha_neg]
    exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC.le)
  · rcases le_or_gt b x with hbx | hxb
    · have h1 := hright x hbx
      have h2 : -r₁ * x ≤ -r * |x| := by
        rw [abs_of_pos (hb_pos.trans_le hbx)]
        have : r ≤ r₁ := min_le_left _ _
        nlinarith [hb_pos.trans_le hbx]
      exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC.le)
    · have hxm : f x ≤ f M₀ := hM₀ ⟨hax.le, hxb.le⟩
      have habs : |x| ≤ max (-a) b := by
        rw [abs_le]; exact ⟨by linarith [le_max_left (-a) b], by linarith [le_max_right (-a) b]⟩
      have hmul : f M₀ ≤ f M₀ * Real.exp (r * max (-a) b) * Real.exp (-r * |x|) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (hf.nonneg M₀) (Real.one_le_exp (by nlinarith))
      exact (hxm.trans hmul).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma PosLogConcavePDF.bddAbove {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ M > 0, ∀ x, f x ≤ M := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨C, hC, fun x => (hdec x).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))

private lemma PosLogConcavePDF.tendsto_zero_atTop {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine squeeze_zero' (Eventually.of_forall hf.nonneg)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => by
      simpa [abs_of_nonneg hx] using hdec x) ?_
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul C

private lemma PosLogConcavePDF.tendsto_zero_atBot {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine squeeze_zero' (Eventually.of_forall hf.nonneg)
    ((eventually_le_atBot (0 : ℝ)).mono fun x hx => by
      simpa [abs_of_nonpos hx, mul_neg, neg_mul] using hdec x) ?_
  simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hr tendsto_id)).const_mul C

private lemma pow_abs_mul_exp_neg_le {r : ℝ} (hr : 0 < r) (p : ℕ) (x : ℝ) :
    |x| ^ p * Real.exp (-r * |x|) ≤
      ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have h1 : (r / 2 * |x|) ^ p / (p.factorial : ℝ) ≤ Real.exp (r / 2 * |x|) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hr2.le (abs_nonneg x)) p
  have hfac : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have h2 : |x| ^ p ≤ ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (r / 2 * |x|) := by
    rw [mul_pow, div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr2 p)]
    linarith
  calc |x| ^ p * Real.exp (-r * |x|)
      ≤ (((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (r / 2 * |x|)) * Real.exp (-r * |x|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic (0 : ℝ)) volume := by
      have h := integrableOn_exp_mul_Iic ha (0 : ℝ)
      exact h
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · have h2 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma PosLogConcavePDF.integrable_pow_mul {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p * f x) volume := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  have hdom : Integrable (fun x : ℝ => (C * ((p.factorial : ℝ) / (r / 2) ^ p)) * Real.exp (-(r / 2) * |x|)) volume :=
    (integrable_exp_neg_abs (half_pos hr)).const_mul _
  refine hdom.mono' ((continuous_pow p).mul hf.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (hf.pos x)]
  calc |x| ^ p * f x ≤ |x| ^ p * (C * Real.exp (-r * |x|)) :=
        mul_le_mul_of_nonneg_left (hdec x) (pow_nonneg (abs_nonneg x) p)
    _ = C * (|x| ^ p * Real.exp (-r * |x|)) := by ring
    _ ≤ C * (((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|)) :=
        mul_le_mul_of_nonneg_left (pow_abs_mul_exp_neg_le hr p x) hC.le
    _ = (C * ((p.factorial : ℝ) / (r / 2) ^ p)) * Real.exp (-(r / 2) * |x|) := by ring

private lemma PosLogConcavePDF.bddAbove_abs_mul {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ M > 0, ∀ x : ℝ, |x * f x| ≤ M := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  let M : ℝ := C * (1 / (r / 2))
  have hM : 0 < M := mul_pos hC (div_pos one_pos (half_pos hr))
  refine ⟨M, hM, fun x => ?_⟩
  rw [abs_mul, abs_of_pos (hf.pos x)]
  have h1 := pow_abs_mul_exp_neg_le hr 1 x
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  calc |x| * f x ≤ |x| * (C * Real.exp (-r * |x|)) :=
        mul_le_mul_of_nonneg_left (hdec x) (abs_nonneg x)
    _ = C * (|x| * Real.exp (-r * |x|)) := by ring
    _ ≤ C * ((1 / (r / 2)) * Real.exp (-(r / 2) * |x|)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ ≤ C * ((1 / (r / 2)) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC.le
        exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
    _ = M := by dsimp only [M]; ring

private lemma PosLogConcavePDF.cdf_le_exp_decay {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, ∫ y in Iic x, f y ≤ C * Real.exp (r * x) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨max (C / r) 1, zero_lt_one.trans_le (le_max_right _ _), r, hr, fun x => ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · have h1 : ∫ y in Iic x, f y ≤ ∫ y in Iic x, C * Real.exp (r * y) := by
      refine setIntegral_mono_on hf.integrable.integrableOn ((integrableOn_exp_mul_Iic hr x).const_mul C)
        measurableSet_Iic fun y hy => ?_
      have hyn : y ≤ 0 := hy.trans hx
      simpa [abs_of_nonpos hyn, mul_neg, neg_mul] using hdec y
    have h2 : ∫ y in Iic x, C * Real.exp (r * y) = (C / r) * Real.exp (r * x) := by
      rw [integral_const_mul, integral_exp_mul_Iic hr x]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : ∫ y in Iic x, f y ≤ 1 := by
      rw [← hf.integral_eq_one]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have h2 : 1 ≤ Real.exp (r * x) := Real.one_le_exp (by positivity)
    calc ∫ y in Iic x, f y ≤ 1 * Real.exp (r * x) := by linarith
      _ ≤ max (C / r) 1 * Real.exp (r * x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma PosLogConcavePDF.survival_le_exp_decay {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, ∫ y in Ioi x, f y ≤ C * Real.exp (-r * x) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨max (C / r) 1, zero_lt_one.trans_le (le_max_right _ _), r, hr, fun x => ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · have h1 : ∫ y in Ioi x, f y ≤ ∫ y in Ioi x, C * Real.exp (-r * y) := by
      refine setIntegral_mono_on hf.integrable.integrableOn
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) x).const_mul C)
        measurableSet_Ioi fun y hy => ?_
      have hyp : 0 ≤ y := hx.trans hy.le
      simpa [abs_of_nonneg hyp] using hdec y
    have h2 : ∫ y in Ioi x, C * Real.exp (-r * y) = (C / r) * Real.exp (-r * x) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) x]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : ∫ y in Ioi x, f y ≤ 1 := by
      rw [← hf.integral_eq_one]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have h2 : 1 ≤ Real.exp (-r * x) := Real.one_le_exp (by nlinarith)
    calc ∫ y in Ioi x, f y ≤ 1 * Real.exp (-r * x) := by linarith
      _ ≤ max (C / r) 1 * Real.exp (-r * x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma PosLogConcavePDF.cdf_add_survival_eq_one {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    (∫ y in Iic x, f y) + (∫ y in Ioi x, f y) = 1 := by
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf.integrable.integrableOn hf.integrable.integrableOn,
      Iic_union_Ioi, setIntegral_univ, hf.integral_eq_one]

private lemma PosLogConcavePDF.cdf_pos {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    0 < ∫ y in Iic x, f y := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (sub_one_lt x).le) hf.continuous.continuousOn
  have h1 : f m ≤ ∫ y in Ioc (x - 1) x, f y := by
    have hc : ∫ _ in Ioc (x - 1) x, f m = f m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_sub_cancel,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf.integrable.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
  exact (hf.pos m).trans_le (h1.trans (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (Eventually.of_forall Ioc_subset_Iic_self)))

private lemma PosLogConcavePDF.survival_pos {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    0 < ∫ y in Ioi x, f y := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (lt_add_one x).le) hf.continuous.continuousOn
  have h1 : f m ≤ ∫ y in Ioc x (x + 1), f y := by
    have hc : ∫ _ in Ioc x (x + 1), f m = f m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf.integrable.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
  exact (hf.pos m).trans_le (h1.trans (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (Eventually.of_forall Ioc_subset_Ioi_self)))

private lemma PosLogConcavePDF.hasDerivAt_cdf {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, f y) (f x) x := by
  have heq : (fun z => ∫ y in Iic z, f y) = fun z => (∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..z, f y :=
    funext fun z => by
      rcases le_total 0 z with hz | hz
      · rw [← Iic_union_Ioc_eq_Iic hz, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              hf.integrable.integrableOn hf.integrable.integrableOn, intervalIntegral.integral_of_le hz]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := z) (b := z) (c := 0) le_rfl)
          measurableSet_Ioc hf.integrable.integrableOn hf.integrable.integrableOn
        rw [Iic_union_Ioc_eq_Iic hz] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz]; linarith
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
    (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt).const_add _

private lemma PosLogConcavePDF.hasDerivAt_survival {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Ioi z, f y) (-f x) x := by
  have heq : (fun z => ∫ y in Ioi z, f y) = fun z => 1 - ∫ y in Iic z, f y :=
    funext fun z => by linarith [hf.cdf_add_survival_eq_one z]
  rw [heq]; exact ((hf.hasDerivAt_cdf x).const_sub 1).congr_deriv (by ring)

private lemma PosLogConcavePDF.monotone_cdf_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Monotone (fun x => (∫ y in Iic x, f y) / f x) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  have hshift : ∀ x : ℝ, (∫ y in Iic x, f y) / f x = ∫ t in Ici (0 : ℝ), f (x - t) / f x := fun x => by
    have h1 : ∫ y in Iic x, f y = ∫ t in Ici (0 : ℝ), f (x - t) := by
      have hpre : (fun t : ℝ => x - t) ⁻¹' Iic x = Ici (0 : ℝ) := by ext t; simp
      have hmp : MeasurePreserving (fun t : ℝ => x - t) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hemb : MeasurableEmbedding (fun t : ℝ => x - t) :=
        (Homeomorph.subLeft x).measurableEmbedding
      rw [← hpre, ← hmp.setIntegral_preimage_emb hemb]
    rw [h1, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => by ring
  dsimp only; rw [hshift x₁, hshift x₂]
  have hint : ∀ x : ℝ, IntegrableOn (fun t => f (x - t) / f x) (Ici (0 : ℝ)) volume := fun x => by
    have h1 : Integrable (fun t => f (x - t)) volume := hf.integrable.comp_sub_left x
    exact (h1.div_const (f x)).integrableOn
  refine setIntegral_mono_on (hint x₁) (hint x₂) measurableSet_Ici fun t ht => ?_
  have ht0 : 0 ≤ t := ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [div_self (hf.pos _).ne']
  have hden : 0 < (x₂ - x₁) + t := by linarith
  let α : ℝ := (x₂ - x₁) / ((x₂ - x₁) + t)
  let β : ℝ := t / ((x₂ - x₁) + t)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx) hden.le
  have hβ : 0 ≤ β := div_nonneg ht hden.le
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']
  have hcomb1 : α • (x₁ - t) + β • x₂ = x₁ := by
    simp only [smul_eq_mul, α, β]; field_simp [hden.ne']; ring
  have hcomb2 : β • (x₁ - t) + α • x₂ = x₂ - t := by
    simp only [smul_eq_mul, α, β]; field_simp [hden.ne']; ring
  have hc1 := hf.concave_log.2 (mem_univ (x₁ - t)) (mem_univ x₂) hα hβ hαβ
  have hc2 := hf.concave_log.2 (mem_univ (x₁ - t)) (mem_univ x₂) hβ hα (by linarith)
  rw [hcomb1] at hc1; rw [hcomb2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  have hlog : Real.log (f (x₁ - t)) + Real.log (f x₂) ≤ Real.log (f x₁) + Real.log (f (x₂ - t)) := by
    have hsum : (β + α) * Real.log (f (x₁ - t)) + (α + β) * Real.log (f x₂) ≤
        Real.log (f x₁) + Real.log (f (x₂ - t)) := by linarith
    rw [show β + α = 1 by linarith, hαβ, one_mul, one_mul] at hsum; exact hsum
  have hprod : f (x₁ - t) * f x₂ ≤ f x₁ * f (x₂ - t) := by
    rw [← Real.log_mul (hf.pos _).ne' (hf.pos _).ne', ← Real.log_mul (hf.pos _).ne' (hf.pos _).ne'] at hlog
    exact (Real.log_le_log_iff (mul_pos (hf.pos _) (hf.pos _)) (mul_pos (hf.pos _) (hf.pos _))).mp hlog
  rw [div_le_div_iff₀ (hf.pos x₁) (hf.pos x₂)]
  linarith

private lemma PosLogConcavePDF.monotone_neg_survival_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Monotone (fun x => -((∫ y in Ioi x, f y) / f x)) := by
  -- Apply `monotone_cdf_div` to `g(x) = f(-x)`!
  have hg : PosLogConcavePDF (fun x => f (-x)) :=
    ⟨fun x => hf.pos (-x), hf.integrable.comp_neg,
     by rw [integral_neg_eq_self f]; exact hf.integral_eq_one,
     ⟨convex_univ, fun x _ y _ a b ha hb hab => by
       have := hf.concave_log.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
       have harg : a • (-x) + b • (-y) = -(a • x + b • y) := by simp only [smul_eq_mul]; ring
       rw [harg] at this
       exact this⟩⟩
  have hrel : ∀ x : ℝ, (∫ y in Ioi x, f y) / f x = (∫ y in Iic (-x), f (-y)) / f (-(-x)) := fun x => by
    rw [neg_neg]; congr 1
    have h1 : ∫ y in Ioi x, f y = ∫ y in Iio (-x), f (-y) := by
      have hpre : (fun y : ℝ => -y) ⁻¹' Ioi x = Iio (-x) := by ext y; simp
      have hmp : MeasurePreserving (fun y : ℝ => -y) volume volume := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    rw [h1, integral_Iic_eq_integral_Iio]
  intro x₁ x₂ hx
  dsimp only
  rw [hrel x₁, hrel x₂, neg_le_neg_iff]
  exact hg.monotone_cdf_div (neg_le_neg hx)

/-! ### 2. Right-Derivative Regularity of `PosLogConcavePDF` -/

private lemma PosLogConcavePDF.convex_neg_log {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ConvexOn ℝ univ (fun x => -Real.log (f x)) := hf.concave_log.neg

private lemma PosLogConcavePDF.hasDerivWithinAt_Ioi {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivWithinAt f (f x * (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x)) (Ioi x) x := by
  have hφ := hf.convex_neg_log
  have hhd : HasDerivWithinAt (fun y => -Real.log (f y))
      (derivWithin (fun y => -Real.log (f y)) (Ioi x) x) (Ioi x) x :=
    hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hneg : HasDerivWithinAt (fun y => Real.log (f y))
      (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x) (Ioi x) x :=
    hhd.fun_neg.congr (fun _ _ => (neg_neg _).symm) (neg_neg _).symm
  have hexp := hneg.exp
  have heq : (fun y => Real.exp (Real.log (f y))) = f := funext fun y => Real.exp_log (hf.pos y)
  rw [heq, Real.exp_log (hf.pos x)] at hexp
  exact hexp

private lemma PosLogConcavePDF.rightDeriv_eq {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    derivWithin f (Ioi x) x = -f x * derivWithin (fun y => -Real.log (f y)) (Ioi x) x := by
  have h1 := (hf.hasDerivWithinAt_Ioi x).derivWithin (uniqueDiffWithinAt_Ioi x)
  linarith

private lemma PosLogConcavePDF.antitone_rightDeriv_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Antitone (fun x => derivWithin f (Ioi x) x / f x) := by
  intro a b hab
  dsimp only
  rw [hf.rightDeriv_eq a, hf.rightDeriv_eq b, neg_mul, neg_mul,
      neg_div, neg_div, mul_div_cancel_left₀ _ (hf.pos a).ne', mul_div_cancel_left₀ _ (hf.pos b).ne',
      neg_le_neg_iff]
  exact hf.convex_neg_log.monotoneOn_rightDeriv (by simp) (by simp) hab

private lemma PosLogConcavePDF.not_const_rightDeriv_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ a b : ℝ, a < b ∧ derivWithin f (Ioi b) b / f b < derivWithin f (Ioi a) a / f a := by
  obtain ⟨a, ha_lt, ha_neg⟩ := ((hf.tendsto_zero_atBot.eventually (gt_mem_nhds (hf.pos 0))).and
    (eventually_lt_atBot (0 : ℝ))).exists
  obtain ⟨b, hb_lt, hb_pos⟩ := ((hf.tendsto_zero_atTop.eventually (gt_mem_nhds (hf.pos 0))).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hφ := hf.convex_neg_log
  have ha_rd : derivWithin (fun y => -Real.log (f y)) (Ioi a) a < 0 :=
    (hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial ha_neg).trans_lt (by
      rw [slope_def_field]; exact div_neg_of_neg_of_pos
        (sub_neg.mpr (neg_lt_neg (Real.log_lt_log (hf.pos a) ha_lt))) (sub_pos.mpr ha_neg))
  have hb_rd : 0 < derivWithin (fun y => -Real.log (f y)) (Ioi b) b :=
    (div_pos (sub_pos.mpr (neg_lt_neg (Real.log_lt_log (hf.pos b) hb_lt)))
      (sub_pos.mpr hb_pos)).trans_le ((slope_def_field (fun y => -Real.log (f y)) 0 b ▸
        hφ.slope_le_leftDeriv_of_mem_interior trivial (by simp) hb_pos).trans
      (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp)))
  refine ⟨a, b, ha_neg.trans hb_pos, ?_⟩
  rw [hf.rightDeriv_eq a, hf.rightDeriv_eq b, neg_mul, neg_mul,
      neg_div, neg_div, mul_div_cancel_left₀ _ (hf.pos a).ne', mul_div_cancel_left₀ _ (hf.pos b).ne']
  linarith

private lemma PosLogConcavePDF.exists_mode_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ xStar : ℝ, (∀ x, f x ≤ f xStar) ∧ (∀ x < xStar, 0 ≤ derivWithin f (Ioi x) x) ∧
      (∀ x ≥ xStar, derivWithin f (Ioi x) x ≤ 0) := by
  obtain ⟨R₁, hR₁⟩ := (hf.tendsto_zero_atTop.eventually (Iic_mem_nhds (hf.pos 0))).exists_forall_of_atTop
  obtain ⟨R₂, hR₂⟩ := (hf.tendsto_zero_atBot.eventually (Iic_mem_nhds (hf.pos 0))).exists_forall_of_atBot
  set R : ℝ := max (max R₁ (-R₂)) 1; have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  obtain ⟨xStar, -, hxStar_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hf.continuous.continuousOn
  have hmax : ∀ x : ℝ, f x ≤ f xStar := fun x => by
    have h0 : f 0 ≤ f xStar := hxStar_max ⟨by linarith, hR⟩
    rcases lt_or_ge x (-R) with h1 | h1
    · exact (hR₂ x (by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0
    · exact (lt_or_ge R x).elim (fun h2 => (hR₁ x (by
        linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0)
        fun h2 => hxStar_max ⟨h1, h2⟩
  have hφ := hf.convex_neg_log
  have hright_star : 0 ≤ derivWithin (fun y => -Real.log (f y)) (Ioi xStar) xStar :=
    ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      have hlog_le : -Real.log (f xStar) ≤ -Real.log (f y) := neg_le_neg (Real.log_le_log (hf.pos y) (hmax y))
      exact div_nonneg (sub_nonneg.mpr hlog_le) (sub_nonneg.mpr hy.le))
  refine ⟨xStar, hmax, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hf.rightDeriv_eq x]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hf.pos x).le)
      ((hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial hx).trans (by
        rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg_le_neg
          (Real.log_le_log (hf.pos x) (hmax x)))) (sub_nonneg.mpr hx.le)))
  · rw [hf.rightDeriv_eq x]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf.pos x).le)
      (hright_star.trans (hφ.monotoneOn_rightDeriv (by simp) (by simp) hx))

private lemma PosLogConcavePDF.measurable_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Measurable (fun y => derivWithin f (Ioi y) y) := by
  rw [show (fun y => derivWithin f (Ioi y) y) = fun y => f y * (derivWithin f (Ioi y) y / f y)
    from funext fun y => (mul_div_cancel₀ _ (hf.pos y).ne').symm]
  exact hf.measurable.mul hf.antitone_rightDeriv_div.measurable

private lemma PosLogConcavePDF.integrableOn_rightDeriv_Icc {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (a b : ℝ) : IntegrableOn (fun y => derivWithin f (Ioi y) y) (Icc a b) volume := by
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  obtain ⟨M, hM_pos, hM⟩ := hf.bddAbove; have hanti := hf.antitone_rightDeriv_div
  refine Integrable.of_bound hf.measurable_rightDeriv.aestronglyMeasurable
    (M * max |f' a / f a| |f' b / f b|)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
  rw [Real.norm_eq_abs, show f' y = f y * (f' y / f y) by rw [mul_div_cancel₀ _ (hf.pos y).ne'],
      abs_mul, abs_of_pos (hf.pos y)]
  exact mul_le_mul (hM y) (abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (hanti hy.2)),
      (hanti hy.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩)
    (abs_nonneg _) hM_pos.le

private lemma PosLogConcavePDF.intervalIntegral_rightDeriv_eq_sub {f : ℝ → ℝ}
    (hf : PosLogConcavePDF f) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, derivWithin f (Ioi y) y = f b - f a := by
  have hhd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := fun x _ => by
    have h1 := hf.hasDerivWithinAt_Ioi x
    rwa [show f x * (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x) = derivWithin f (Ioi x) x by
      rw [hf.rightDeriv_eq x]; ring] at h1
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf.continuous.continuousOn hhd
    (hf.integrableOn_rightDeriv_Icc a b |>.mono_set Ioc_subset_Icc_self |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr)

private lemma PosLogConcavePDF.integrable_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Integrable (fun x => derivWithin f (Ioi x) x) volume := by
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  obtain ⟨xStar, _, hleft, hright⟩ := hf.exists_mode_rightDeriv
  refine integrableOn_univ.mp (Iic_union_Ioi (a := xStar) ▸ IntegrableOn.union ?_ ?_)
  · refine integrableOn_Iic_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun a => (hf.integrableOn_rightDeriv_Icc a xStar).mono_set Ioc_subset_Icc_self)
      tendsto_id ((eventually_le_atBot xStar).mono fun a ha => ?_)
    have hae : (fun y => ‖f' y‖) =ᵐ[volume.restrict (Ioc a xStar)] f' := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => Real.norm_of_nonneg (hleft y hy.2)
    rw [intervalIntegral.integral_of_le ha, integral_congr_ae hae,
        ← intervalIntegral.integral_of_le ha, hf.intervalIntegral_rightDeriv_eq_sub ha]
    linarith [hf.pos a]
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun b => (hf.integrableOn_rightDeriv_Icc xStar b).mono_set Ioc_subset_Icc_self)
      tendsto_id ((eventually_ge_atTop xStar).mono fun b hb => ?_)
    rw [intervalIntegral.integral_of_le hb, integral_congr_ae (ae_restrict_of_forall_mem
        measurableSet_Ioc fun y hy => Real.norm_of_nonpos (hright y hy.1.le)), integral_neg,
        ← intervalIntegral.integral_of_le hb, hf.intervalIntegral_rightDeriv_eq_sub hb]
    linarith [hf.pos b]

/-! ### 3. 1D Prékopa-Leindler Inequality & Log-Concave Convolution -/

private lemma prekopa_leindler_1d {F G H : ℝ → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hFc : Continuous F) (hGc : Continuous G) (hHc : Continuous H)
    (hFp : ∀ x, 0 < F x) (hGp : ∀ x, 0 < G x) (hHp : ∀ x, 0 < H x)
    (hFi : Integrable F volume) (hGi : Integrable G volume) (hHi : Integrable H volume)
    (hle : ∀ x y : ℝ, F x ^ (1 - θ) * G y ^ θ ≤ H ((1 - θ) * x + θ * y)) :
    (∫ x, F x) ^ (1 - θ) * (∫ x, G x) ^ θ ≤ ∫ x, H x := by
  have hpos_int : ∀ {P : ℝ → ℝ}, Continuous P → (∀ x, 0 < P x) → Integrable P volume → 0 < ∫ x, P x := by
    intro P hPc hPp hPi
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hPc.continuousOn
    have h1 : P m ≤ ∫ x in Ioc (0 : ℝ) 1, P x := by
      have hc : ∫ _ in Ioc (0 : ℝ) 1, P m = P m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hPi.integrableOn measurableSet_Ioc fun x hx => hm (Ioc_subset_Icc_self hx)
    exact (hPp m).trans_le (h1.trans (setIntegral_le_integral hPi (ae_of_all _ fun x => (hPp x).le)))
  set A := ∫ x, F x; set B := ∫ x, G x
  have hA : 0 < A := hpos_int hFc hFp hFi
  have hB : 0 < B := hpos_int hGc hGp hGi
  -- Build quantile map `q : (0, 1) → ℝ` for any positive continuous integrable `P`
  have hquant : ∀ {P : ℝ → ℝ}, Continuous P → (∀ x, 0 < P x) → Integrable P volume →
      let I := ∫ x, P x
      ∃ u : ℝ → ℝ,
        (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (I / P (u s)) s) ∧
        StrictMonoOn u (Ioo (0 : ℝ) 1) ∧ ContinuousOn u (Ioo (0 : ℝ) 1) := by
    intro P hPc hPp hPi I
    have hI : 0 < I := hpos_int hPc hPp hPi
    let Φ : ℝ → ℝ := fun x => (∫ t in Iic x, P t) / I
    have hΦ_der : ∀ x, HasDerivAt Φ (P x / I) x := fun x => by
      have heq : (fun z => ∫ t in Iic z, P t) = fun z => (∫ t in Iic (0 : ℝ), P t) + ∫ t in (0 : ℝ)..z, P t :=
        funext fun z => by
          rcases le_total 0 z with hz | hz
          · rw [← Iic_union_Ioc_eq_Iic hz, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
                  hPi.integrableOn hPi.integrableOn, intervalIntegral.integral_of_le hz]
          · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := z) (b := z) (c := 0) le_rfl)
              measurableSet_Ioc hPi.integrableOn hPi.integrableOn
            rw [Iic_union_Ioc_eq_Iic hz] at h0
            rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz]; linarith
      have hd : HasDerivAt (fun z => ∫ t in Iic z, P t) (P x) x := by
        rw [heq]
        exact (intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable 0 x)
          (hPc.stronglyMeasurableAtFilter volume (𝓝 x)) hPc.continuousAt).const_add _
      exact hd.div_const I
    have hΦ_sm : StrictMono Φ := strictMono_of_deriv_pos fun x => by
      rw [(hΦ_der x).deriv]; exact div_pos (hPp x) hI
    have hΦ_c : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hΦ_der x).continuousAt
    have hΦ_bot : Tendsto Φ atBot (𝓝 0) := by
      have h0 := tendsto_integral_filter_of_dominated_convergence (F := fun r t => (Iic r).indicator P t)
        (f := fun _ => (0 : ℝ)) (bound := P) (l := atBot)
        (Eventually.of_forall fun _ => (hPi.indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs]; by_cases h : t ∈ Iic r
          · rw [Set.indicator_of_mem h, abs_of_pos (hPp t)]
          · rw [Set.indicator_of_notMem h, abs_zero]; exact (hPp t).le)
        hPi (ae_of_all _ fun t => tendsto_const_nhds.congr' ((eventually_lt_atBot t).mono fun r hr => by
          dsimp only; rw [Set.indicator_of_notMem (show t ∉ Iic r from not_le.mpr hr)]))
      have h0' : Tendsto (fun r => ∫ t in Iic r, P t) atBot (𝓝 0) := by
        simpa [integral_indicator measurableSet_Iic] using h0
      simpa [Φ, zero_div] using h0'.div_const I
    have hΦ_top : Tendsto Φ atTop (𝓝 1) := by
      have h1 := tendsto_integral_filter_of_dominated_convergence (F := fun r t => (Iic r).indicator P t)
        (f := P) (bound := P) (l := atTop)
        (Eventually.of_forall fun _ => (hPi.indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs]; by_cases h : t ∈ Iic r
          · rw [Set.indicator_of_mem h, abs_of_pos (hPp t)]
          · rw [Set.indicator_of_notMem h, abs_zero]; exact (hPp t).le)
        hPi (ae_of_all _ fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun r hr => by
          dsimp only; rw [Set.indicator_of_mem (show t ∈ Iic r from hr)]))
      have h1' : Tendsto (fun r => ∫ t in Iic r, P t) atTop (𝓝 I) := by
        simpa [integral_indicator measurableSet_Iic] using h1
      simpa [Φ, div_self hI.ne'] using h1'.div_const I
    have hΦ_surj : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ x, Φ x = s := fun s hs => by
      obtain ⟨x₁, hx₁⟩ := (hΦ_bot.eventually (gt_mem_nhds hs.1)).exists
      obtain ⟨x₂, hx₂⟩ := (hΦ_top.eventually (lt_mem_nhds hs.2)).exists
      have hle' : x₁ ≤ x₂ := hΦ_sm.le_iff_le.mp (hx₁.le.trans hx₂.le)
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle' hΦ_c.continuousOn ⟨hx₁.le, hx₂.le⟩
      exact ⟨x, hx⟩
    let u : ℝ → ℝ := Function.invFun Φ
    have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 1, Φ (u s) = s := fun s hs =>
      Function.invFun_eq (hΦ_surj s hs)
    have hu_left : ∀ x, u (Φ x) = x := Function.leftInverse_invFun hΦ_sm.injective
    have hu_sm : StrictMonoOn u (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h12 => by
      by_contra h; push Not at h
      have := hΦ_sm.monotone h; rw [hu_eq s₁ hs₁, hu_eq s₂ hs₂] at this; linarith
    have hu_c : ContinuousOn u (Ioo (0 : ℝ) 1) := fun s hs => by
      have hcont_at : ContinuousAt u s := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        let x := u s
        have hx_eq : Φ x = s := hu_eq s hs
        have hlt1 : Φ (x - ε / 2) < s := hx_eq ▸ hΦ_sm (by linarith)
        have hlt2 : s < Φ (x + ε / 2) := hx_eq ▸ hΦ_sm (by linarith)
        let δ := min (min (s - Φ (x - ε / 2)) (Φ (x + ε / 2) - s)) (min s (1 - s))
        have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)) (lt_min hs.1 (sub_pos.mpr hs.2))
        refine ⟨δ, hδ, fun t ht => ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
          have habs := abs_lt.mp ht
          have h1 : δ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
          have h2 : δ ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hlo : Φ (x - ε / 2) < t := by
          have := (abs_lt.mp ht).1
          have h1 : δ ≤ s - Φ (x - ε / 2) := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hhi : t < Φ (x + ε / 2) := by
          have := (abs_lt.mp ht).2
          have h2 : δ ≤ Φ (x + ε / 2) - s := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have hu_lo : x - ε / 2 < u t := hΦ_sm.lt_iff_lt.mp (by rw [hu_eq t ht_mem]; exact hlo)
        have hu_hi : u t < x + ε / 2 := hΦ_sm.lt_iff_lt.mp (by rw [hu_eq t ht_mem]; exact hhi)
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      exact hcont_at.continuousWithinAt
    refine ⟨u, fun s hs => ?_, hu_sm, hu_c⟩
    have hder_u : HasDerivAt u (P (u s) / I)⁻¹ s :=
      (hΦ_der (u s)).of_local_left_inverse (hu_c.continuousAt (isOpen_Ioo.mem_nhds hs))
        (div_ne_zero (hPp _).ne' hI.ne')
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun t ht => hu_eq t ht)
    simpa [inv_div] using hder_u
  obtain ⟨u, hu_der, hu_sm, hu_c⟩ := hquant hFc hFp hFi
  obtain ⟨v, hv_der, hv_sm, hv_c⟩ := hquant hGc hGp hGi
  let w : ℝ → ℝ := fun s => (1 - θ) * u s + θ * v s
  let w' : ℝ → ℝ := fun s => (1 - θ) * (A / F (u s)) + θ * (B / G (v s))
  have hw_der : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' s) s := fun s hs =>
    ((hu_der s hs).const_mul (1 - θ)).add ((hv_der s hs).const_mul θ)
  have hw'_c : ContinuousOn w' (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_const.div (hFc.comp_continuousOn hu_c) fun s _ => (hFp _).ne')).add
      (continuousOn_const.mul (continuousOn_const.div (hGc.comp_continuousOn hv_c) fun s _ => (hGp _).ne'))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1, A ^ (1 - θ) * B ^ θ ≤ H (w s) * w' s := fun s hs => by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
      (div_nonneg hA.le (hFp (u s)).le) (div_nonneg hB.le (hGp (v s)).le) (sub_add_cancel 1 θ)
    rw [Real.div_rpow hA.le (hFp _).le, Real.div_rpow hB.le (hGp _).le] at hamgm
    have hmul : A ^ (1 - θ) * B ^ θ / (F (u s) ^ (1 - θ) * G (v s) ^ θ) ≤ w' s := by
      simpa [div_mul_div_comm, w'] using hamgm
    have hden_pos : 0 < F (u s) ^ (1 - θ) * G (v s) ^ θ :=
      mul_pos (Real.rpow_pos_of_pos (hFp _) _) (Real.rpow_pos_of_pos (hGp _) _)
    have hw'_nn : 0 ≤ w' s := add_nonneg (mul_nonneg h1θ.le (div_nonneg hA.le (hFp _).le))
      (mul_nonneg hθ0.le (div_nonneg hB.le (hGp _).le))
    calc A ^ (1 - θ) * B ^ θ ≤ (F (u s) ^ (1 - θ) * G (v s) ^ θ) * w' s :=
          (div_le_iff₀ hden_pos).mp hmul |> fun h => by linarith
      _ ≤ H (w s) * w' s :=
          mul_le_mul_of_nonneg_right (hle (u s) (v s)) hw'_nn
  have heps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ) ≤ ∫ x, H x := fun ε hε => by
    have hsub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨hε.1.trans_le hs.1, hs.2.trans_lt (by linarith [hε.1])⟩
    have hcov : ∫ x in w ε..w (1 - ε), H x = ∫ s in ε..(1 - ε), H (w s) * w' s := by
      have h1 := intervalIntegral.integral_comp_mul_deriv' (f := w) (f' := w') (g := H)
        (a := ε) (b := 1 - ε)
        (fun s hs => hw_der s (hsub (by rwa [uIcc_of_le (by linarith [hε.2])] at hs)))
        (hw'_c.mono (by rw [uIcc_of_le (by linarith [hε.2])]; exact hsub))
        hHc.continuousOn
      simpa [mul_comm] using h1.symm
    have hle_int : (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ) ≤ ∫ s in ε..(1 - ε), H (w s) * w' s := by
      have hcont_prod : ContinuousOn (fun s => H (w s) * w' s) (Icc ε (1 - ε)) :=
        ((hHc.comp_continuousOn ((hu_c.const_mul (1 - θ)).add (hv_c.const_mul θ))).mul hw'_c).mono hsub
      have hmono := intervalIntegral.integral_mono_on (a := ε) (b := 1 - ε) (by linarith [hε.2])
        (intervalIntegrable_const (μ := volume)) (hcont_prod.intervalIntegrable_of_Icc (by linarith [hε.2]))
        fun s hs => hpoint s (hsub hs)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hw_le : w ε ≤ w (1 - ε) := by
      have h1 : u ε < u (1 - ε) := hu_sm (hsub ⟨le_rfl, by linarith [hε.2]⟩)
        (hsub ⟨by linarith [hε.2], le_rfl⟩) (by linarith [hε.2])
      have h2 : v ε < v (1 - ε) := hv_sm (hsub ⟨le_rfl, by linarith [hε.2]⟩)
        (hsub ⟨by linarith [hε.2], le_rfl⟩) (by linarith [hε.2])
      dsimp only [w]; nlinarith
    have hle_full : ∫ x in w ε..w (1 - ε), H x ≤ ∫ x, H x := by
      rw [intervalIntegral.integral_of_le hw_le]
      exact setIntegral_le_integral hHi (ae_of_all _ fun x => (hHp x).le)
    linarith
  have hlim : Tendsto (fun ε : ℝ => (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ)) (𝓝[>] 0)
      (𝓝 (A ^ (1 - θ) * B ^ θ)) := by
    have h0 : Tendsto (fun ε : ℝ => (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ)) (𝓝[>] 0)
        (𝓝 ((1 - 2 * (0 : ℝ)) * (A ^ (1 - θ) * B ^ θ))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds))).mul_const (A ^ (1 - θ) * B ^ θ)
    simpa using h0
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) heps)

private noncomputable def pdfConv (f g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ y, f (z - y) * g y

private noncomputable def scaledPDF (c : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := |c|⁻¹ * f (y / c)

private lemma integrable_conv_sub_prod {p q : ℝ → ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    Integrable (Function.uncurry fun w y : ℝ => p (w - y) * q y) (volume.prod volume) := by
  have hmeas : Measurable (Function.uncurry fun w y : ℝ => p (w - y) * q y) :=
    (hp_meas.comp (measurable_fst.sub measurable_snd)).mul (hq_meas.comp measurable_snd)
  have hinner : ∀ y : ℝ, ∫⁻ w, ‖p (w - y) * q y‖ₑ = (∫⁻ u, ‖p u‖ₑ) * ‖q y‖ₑ := fun y => by
    have hmp : Measurable fun w => ‖p (w - y)‖ₑ := (hp_meas.comp (measurable_sub_const y)).enorm
    simp_rw [enorm_mul]
    rw [lintegral_mul_const _ hmp, lintegral_sub_right_eq_self (fun u => ‖p u‖ₑ) y]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas.enorm.aemeasurable]
  simp_rw [Function.uncurry, hinner, lintegral_const_mul _ hq_meas.enorm]
  exact ENNReal.mul_lt_top hp_int.2 hq_int.2

private lemma integrable_conv_slice {p q : ℝ → ℝ} {M : ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hq_int : Integrable q volume) (hp_bd : ∀ x, |p x| ≤ M) (w : ℝ) :
    Integrable (fun y => p (w - y) * q y) volume :=
  (hq_int.norm.const_mul M).mono'
    ((hp_meas.comp (measurable_const.sub measurable_id)).mul hq_meas).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp_bd _) (abs_nonneg _))

private lemma continuous_conv_of_integrable_bounded {k h : ℝ → ℝ} {M : ℝ}
    (hk_int : Integrable k volume) (hh_cont : Continuous h) (hh_bd : ∀ x, |h x| ≤ M) :
    Continuous fun w => ∫ y, k y * h (w - y) :=
  continuous_of_dominated (F := fun w y => k y * h (w - y))
    (fun _ => hk_int.aestronglyMeasurable.mul
      (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh_bd _) (abs_nonneg _))
    (hk_int.norm.const_mul M)
    (ae_of_all _ fun y => (hh_cont.comp (continuous_sub_right y)).const_mul (k y))

private lemma posLogConcavePDF_scaledPDF {f : ℝ → ℝ} (hf : PosLogConcavePDF f) {c : ℝ} (hc : c ≠ 0) :
    PosLogConcavePDF (scaledPDF c f) := by
  have hc_pos : 0 < |c|⁻¹ := inv_pos.mpr (abs_pos.mpr hc)
  refine ⟨fun y => mul_pos hc_pos (hf.pos _), (hf.integrable.comp_div hc).const_mul |c|⁻¹, ?_, ?_⟩
  · simp_rw [scaledPDF, integral_const_mul, Measure.integral_comp_div f c, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hc).ne', one_mul, hf.integral_eq_one]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [scaledPDF, smul_eq_mul, Real.log_mul hc_pos.ne' (hf.pos _).ne']
    have h1 := hf.concave_log.2 (mem_univ (x / c)) (mem_univ (y / c)) ha hb hab
    simp only [smul_eq_mul] at h1
    rw [show (a * x + b * y) / c = a * (x / c) + b * (y / c) by ring]
    have hconst : a * Real.log |c|⁻¹ + b * Real.log |c|⁻¹ = Real.log |c|⁻¹ := by
      rw [← add_mul, hab, one_mul]
    linarith

private lemma posLogConcavePDF_pdfConv {f g : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hg : PosLogConcavePDF g) : PosLogConcavePDF (pdfConv f g) := by
  obtain ⟨Mf, _, hMf⟩ := hf.bddAbove
  have hMf' : ∀ x, |f x| ≤ Mf := fun x => by rw [abs_of_pos (hf.pos x)]; exact hMf x
  have hprod := integrable_conv_sub_prod hf.measurable hg.measurable hf.integrable hg.integrable
  have hpos : ∀ z, 0 < pdfConv f g z := fun z => by
    have hint := integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z
    have hc : Continuous (fun y => f (z - y) * g y) :=
      (hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
    have h1 : f (z - m) * g m ≤ ∫ y in Ioc (0 : ℝ) 1, f (z - y) * g y := by
      have hconst : ∫ _ in Ioc (0 : ℝ) 1, f (z - m) * g m = f (z - m) * g m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
    exact (mul_pos (hf.pos _) (hg.pos _)).trans_le
      (h1.trans (setIntegral_le_integral hint (ae_of_all _ fun y => mul_nonneg (hf.nonneg _) (hg.nonneg _))))
  have hone : ∫ z, pdfConv f g z = 1 := by
    simp_rw [pdfConv]; rw [integral_integral_swap hprod]
    simp_rw [integral_mul_const, integral_sub_right_eq_self f, hf.integral_eq_one, one_mul]
    exact hg.integral_eq_one
  refine ⟨hpos, hprod.integral_prod_left, hone, ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  have ha_eq : a = 1 - b := by linarith
  have hb_lt1 : b < 1 := by linarith
  have hpl := prekopa_leindler_1d hb_pos hb_lt1
    (F := fun y => f (z₁ - y) * g y) (G := fun y => f (z₂ - y) * g y)
    (H := fun y => f ((a * z₁ + b * z₂) - y) * g y)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z₁)
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z₂)
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' (a * z₁ + b * z₂))
    (fun x y => by
      rw [← ha_eq]
      have hf_c := hf.concave_log.2 (mem_univ (z₁ - x)) (mem_univ (z₂ - y)) ha hb hab
      have hg_c := hg.concave_log.2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hf_c hg_c
      have harg : a * (z₁ - x) + b * (z₂ - y) = (a * z₁ + b * z₂) - (a * x + b * y) := by ring
      rw [harg] at hf_c
      have hlog : a * Real.log (f (z₁ - x) * g x) + b * Real.log (f (z₂ - y) * g y) ≤
          Real.log (f ((a * z₁ + b * z₂) - (a * x + b * y)) * g (a * x + b * y)) := by
        rw [Real.log_mul (hf.pos _).ne' (hg.pos _).ne', Real.log_mul (hf.pos _).ne' (hg.pos _).ne',
            Real.log_mul (hf.pos _).ne' (hg.pos _).ne']
        linarith
      have he := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (mul_pos (hf.pos _) (hg.pos _)), Real.exp_add,
          mul_comm a, mul_comm b,
          ← Real.rpow_def_of_pos (mul_pos (hf.pos _) (hg.pos _)),
          ← Real.rpow_def_of_pos (mul_pos (hf.pos _) (hg.pos _))] at he
      exact he)
  rw [← ha_eq] at hpl
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hpos z₁) a) (Real.rpow_pos_of_pos (hpos z₂) b)) hpl
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos z₁) a).ne' (Real.rpow_pos_of_pos (hpos z₂) b).ne',
      Real.log_rpow (hpos z₁), Real.log_rpow (hpos z₂)] at hlog
  simpa [smul_eq_mul, pdfConv, mul_comm] using hlog

/-! ### 4. `C¹` Regularity of Convolutions and Efron's Theorem -/

private lemma hasDerivAt_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M)
    (hh_int : Integrable h volume) (z : ℝ) :
    HasDerivAt (fun w => ∫ y, f (w - y) * h y)
      (∫ y, derivWithin f (Ioi y) y * h (z - y)) z := by
  obtain ⟨M_h, hM_h⟩ := hh_bdd; obtain ⟨M_f, _, hM_f0⟩ := hf.bddAbove
  have hM_f : ∀ x, |f x| ≤ M_f := fun x => by rw [abs_of_pos (hf.pos x)]; exact hM_f0 x
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  have hf'_int := hf.integrable_rightDeriv
  set F : ℝ → ℝ := fun w => ∫ y, f (w - y) * h y; set G : ℝ → ℝ := fun w => ∫ y, f' y * h (w - y)
  have hG_cont := continuous_conv_of_integrable_bounded hf'_int hh_cont hM_h
  have hprod := integrable_conv_sub_prod hf.measurable_rightDeriv hh_cont.measurable hf'_int hh_int
  have hG_eq (w) : G w = ∫ y, f' (w - y) * h y := by
    simpa only [G, sub_sub_cancel] using (integral_sub_left_eq_self (fun u => f' u * h (w - u)) volume w).symm
  have hftc (a b : ℝ) (hab : a ≤ b) : ∫ w in a..b, G w = F b - F a := by
    rw [intervalIntegral.integral_of_le hab,
        show ∫ w in Ioc a b, G w = ∫ w in Ioc a b, ∫ y, f' (w - y) * h y from by simp_rw [hG_eq],
        integral_integral_swap (hprod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)),
        integral_congr_ae (ae_of_all _ fun y => show _ = f (b - y) * h y - f (a - y) * h y by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hab,
              intervalIntegral.integral_comp_sub_right f' y,
              hf.intervalIntegral_rightDeriv_eq_sub (sub_le_sub_right hab y), sub_mul])]
    exact integral_sub (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f b)
      (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f a)
  rw [show F = fun w => F 0 + ∫ t in (0 : ℝ)..w, G t from funext fun w => (le_total 0 w).elim
    (fun hw => by rw [hftc 0 w hw]; ring)
    (fun hw => by rw [intervalIntegral.integral_symm, hftc w 0 hw]; ring)]
  exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 z)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hG_cont.continuousAt).const_add (F 0)

private lemma contDiff_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M)
    (hh_int : Integrable h volume) :
    ContDiff ℝ 1 (fun z => ∫ y, f (z - y) * h y) := by
  have hd := hasDerivAt_conv_of_continuous_bounded hf hh_cont hh_bdd hh_int
  obtain ⟨_, hM_h⟩ := hh_bdd
  refine contDiff_one_iff_deriv.mpr ⟨fun z => (hd z).differentiableAt, ?_⟩
  simpa only [show deriv (fun w => ∫ y, f (w - y) * h y) =
      fun z => ∫ y, derivWithin f (Ioi y) y * h (z - y) from funext fun z => (hd z).deriv]
    using continuous_conv_of_integrable_bounded hf.integrable_rightDeriv hh_cont hM_h

private lemma contDiff_pdfConv {f g : ℝ → ℝ} (hf : PosLogConcavePDF f) (hg : PosLogConcavePDF g) :
    ContDiff ℝ 1 (pdfConv f g) := by
  obtain ⟨Mg, _, hMg⟩ := hg.bddAbove
  exact contDiff_conv_of_continuous_bounded hf hg.continuous
    ⟨Mg, fun x => by rw [abs_of_pos (hg.pos x)]; exact hMg x⟩ hg.integrable

private noncomputable def condMeanConvPDF (fU fV : ℝ → ℝ) (w : ℝ) : ℝ :=
  (∫ v, (w - v) * fU (w - v) * fV v) / (∫ v, fU (w - v) * fV v)

private lemma condMeanConvPDF_num_eq (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, (w - v) * fU (w - v) * fV v) = ∫ u, fV (w - u) * (u * fU u) := by
  have h := integral_sub_left_eq_self (fun u => fV (w - u) * (u * fU u)) volume w
  rwa [show (fun x => fV (w - (w - x)) * ((w - x) * fU (w - x))) =
    fun v => (w - v) * fU (w - v) * fV v from funext fun x => by rw [sub_sub_cancel]; ring] at h

private lemma condMeanConvPDF_den_eq_symm (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, fU (w - v) * fV v) = ∫ v, fV (w - v) * fU v := by
  have h := integral_sub_left_eq_self (fun u => fV (w - u) * fU u) volume w
  rwa [show (fun x => fV (w - (w - x)) * fU (w - x)) = fun v => fU (w - v) * fV v from
    funext fun x => by rw [sub_sub_cancel, mul_comm]] at h

private lemma contDiff_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) : ContDiff ℝ 1 (condMeanConvPDF fU fV) := by
  obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have h1 : Integrable (fun u => u * fU u) volume := by simpa only [pow_one] using hfU.integrable_pow_mul 1
  have hnum : ContDiff ℝ 1 (fun w => ∫ u, fV (w - u) * (u * fU u)) :=
    contDiff_conv_of_continuous_bounded hfV (continuous_id.mul hfU.continuous) ⟨MU1, hMU1⟩ h1
  have hconv := posLogConcavePDF_pdfConv hfU hfV
  rw [show condMeanConvPDF fU fV = fun w => (∫ u, fV (w - u) * (u * fU u)) / pdfConv fU fV w from
    funext fun w => by rw [condMeanConvPDF, condMeanConvPDF_num_eq, pdfConv]]
  exact hnum.div (contDiff_pdfConv hfU hfV) fun w => (hconv.pos w).ne'

private lemma condMeanConvPDF_add_symm {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) :
    condMeanConvPDF fU fV w + condMeanConvPDF fV fU w = w := by
  obtain ⟨MU, _, hMU0⟩ := hfU.bddAbove; obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have hMU : ∀ x, |fU x| ≤ MU := fun x => by rw [abs_of_pos (hfU.pos x)]; exact hMU0 x
  have hint1 : Integrable (fun v => (w - v) * fU (w - v) * fV v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ => by dsimp only [Pi.mul_apply, id_eq])
  have hint2 : Integrable (fun v => v * (fU (w - v) * fV v)) volume :=
    (((integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w).const_mul
      w).sub hint1).congr (ae_of_all _ fun _ => by simp only [Pi.sub_apply]; ring)
  have hsymm : (∫ u, (w - u) * fV (w - u) * fU u) = ∫ v, v * (fU (w - v) * fV v) := by
    have h := integral_sub_left_eq_self (fun v => v * (fU (w - v) * fV v)) volume w
    rwa [show (fun x => (w - x) * (fU (w - (w - x)) * fV (w - x))) = fun u => (w - u) * fV (w - u) *
      fU u from funext fun x => by rw [sub_sub_cancel]; ring] at h
  have hconv := posLogConcavePDF_pdfConv hfU hfV
  rw [condMeanConvPDF, condMeanConvPDF, condMeanConvPDF_den_eq_symm fV fU w, hsymm,
      ← add_div, ← integral_add hint1 hint2, show (fun v => (w - v) * fU (w - v) * fV v +
        v * (fU (w - v) * fV v)) = fun v => w * (fU (w - v) * fV v) from funext fun _ => by ring,
      integral_const_mul, mul_div_cancel_right₀ _ (by simpa only [pdfConv] using (hconv.pos w).ne')]

private lemma deriv_pos_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) : 0 < deriv (condMeanConvPDF fU fV) w := by
  set rV : ℝ → ℝ := fun v => derivWithin fV (Ioi v) v / fV v
  set p : ℝ → ℝ := fun v => fU (w - v) * fV v
  have hp_pos (v) : 0 < p v := mul_pos (hfU.pos _) (hfV.pos _)
  have hp_cont : Continuous p := (hfU.continuous.comp (continuous_const.sub continuous_id)).mul hfV.continuous
  obtain ⟨MU, _, hMU0⟩ := hfU.bddAbove; obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have hMU : ∀ x, |fU x| ≤ MU := fun x => by rw [abs_of_pos (hfU.pos x)]; exact hMU0 x
  have hfV'_int := hfV.integrable_rightDeriv
  have hU1_int : Integrable (fun u => u * fU u) volume := by simpa only [pow_one] using hfU.integrable_pow_mul 1
  have hr (v) : rV v * fV v = derivWithin fV (Ioi v) v := div_mul_cancel₀ _ (hfV.pos v).ne'
  have hN_deriv : HasDerivAt (fun z => ∫ v, (z - v) * fU (z - v) * fV v)
      (∫ v, (w - v) * rV v * p v) w := by
    simp_rw [condMeanConvPDF_num_eq fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV (continuous_id.mul hfU.continuous)
      ⟨MU1, hMU1⟩ hU1_int w).congr_deriv (integral_congr_ae (ae_of_all _ fun v => by
        dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring))
  have hD_deriv : HasDerivAt (fun z => ∫ v, fU (z - v) * fV v) (∫ v, rV v * p v) w := by
    simp_rw [condMeanConvPDF_den_eq_symm fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV hfU.continuous ⟨MU, hMU⟩ hfU.integrable w).congr_deriv
      (integral_congr_ae (ae_of_all _ fun v => by dsimp only [p]; rw [← hr v]; ring))
  have hD_pos : 0 < ∫ v, p v := by
    simpa only [pdfConv, p] using (posLogConcavePDF_pdfConv hfU hfV).pos w
  have hquot := hN_deriv.fun_div hD_deriv hD_pos.ne'
  change HasDerivAt (condMeanConvPDF fU fV) _ w at hquot
  refine hquot.deriv ▸ div_pos ?_ (sq_pos_of_pos hD_pos)
  have hint_p := integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w
  have hint_wp : Integrable (fun v => (w - v) * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ => by dsimp only [p, Pi.mul_apply, id_eq]; ring)
  have hint_rp : Integrable (fun v => rV v * p v) volume := (integrable_conv_slice hfU.measurable
    hfV.measurable_rightDeriv hfV'_int hMU w).congr (ae_of_all _ fun v => by dsimp only [p]; rw [← hr v]; ring)
  have hint_wrp : Integrable (fun v => (w - v) * rV v * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable_rightDeriv
      hfV'_int hMU1 w).congr (ae_of_all _ fun v => by dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring)
  set μ2 : Measure (ℝ × ℝ) := volume.prod volume
  set F : ℝ × ℝ → ℝ := fun z =>
    ((w - z.1) * rV z.1 * p z.1) * p z.2 - ((w - z.1) * p z.1) * (rV z.2 * p z.2)
  set Φ : ℝ × ℝ → ℝ := fun z => (z.2 - z.1) * (rV z.1 - rV z.2) * p z.1 * p z.2
  have hF_int : Integrable F μ2 := (hint_wrp.mul_prod hint_p).sub (hint_wp.mul_prod hint_rp)
  have hF_swap : Integrable (F ∘ Prod.swap) μ2 := ((Measure.measurePreserving_swap (μ := volume)
    (ν := volume)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hF_int
  have hΦ_eq : Φ = F + F ∘ Prod.swap := funext fun z => by
    dsimp only [Φ, F, Pi.add_apply, Function.comp_apply, Prod.swap]; ring
  have hΦ_int : Integrable Φ μ2 := hΦ_eq ▸ hF_int.add hF_swap
  have hnum_eq : (∫ v, (w - v) * rV v * p v) * (∫ v, p v) -
      (∫ v, (w - v) * p v) * (∫ v, rV v * p v) = (1 / 2 : ℝ) * ∫ z, Φ z ∂μ2 := by
    have hswap := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding F
    have hsum := (integral_congr_ae (ae_of_all _ fun z => congrFun hΦ_eq z)).trans
      (integral_add hF_int hF_swap)
    rw [← integral_prod_mul (fun v => (w - v) * rV v * p v) p,
        ← integral_prod_mul (fun v => (w - v) * p v) (fun v => rV v * p v),
        ← integral_sub (hint_wrp.mul_prod hint_p) (hint_wp.mul_prod hint_rp)]
    dsimp only [Function.comp_apply] at hsum hswap; linarith
  rw [show (∫ v, (w - v) * fU (w - v) * fV v) = ∫ v, (w - v) * p v from
      integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _), hnum_eq]
  refine mul_pos (by norm_num) ?_
  have hanti := hfV.antitone_rightDeriv_div
  have hΦ_nn : ∀ z : ℝ × ℝ, 0 ≤ Φ z := fun z => mul_nonneg (mul_nonneg ((le_total z.1 z.2).elim
    (fun h => mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hanti h))) (fun h =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hanti h))))
    (hp_pos z.1).le) (hp_pos z.2).le
  obtain ⟨a, b, hab, hrab⟩ := hfV.not_const_rightDeriv_div
  obtain ⟨m₁, _, hm₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (sub_one_lt a).le) hp_cont.continuousOn
  obtain ⟨m₂, _, hm₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (lt_add_one b).le) hp_cont.continuousOn
  set S : Set (ℝ × ℝ) := Ioc (a - 1) a ×ˢ Ioc b (b + 1)
  have hμS : μ2 S = 1 := by simp [S, μ2, Measure.prod_prod]
  refine ((show 0 < ∫ _ in S, (b - a) * (rV a - rV b) * (p m₁ * p m₂) ∂μ2 by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hμS]
      exact mul_pos (by simp) (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hrab))
        (mul_pos (hp_pos m₁) (hp_pos m₂)))).trans_le
    (setIntegral_mono_on (integrableOn_const (hs := by simp [hμS])) hΦ_int.integrableOn
      (measurableSet_Ioc.prod measurableSet_Ioc) fun z ⟨hz1, hz2⟩ => ?_)).trans_le
    (setIntegral_le_integral hΦ_int (ae_of_all _ hΦ_nn))
  have h12 : (b - a) * (rV a - rV b) ≤ (z.2 - z.1) * (rV z.1 - rV z.2) := mul_le_mul
    (by linarith [hz1.2, hz2.1]) (by linarith [hanti hz1.2, hanti hz2.1.le])
    (sub_nonneg.mpr hrab.le) (by linarith [hz1.2, hz2.1, hab])
  exact (mul_le_mul h12 (mul_le_mul (hm₁ (Ioc_subset_Icc_self hz1)) (hm₂
    (Ioc_subset_Icc_self hz2)) (hp_pos m₂).le (hp_pos z.1).le) (mul_nonneg (hp_pos m₁).le
    (hp_pos m₂).le) (mul_nonneg (by linarith [hz1.2, hz2.1, hab])
    (by linarith [hanti hz1.2, hanti hz2.1.le, hrab]))).trans_eq (by dsimp only [Φ]; ring)

private lemma deriv_lt_one_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) : deriv (condMeanConvPDF fU fV) w < 1 := by
  have h1 := (((contDiff_condMeanConvPDF hfU hfV).differentiable one_ne_zero w).hasDerivAt.add
    ((contDiff_condMeanConvPDF hfV hfU).differentiable one_ne_zero w).hasDerivAt).deriv
  rw [show (condMeanConvPDF fU fV + condMeanConvPDF fV fU) = id from
    funext fun z => condMeanConvPDF_add_symm hfU hfV z, deriv_id] at h1
  linarith [deriv_pos_condMeanConvPDF hfV hfU w]

/-! ### 5. Bridge to `LiqProvision.Oligopoly` (`dens M` and `condMean M`) -/

private lemma dens_eq_pdfConv {M : Params} (hγc : 0 < M.γc) :
    dens M = pdfConv M.fS (scaledPDF (-M.γc) M.fM) := by
  funext y; unfold dens kernel pdfConv scaledPDF
  have h1 := integral_sub_left_eq_self (fun s => M.fS s * (M.fM ((s - y) / M.γc) / M.γc)) volume y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [abs_neg, abs_of_pos hγc, show (y - v - y) / M.γc = v / -M.γc by ring]; ring

private lemma condMean_eq_condMeanConvPDF {M : Params} (hγc : 0 < M.γc) :
    condMean M = condMeanConvPDF M.fS (scaledPDF (-M.γc) M.fM) := by
  funext y; unfold condMean kernel condMeanConvPDF scaledPDF
  rw [show dens M y = ∫ v, M.fS (y - v) * (|-M.γc|⁻¹ * M.fM (v / -M.γc)) from
    congrFun (dens_eq_pdfConv hγc) y]
  congr 1
  have h1 := integral_sub_left_eq_self (fun s => s * (M.fS s * (M.fM ((s - y) / M.γc) / M.γc))) volume y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [abs_neg, abs_of_pos hγc, show (y - v - y) / M.γc = v / -M.γc by ring]; ring

/-! ### 1. Elementary 1D Gronwall ODE Comparison (Forward & Backward) -/

/-- Forward 1D Lipschitz ODE comparison on `[a, b]`: if `u'(t) - v'(t) ≤ L * (u t - v t)` whenever
`u t > v t` (more simply, `u' t ≤ F (t, u t)`, `F (t, v t) ≤ v' t`, and `F` is `L`-Lipschitz in `z`),
and `u a ≤ v a`, then `u t ≤ v t` for all `t ∈ [a, b]`. -/
lemma ode_comparison_le_of_le {a b L : ℝ} (_hL : 0 ≤ L) {u v : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc a b)) (hv_c : ContinuousOn v (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (deriv u t) t)
    (hv_d : ∀ t ∈ Ioo a b, HasDerivAt v (deriv v t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ z₁ z₂, |F (t, z₁) - F (t, z₂)| ≤ L * |z₁ - z₂|)
    (hu_le : ∀ t ∈ Ioo a b, deriv u t ≤ F (t, u t))
    (hv_ge : ∀ t ∈ Ioo a b, F (t, v t) ≤ deriv v t)
    (_hab : a ≤ b) (hinit : u a ≤ v a) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  by_contra hgt; push Not at hgt
  -- Consider `g s = exp (-L * s) * (u s - v s)`; on the maximal open interval `(t₀, t]` where `u > v`, `g' ≤ 0`!
  let S : Set ℝ := {s ∈ Icc a t | u s ≤ v s}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hinit⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  let t₀ := sSup S
  have hS_cl : IsClosed S := by
    have hsub_c : ContinuousOn (fun s => u s - v s) (Icc a t) :=
      (hu_c.mono (Icc_subset_Icc le_rfl ht.2)).sub (hv_c.mono (Icc_subset_Icc le_rfl ht.2))
    have hpre := hsub_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    have heq : S = Icc a t ∩ (fun s => u s - v s) ⁻¹' Iic 0 := by
      ext s; simp [S]
    rwa [heq]
  have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq => by
    have := ht₀_mem.2; rw [heq] at this; linarith
  have hpos_on : ∀ s ∈ Ioo t₀ t, v s < u s := fun s hs => by
    by_contra hle; push Not at hle
    have hmem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩
    exact (le_csSup hS_bdd hmem).not_gt hs.1
  let g : ℝ → ℝ := fun s => Real.exp (-L * s) * (u s - v s)
  have hg_c : ContinuousOn g (Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu_c.mono (Icc_subset_Icc ht₀_mem.1.1 ht.2)).sub (hv_c.mono (Icc_subset_Icc ht₀_mem.1.1 ht.2)))
  have hg_d : ∀ s ∈ Ioo t₀ t, HasDerivAt g (Real.exp (-L * s) * ((deriv u s - deriv v s) - L * (u s - v s))) s :=
    fun s hs => by
      have hs_ab : s ∈ Ioo a b := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      have he : HasDerivAt (fun x => Real.exp (-L * x)) (Real.exp (-L * s) * (-L)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-L)).exp
      have hd := he.mul ((hu_d s hs_ab).sub (hv_d s hs_ab))
      exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg_nonpos : ∀ s ∈ Ioo t₀ t, deriv g s ≤ 0 := fun s hs => by
    have hs_ab : s ∈ Ioo a b := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    rw [(hg_d s hs).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hdiff_pos : 0 < u s - v s := sub_pos.mpr (hpos_on s hs)
    have hlip := hF_lip s hs_ab (u s) (v s)
    rw [abs_of_pos hdiff_pos] at hlip
    have h1 := (abs_le.mp hlip).2
    linarith [hu_le s hs_ab, hv_ge s hs_ab]
  have hanti : AntitoneOn g (Icc t₀ t) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hg_c
    (fun s hs => by rw [interior_Icc] at hs; exact (hg_d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Icc] at hs; exact hg_nonpos s hs)
  have hle_g : g t ≤ g t₀ := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  have hg_t0 : g t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ht₀_mem.2)
  have hg_t : 0 < g t := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt)
  linarith

/-- Backward 1D Lipschitz ODE comparison on `[a, b]`: if `u'(t) ≥ F (t, u t)`, `F (t, v t) ≥ v'(t)`,
`F` is `L`-Lipschitz in `z`, and `u b ≤ v b`, then `u t ≤ v t` for all `t ∈ [a, b]`. -/
lemma ode_comparison_ge_of_backward {a b L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc a b)) (hv_c : ContinuousOn v (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (deriv u t) t)
    (hv_d : ∀ t ∈ Ioo a b, HasDerivAt v (deriv v t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ z₁ z₂, |F (t, z₁) - F (t, z₂)| ≤ L * |z₁ - z₂|)
    (hu_ge : ∀ t ∈ Ioo a b, F (t, u t) ≤ deriv u t)
    (hv_le : ∀ t ∈ Ioo a b, deriv v t ≤ F (t, v t))
    (hab : a ≤ b) (hterm : u b ≤ v b) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  -- Reverse time `s = -t` on `[-b, -a]`!
  let uR : ℝ → ℝ := fun s => u (-s)
  let vR : ℝ → ℝ := fun s => v (-s)
  let FR : ℝ × ℝ → ℝ := fun p => -F (-p.1, p.2)
  have huR_c : ContinuousOn uR (Icc (-b) (-a)) :=
    hu_c.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hvR_c : ContinuousOn vR (Icc (-b) (-a)) :=
    hv_c.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have huR_hd : ∀ s ∈ Ioo (-b) (-a), HasDerivAt uR (-deriv u (-s)) s := fun s hs => by
    have h1 := (hu_d (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
    exact h1.congr_deriv (by ring)
  have hvR_hd : ∀ s ∈ Ioo (-b) (-a), HasDerivAt vR (-deriv v (-s)) s := fun s hs => by
    have h1 := (hv_d (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
    exact h1.congr_deriv (by ring)
  have hcomp := ode_comparison_le_of_le (a := -b) (b := -a) (u := uR) (v := vR) (F := FR) hL
    huR_c hvR_c
    (fun s hs => by rw [(huR_hd s hs).deriv]; exact huR_hd s hs)
    (fun s hs => by rw [(hvR_hd s hs).deriv]; exact hvR_hd s hs)
    (fun s hs z₁ z₂ => by
      dsimp only [FR]; rw [neg_sub_neg, abs_sub_comm]
      exact hF_lip (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ z₁ z₂)
    (fun s hs => by
      rw [(huR_hd s hs).deriv]; dsimp only [FR, uR]
      exact neg_le_neg (hu_ge (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (fun s hs => by
      rw [(hvR_hd s hs).deriv]; dsimp only [FR, vR]
      exact neg_le_neg (hv_le (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (neg_le_neg hab) (by simpa [uR, vR] using hterm)
  intro t ht
  have h := hcomp (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [uR, vR] using h

/-! ### 2. Global Picard Existence for Bounded Lipschitz Scalar ODE on `[a, b]` -/

lemma exists_ode_picard_Icc {a b L M : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (F : ℝ × ℝ → ℝ) (hF_c : ContinuousOn F (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂, |F (t, z₁) - F (t, z₂)| ≤ L * |z₁ - z₂|)
    (hF_bnd : ∀ t ∈ Icc a b, ∀ z, |F (t, z)| ≤ M) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc a b) ∧ y a = y₀ ∧
      (∀ t ∈ Icc a b, y t = y₀ + ∫ s in a..t, F (s, y s)) ∧
      (∀ t ∈ Ioo a b, HasDerivAt y (F (t, y t)) t) := by
  let X := C(Icc a b, ℝ)
  let clamp : ℝ → Icc a b := fun t => ⟨min (max t a) b, le_min (le_max_right t a) hab, min_le_right _ _⟩
  let T : X → X := fun g =>
    ⟨fun t => y₀ + ∫ s in a..t.1, F (s, g (clamp s)), by
      have hcont_F : ContinuousOn (fun s => F (s, g (clamp s))) (Icc a b) :=
        hF_c.comp (continuousOn_id.prodMk (g.continuous.comp
          (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)).continuousOn)
          fun s hs => ⟨hs, mem_univ _⟩
      have hint : ∀ s ∈ Icc a b, IntervalIntegrable (fun u => F (u, g (clamp u))) volume a s :=
        fun s hs => (hcont_F.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
      have hprim : ContinuousOn (fun t => ∫ s in a..t, F (s, g (clamp s))) (Icc a b) := by
        intro t ht
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t' ht' hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hsub : (∫ s in a..t', F (s, g (clamp s))) - (∫ s in a..t, F (s, g (clamp s))) =
            ∫ s in t..t', F (s, g (clamp s)) := by
          have := intervalIntegral.integral_add_adjacent_intervals (hint t ht)
            ((hcont_F.mono (uIcc_subset_Icc ht ht')).intervalIntegrable)
          linarith
        rw [hsub]
        have hnorm : |∫ s in t..t', F (s, g (clamp s))| ≤ M * |t' - t| := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
            (C := M) (f := fun s => F (s, g (clamp s))) fun s hs => by
              have hmem : s ∈ Icc a b := (uIcc_subset_Icc ht ht') (Ioc_subset_Icc_self hs)
              rw [Real.norm_eq_abs]; exact hF_bnd s hmem _
          simpa [Real.norm_eq_abs] using h1
        calc |∫ s in t..t', F (s, g (clamp s))| ≤ M * |t' - t| := hnorm
          _ ≤ (M + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      exact continuous_const.add (hprim.comp_continuous continuous_subtype_val fun t => t.2)⟩
  let g₀ : X := ContinuousMap.const (Icc a b) y₀
  let iter : ℕ → X := fun n => T^[n] g₀
  have hT_bound : ∀ (n : ℕ) (t : Icc a b),
      |iter (n + 1) t - iter n t| ≤ M * (b - a) * (L * (t.1 - a)) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t
      simp only [iter, Function.iterate_succ_apply', Function.iterate_zero_apply, pow_zero,
        mul_one, Nat.factorial_zero, Nat.cast_one, div_one, g₀]
      change |y₀ + (∫ s in a..t.1, F (s, y₀)) - y₀| ≤ M * (b - a)
      rw [add_sub_cancel_left]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t.1) (C := M)
        (f := fun s => F (s, y₀)) fun s hs => by
          rw [uIoc_of_le t.2.1] at hs
          rw [Real.norm_eq_abs]
          exact hF_bnd s ⟨hs.1.le, hs.2.trans t.2.2⟩ y₀
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM)
    | succ n ih =>
      intro t
      have hiter_eq : iter (n + 2) t - iter (n + 1) t =
          ∫ s in a..t.1, (F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s))) := by
        have hcont_g : ∀ g : X, ContinuousOn (fun s => F (s, g (clamp s))) (Icc a t.1) := fun g =>
          hF_c.comp (continuousOn_id.prodMk (g.continuous.comp
            (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)).continuousOn)
            fun s hs => ⟨⟨hs.1, hs.2.trans t.2.2⟩, mem_univ _⟩
        have hs1 : iter (n + 2) t = y₀ + ∫ s in a..t.1, F (s, iter (n + 1) (clamp s)) := by
          dsimp only [iter]; rw [Function.iterate_succ_apply']; rfl
        have hs2 : iter (n + 1) t = y₀ + ∫ s in a..t.1, F (s, iter n (clamp s)) := by
          dsimp only [iter]; rw [Function.iterate_succ_apply']; rfl
        rw [hs1, hs2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          ((hcont_g _).intervalIntegrable_of_Icc t.2.1) ((hcont_g _).intervalIntegrable_of_Icc t.2.1)]
      rw [hiter_eq]
      have hcont_diff : ContinuousOn (fun s => |F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s))|) (Icc a t.1) := by
        have hcont_g : ∀ g : X, ContinuousOn (fun s => F (s, g (clamp s))) (Icc a t.1) := fun g =>
          hF_c.comp (continuousOn_id.prodMk (g.continuous.comp
            (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)).continuousOn)
            fun s hs => ⟨⟨hs.1, hs.2.trans t.2.2⟩, mem_univ _⟩
        exact ((hcont_g _).sub (hcont_g _)).abs
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun s => F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s))) t.2.1
      have hnorm' : |∫ s in a..t.1, (F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s)))| ≤
          ∫ s in a..t.1, |F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s))| := by
        simpa [Real.norm_eq_abs] using hnorm
      have hcont_rhs : ContinuousOn (fun s => (L * (M * (b - a))) * (L * (s - a)) ^ n / (n.factorial : ℝ)) (Icc a t.1) :=
        ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow n)).div_const _).continuousOn
      have hmono := intervalIntegral.integral_mono_on t.2.1 (hcont_diff.intervalIntegrable_of_Icc t.2.1)
        (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) t.2.1)
        fun s hs => by
          have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
          have hcl : (clamp s).1 = s := by
            dsimp only [clamp]; rw [max_eq_left hs_ab.1, min_eq_left hs_ab.2]
          calc |F (s, iter (n + 1) (clamp s)) - F (s, iter n (clamp s))|
              ≤ L * |iter (n + 1) (clamp s) - iter n (clamp s)| := hF_lip s hs_ab _ _
            _ ≤ L * (M * (b - a) * (L * (s - a)) ^ n / (n.factorial : ℝ)) := by
                have := ih (clamp s); rw [hcl] at this
                exact mul_le_mul_of_nonneg_left this hL
            _ = (L * (M * (b - a))) * (L * (s - a)) ^ n / (n.factorial : ℝ) := by ring
      have hpow_int : ∫ s in a..t.1, (L * (M * (b - a))) * (L * (s - a)) ^ n / (n.factorial : ℝ) =
          M * (b - a) * (L * (t.1 - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hder : ∀ s ∈ Icc a t.1, HasDerivAt
            (fun x => M * (b - a) * (L * (x - a)) ^ (n + 1) / ((n + 1).factorial : ℝ))
            ((L * (M * (b - a))) * (L * (s - a)) ^ n / (n.factorial : ℝ)) s := fun s _ => by
          have h1 : HasDerivAt (fun x : ℝ => L * (x - a)) L s := by
            simpa using ((hasDerivAt_id s).sub_const a).const_mul L
          have h2 : HasDerivAt (fun x : ℝ => (L * (x - a)) ^ (n + 1))
              (((n + 1 : ℕ) : ℝ) * (L * (s - a)) ^ n * L) s := by
            exact (h1.fun_pow (n + 1)).congr_deriv (by simp only [Nat.add_sub_cancel])
          have h3 := (h2.const_mul (M * (b - a))).div_const (((n + 1).factorial : ℕ) : ℝ)
          refine h3.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hfne : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hne, hfne]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hder s (by rwa [uIcc_of_le t.2.1] at hs))
          (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) t.2.1)
        simpa [sub_self, mul_zero, zero_pow (Nat.succ_ne_zero n)] using hftc
      linarith
  have hnorm_bound : ∀ n : ℕ, ‖iter (n + 1) - iter n‖ ≤
      M * (b - a) * (L * (b - a)) ^ n / (n.factorial : ℝ) := fun n => by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have h1 := hT_bound n t
    have h2 : (L * (t.1 - a)) ^ n ≤ (L * (b - a)) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hL (sub_nonneg.mpr t.2.1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hL) n
    have h3 : M * (b - a) * (L * (t.1 - a)) ^ n / (n.factorial : ℝ) ≤
        M * (b - a) * (L * (b - a)) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM (sub_nonneg.mpr hab)))
        (Nat.cast_nonneg _)
    have h1' : ‖(iter (n + 1) - iter n) t‖ ≤ M * (b - a) * (L * (t.1 - a)) ^ n / (n.factorial : ℝ) := by
      change ‖iter (n + 1) t - iter n t‖ ≤ _
      simpa [Real.norm_eq_abs] using h1
    exact h1'.trans h3
  have hsum : Summable (fun n : ℕ => M * (b - a) * (L * (b - a)) ^ n / (n.factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial (L * (b - a))).mul_left (M * (b - a))
    simpa [mul_div_assoc] using h
  have hcauchy : CauchySeq iter :=
    cauchySeq_of_dist_le_of_summable (fun n => M * (b - a) * (L * (b - a)) ^ n / (n.factorial : ℝ))
      (fun n => by rw [dist_comm, dist_eq_norm]; exact hnorm_bound n) hsum
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_cont : Continuous T := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (L * (b - a) + 1), div_pos hε (by positivity), fun w hwu => ?_⟩
    rw [dist_eq_norm] at hwu ⊢
    rw [ContinuousMap.norm_lt_iff _ hε]
    intro t
    have hcont_g : ∀ h : X, ContinuousOn (fun s => F (s, h (clamp s))) (Icc a t.1) := fun h =>
      hF_c.comp (continuousOn_id.prodMk (h.continuous.comp
        (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)).continuousOn)
        fun s hs => ⟨⟨hs.1, hs.2.trans t.2.2⟩, mem_univ _⟩
    change ‖(y₀ + ∫ s in a..t.1, F (s, w (clamp s))) - (y₀ + ∫ s in a..t.1, F (s, u (clamp s)))‖ < ε
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hcont_g w).intervalIntegrable_of_Icc t.2.1) ((hcont_g u).intervalIntegrable_of_Icc t.2.1)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t.1)
      (C := L * ‖w - u‖) (f := fun s => F (s, w (clamp s)) - F (s, u (clamp s))) fun s hs => by
        rw [uIoc_of_le t.2.1] at hs
        have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
        rw [Real.norm_eq_abs]
        have hwu_pt : |w (clamp s) - u (clamp s)| ≤ ‖w - u‖ := by
          have := ContinuousMap.norm_coe_le_norm (w - u) (clamp s)
          change ‖w (clamp s) - u (clamp s)‖ ≤ ‖w - u‖ at this
          simpa [Real.norm_eq_abs] using this
        exact (hF_lip s hs_ab _ _).trans (mul_le_mul_of_nonneg_left hwu_pt hL)
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)] at h1
    have h2 : L * ‖w - u‖ * (t.1 - a) ≤ (L * (b - a)) * ‖w - u‖ := by
      have : L * (t.1 - a) ≤ L * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hL
      nlinarith [norm_nonneg (w - u)]
    calc ‖∫ s in a..t.1, (F (s, w (clamp s)) - F (s, u (clamp s)))‖
        ≤ (L * (b - a)) * ‖w - u‖ := h1.trans h2
      _ ≤ (L * (b - a) + 1) * ‖w - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L * (b - a) + 1) * (ε / (L * (b - a) + 1)) := mul_lt_mul_of_pos_left hwu (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hTg : T g = g := by
    have h1 : Tendsto (fun n => T (iter n)) atTop (𝓝 (T g)) := (hT_cont.continuousAt.tendsto).comp hg_lim
    have h2 : Tendsto (fun n => iter (n + 1)) atTop (𝓝 g) := hg_lim.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n => T (iter n)) = (fun n => iter (n + 1)) := funext fun n => by
      simp [iter, Function.iterate_succ_apply']
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  let y : ℝ → ℝ := fun t => g (clamp t)
  have hy_c : ContinuousOn y (Icc a b) :=
    (g.continuous.comp (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)).continuousOn
  have hy_int : ∀ t ∈ Icc a b, y t = y₀ + ∫ s in a..t, F (s, y s) := fun t ht => by
    have hcl : clamp t = ⟨t, ht⟩ := by ext; dsimp only [clamp]; rw [max_eq_left ht.1, min_eq_left ht.2]
    have hval := congrFun (congrArg DFunLike.coe hTg) ⟨t, ht⟩
    change y₀ + ∫ s in a..t, F (s, y s) = g ⟨t, ht⟩ at hval
    rw [← hcl] at hval; exact hval.symm
  have hy_a : y a = y₀ := by rw [hy_int a ⟨le_rfl, hab⟩, intervalIntegral.integral_same, add_zero]
  have hy_d : ∀ t ∈ Ioo a b, HasDerivAt y (F (t, y t)) t := fun t ht => by
    have hcont_Fy : ContinuousOn (fun s => F (s, y s)) (Icc a b) :=
      hF_c.comp (continuousOn_id.prodMk hy_c) fun s hs => ⟨hs, mem_univ _⟩
    have hd_int : HasDerivAt (fun x => y₀ + ∫ s in a..x, F (s, y s)) (F (t, y t)) t :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hcont_Fy.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont_Fy.mono Ioo_subset_Icc_self) t ht)
        (hcont_Fy.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add y₀
    exact hd_int.congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun s hs => hy_int s hs)
  exact ⟨y, hy_c, hy_a, hy_int, hy_d⟩

/-! ### 3. Half-Line Barrier Existence via Clamped Picard + Monotone Dominated Convergence -/

/-- Forward barrier existence on `(-∞, 0]` for locally Lipschitz `F`: if `v ≤ w` are `C¹` barriers
on `(-∞, 0]` with `v' ≤ F (·, v)` and `F (·, w) ≤ w'` on `(-∞, 0)`, and `F` is continuous on the
strip and Lipschitz in `z` on each compact `[-N, 0]`, there exists a solution `p` trapped between
`v` and `w` on `(-∞, 0]`. -/
lemma exists_ode_Iic_between_of_forward {v w : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hv_c : ContinuousOn v (Iic 0)) (hw_c : ContinuousOn w (Iic 0))
    (hv_d : ∀ t < 0, HasDerivAt v (deriv v t) t) (hw_d : ∀ t < 0, HasDerivAt w (deriv w t) t)
    (hvw : ∀ t ≤ 0, v t ≤ w t)
    (hF_c : ContinuousOn F {p : ℝ × ℝ | p.1 ≤ 0 ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hF_lip : ∀ N : ℕ, ∃ L ≥ 0, ∀ t ∈ Icc (-(N : ℝ)) 0, ∀ z₁ z₂,
      v t ≤ z₁ → z₁ ≤ w t → v t ≤ z₂ → z₂ ≤ w t → |F (t, z₁) - F (t, z₂)| ≤ L * |z₁ - z₂|)
    (hv_sub : ∀ t < 0, deriv v t ≤ F (t, v t))
    (hw_sup : ∀ t < 0, F (t, w t) ≤ deriv w t) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Iic 0) ∧ (∀ t ≤ 0, v t ≤ p t ∧ p t ≤ w t) ∧
      (∀ t < 0, HasDerivAt p (F (t, p t)) t) := by
  let clampZ : ℝ → ℝ → ℝ := fun t z => max (v t) (min z (w t))
  let Fc : ℝ × ℝ → ℝ := fun p => F (p.1, clampZ p.1 p.2)
  have hclamp_mem : ∀ t ≤ 0, ∀ z, v t ≤ clampZ t z ∧ clampZ t z ≤ w t := fun t ht z =>
    ⟨le_max_left _ _, max_le (hvw t ht) (min_le_right _ _)⟩
  have hclamp_eq : ∀ t ≤ 0, ∀ z, v t ≤ z → z ≤ w t → clampZ t z = z := fun t _ z h1 h2 => by
    dsimp only [clampZ]; rw [min_eq_left h2, max_eq_right h1]
  have hclamp_lip : ∀ t ≤ 0, ∀ z₁ z₂, |clampZ t z₁ - clampZ t z₂| ≤ |z₁ - z₂| := fun t _ z₁ z₂ => by
    dsimp only [clampZ]
    have h1 : |max (v t) (min z₁ (w t)) - max (v t) (min z₂ (w t))| ≤ |min z₁ (w t) - min z₂ (w t)| := by
      simpa [max_comm (v t)] using abs_max_sub_max_le_abs (min z₁ (w t)) (min z₂ (w t)) (v t)
    have h2 : |min z₁ (w t) - min z₂ (w t)| ≤ |z₁ - z₂| := by
      rw [abs_le]; constructor <;>
        cases le_total z₁ (w t) <;> cases le_total z₂ (w t) <;>
        simp_all <;>
        linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂), le_abs_self (z₂ - z₁), abs_sub_comm z₁ z₂]
    exact h1.trans h2
  have hFc_props : ∀ N : ℕ, ∃ L ≥ 0, ∃ M ≥ 0,
      ContinuousOn Fc (Icc (-(N : ℝ)) 0 ×ˢ univ) ∧
      (∀ t ∈ Icc (-(N : ℝ)) 0, ∀ z₁ z₂, |Fc (t, z₁) - Fc (t, z₂)| ≤ L * |z₁ - z₂|) ∧
      (∀ t ∈ Icc (-(N : ℝ)) 0, ∀ z, |Fc (t, z)| ≤ M) := fun N => by
    obtain ⟨L, hL, hLip⟩ := hF_lip N
    have hsub : Icc (-(N : ℝ)) 0 ⊆ Iic 0 := fun t ht => ht.2
    have hcl_c : ContinuousOn (fun p : ℝ × ℝ => (p.1, clampZ p.1 p.2)) (Icc (-(N : ℝ)) 0 ×ˢ univ) := by
      refine continuousOn_fst.prodMk ?_
      have hv' : ContinuousOn (fun p : ℝ × ℝ => v p.1) (Icc (-(N : ℝ)) 0 ×ˢ univ) :=
        (hv_c.mono hsub).comp continuousOn_fst fun p hp => hp.1
      have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1) (Icc (-(N : ℝ)) 0 ×ˢ univ) :=
        (hw_c.mono hsub).comp continuousOn_fst fun p hp => hp.1
      have hmin : ContinuousOn (fun p : ℝ × ℝ => min p.2 (w p.1)) (Icc (-(N : ℝ)) 0 ×ˢ univ) :=
        continuous_min.comp_continuousOn (continuousOn_snd.prodMk hw')
      exact continuous_max.comp_continuousOn (hv'.prodMk hmin)
    have hFc_c : ContinuousOn Fc (Icc (-(N : ℝ)) 0 ×ˢ univ) :=
      hF_c.comp hcl_c fun p hp => ⟨hp.1.2, hclamp_mem p.1 hp.1.2 p.2⟩
    -- Compactness bound for `|F|` on the strip over `[-N, 0]`
    obtain ⟨vMin, _, hvMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : -(N : ℝ) ≤ 0))
      (hv_c.mono hsub)
    obtain ⟨wMax, _, hwMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : -(N : ℝ) ≤ 0))
      (hw_c.mono hsub)
    have hbox_c : ContinuousOn (fun p : ℝ × ℝ => |Fc p|) (Icc (-(N : ℝ)) 0 ×ˢ Icc (v vMin) (w wMax)) :=
      (hFc_c.mono (prod_mono le_rfl (subset_univ _))).abs
    have hbox_ne : (Icc (-(N : ℝ)) 0 ×ˢ Icc (v vMin) (w wMax)).Nonempty :=
      ⟨(0, v 0), ⟨by linarith, le_rfl⟩, hvMin ⟨by linarith, le_rfl⟩, (hvw 0 le_rfl).trans (hwMax ⟨by linarith, le_rfl⟩)⟩
    obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hbox_ne hbox_c
    refine ⟨L, hL, |Fc pM|, abs_nonneg _, hFc_c, fun t ht z₁ z₂ => ?_, fun t ht z => ?_⟩
    · exact (hLip t ht (clampZ t z₁) (clampZ t z₂) (hclamp_mem t ht.2 z₁).1 (hclamp_mem t ht.2 z₁).2
        (hclamp_mem t ht.2 z₂).1 (hclamp_mem t ht.2 z₂).2).trans
        (mul_le_mul_of_nonneg_left (hclamp_lip t ht.2 z₁ z₂) hL)
    · have hmem : (t, clampZ t z) ∈ Icc (-(N : ℝ)) 0 ×ˢ Icc (v vMin) (w wMax) :=
        ⟨ht, (hvMin ht).trans (hclamp_mem t ht.2 z).1, (hclamp_mem t ht.2 z).2.trans (hwMax ht)⟩
      have heq : Fc (t, clampZ t z) = Fc (t, z) := by
        dsimp only [Fc]; rw [hclamp_eq t ht.2 (clampZ t z) (hclamp_mem t ht.2 z).1 (hclamp_mem t ht.2 z).2]
      rw [← heq]; exact hpM hmem
  -- For each `N : ℕ`, solve clamped IVP on `[-N, 0]` starting at `v (-N)`
  have hex_N : ∀ N : ℕ, ∃ y : ℝ → ℝ, ContinuousOn y (Icc (-(N : ℝ)) 0) ∧ y (-(N : ℝ)) = v (-(N : ℝ)) ∧
      (∀ t ∈ Icc (-(N : ℝ)) 0, y t = v (-(N : ℝ)) + ∫ s in (-(N : ℝ))..t, Fc (s, y s)) ∧
      (∀ t ∈ Ioo (-(N : ℝ)) 0, HasDerivAt y (Fc (t, y t)) t) := fun N => by
    obtain ⟨L, hL, M, hM, hFc_c, hFc_lip, hFc_bnd⟩ := hFc_props N
    exact exists_ode_picard_Icc (by linarith : -(N : ℝ) ≤ 0) hL hM Fc hFc_c hFc_lip hFc_bnd (v (-(N : ℝ)))
  choose pN hpN_c hpN_init hpN_int hpN_d using hex_N
  -- Each `pN N` stays trapped between `v` and `w` on `[-N, 0]`
  have hpN_btw : ∀ N : ℕ, ∀ t ∈ Icc (-(N : ℝ)) 0, v t ≤ pN N t ∧ pN N t ≤ w t := fun N => by
    obtain ⟨L, hL, _, _, _, hFc_lip, _⟩ := hFc_props N
    have hsub : Icc (-(N : ℝ)) 0 ⊆ Iic 0 := fun t ht => ht.2
    have hle_v := ode_comparison_le_of_le (a := -(N : ℝ)) (b := 0) (u := v) (v := pN N) (F := Fc) hL
      (hv_c.mono hsub) (hpN_c N) (fun t ht => hv_d t ht.2)
      (fun t ht => by rw [(hpN_d N t ht).deriv]; exact hpN_d N t ht)
      (fun t ht => hFc_lip t (Ioo_subset_Icc_self ht))
      (fun t ht => by dsimp only [Fc]; rw [hclamp_eq t ht.2.le (v t) le_rfl (hvw t ht.2.le)]; exact hv_sub t ht.2)
      (fun t ht => by rw [(hpN_d N t ht).deriv]) (by linarith) (hpN_init N).ge
    have hle_w := ode_comparison_le_of_le (a := -(N : ℝ)) (b := 0) (u := pN N) (v := w) (F := Fc) hL
      (hpN_c N) (hw_c.mono hsub) (fun t ht => by rw [(hpN_d N t ht).deriv]; exact hpN_d N t ht)
      (fun t ht => hw_d t ht.2) (fun t ht => hFc_lip t (Ioo_subset_Icc_self ht))
      (fun t ht => by rw [(hpN_d N t ht).deriv])
      (fun t ht => by dsimp only [Fc]; rw [hclamp_eq t ht.2.le (w t) (hvw t ht.2.le) le_rfl]; exact hw_sup t ht.2)
      (by linarith) (by rw [hpN_init N]; exact hvw _ (by linarith))
    exact fun t ht => ⟨hle_v t ht, hle_w t ht⟩
  -- Monotonicity in `N`: `pN N t ≤ pN (N + 1) t` on `[-N, 0]`!
  have hpN_step : ∀ N : ℕ, ∀ t ∈ Icc (-(N : ℝ)) 0, pN N t ≤ pN (N + 1) t := fun N => by
    obtain ⟨L, hL, _, _, _, hFc_lip, _⟩ := hFc_props N
    have hsub : Icc (-(N : ℝ)) 0 ⊆ Icc (-((N + 1 : ℕ) : ℝ)) 0 :=
      Icc_subset_Icc (by push_cast; linarith) le_rfl
    have hsub_oo : Ioo (-(N : ℝ)) 0 ⊆ Ioo (-((N + 1 : ℕ) : ℝ)) 0 :=
      Ioo_subset_Ioo (by push_cast; linarith) le_rfl
    exact ode_comparison_le_of_le (a := -(N : ℝ)) (b := 0) (u := pN N) (v := pN (N + 1)) (F := Fc) hL
      (hpN_c N) ((hpN_c (N + 1)).mono hsub)
      (fun t ht => by rw [(hpN_d N t ht).deriv]; exact hpN_d N t ht)
      (fun t ht => by rw [(hpN_d (N + 1) t (hsub_oo ht)).deriv]; exact hpN_d (N + 1) t (hsub_oo ht))
      (fun t ht => hFc_lip t (Ioo_subset_Icc_self ht))
      (fun t ht => by rw [(hpN_d N t ht).deriv])
      (fun t ht => by rw [(hpN_d (N + 1) t (hsub_oo ht)).deriv])
      (by linarith) (by rw [hpN_init N]; exact (hpN_btw (N + 1) (-(N : ℝ)) (hsub ⟨le_rfl, by linarith⟩)).1)
  have hpN_mono : ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc (-(N : ℝ)) 0, pN N t ≤ pN M t := by
    intro N M hNM
    induction hNM with
    | refl => intro t _; exact le_rfl
    | @step k hNk ih =>
      intro t ht
      have htk : t ∈ Icc (-(k : ℝ)) 0 := ⟨by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hNk; linarith [ht.1], ht.2⟩
      exact (ih t ht).trans (hpN_step k t htk)
  -- Pointwise limit `p t` on `(-∞, 0]`
  have hp_lim : ∀ t ≤ 0, ∃ y, Tendsto (fun N => pN N t) atTop (𝓝 y) ∧ v t ≤ y ∧ y ≤ w t := fun t ht => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-t)
    have ht_in : ∀ N ≥ N₀, t ∈ Icc (-(N : ℝ)) 0 := fun N hN =>
      ⟨by have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith, ht⟩
    have hmono : Monotone (fun k : ℕ => pN (N₀ + k) t) := fun a b hab =>
      hpN_mono (Nat.add_le_add_left hab N₀) t (ht_in (N₀ + a) (Nat.le_add_right _ _))
    have hbdd : BddAbove (range fun k : ℕ => pN (N₀ + k) t) :=
      ⟨w t, by rintro _ ⟨k, rfl⟩; exact (hpN_btw (N₀ + k) t (ht_in _ (Nat.le_add_right _ _))).2⟩
    have htend := tendsto_atTop_ciSup hmono hbdd
    let y := ⨆ k : ℕ, pN (N₀ + k) t
    have hy_tend : Tendsto (fun N => pN N t) atTop (𝓝 y) := by
      rw [← tendsto_add_atTop_iff_nat N₀]
      simpa only [add_comm _ N₀] using htend
    refine ⟨y, hy_tend, ?_, ?_⟩
    · exact (hpN_btw N₀ t (ht_in N₀ le_rfl)).1.trans (le_ciSup hbdd 0)
    · exact ciSup_le fun k => (hpN_btw (N₀ + k) t (ht_in _ (Nat.le_add_right _ _))).2
  choose p hp_tend hp_lo hp_hi using hp_lim
  let p_ext : ℝ → ℝ := fun t => if h : t ≤ 0 then p t h else 0
  have hp_ext_tend : ∀ t ≤ 0, Tendsto (fun N => pN N t) atTop (𝓝 (p_ext t)) := fun t ht => by
    simp only [p_ext, dif_pos ht]; exact hp_tend t ht
  have hp_ext_btw : ∀ t ≤ 0, v t ≤ p_ext t ∧ p_ext t ≤ w t := fun t ht => by
    simp only [p_ext, dif_pos ht]; exact ⟨hp_lo t ht, hp_hi t ht⟩
  -- Integral identity on every `[a, b] ⊆ (-∞, 0]` via Dominated Convergence!
  have hp_int_eq : ∀ a b, a ≤ b → b ≤ 0 → p_ext b - p_ext a = ∫ s in a..b, F (s, p_ext s) := fun a b hab hb0 => by
    obtain ⟨K, hK⟩ := exists_nat_ge (-a)
    obtain ⟨_, _, M, hM, hFc_c, _, hFc_bnd⟩ := hFc_props K
    have hab_K : Icc a b ⊆ Icc (-(K : ℝ)) 0 := fun s hs => ⟨by linarith [hs.1], hs.2.trans hb0⟩
    have hN_eq : ∀ N ≥ K, pN N b - pN N a = ∫ s in a..b, Fc (s, pN N s) := fun N hN => by
      have haN : a ∈ Icc (-(N : ℝ)) 0 := ⟨by have : (K : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith, hab.trans hb0⟩
      have hbN : b ∈ Icc (-(N : ℝ)) 0 := ⟨by linarith [haN.1], hb0⟩
      have hFc_int : ∀ x y, x ∈ Icc (-(N : ℝ)) 0 → y ∈ Icc (-(N : ℝ)) 0 →
          IntervalIntegrable (fun s => Fc (s, pN N s)) volume x y := fun x y hx hy => by
        obtain ⟨_, _, _, _, hFcN_c, _, _⟩ := hFc_props N
        exact (hFcN_c.comp (continuousOn_id.prodMk (hpN_c N)) fun s hs => ⟨hs, mem_univ _⟩).mono
          (uIcc_subset_Icc hx hy) |>.intervalIntegrable
      have h1 := hpN_int N a haN
      have h2 := hpN_int N b hbN
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hFc_int (-(N : ℝ)) a ⟨le_rfl, by linarith⟩ haN) (hFc_int a b haN hbN)
      linarith
    have hlim_lhs : Tendsto (fun N => pN N b - pN N a) atTop (𝓝 (p_ext b - p_ext a)) :=
      (hp_ext_tend b hb0).sub (hp_ext_tend a (hab.trans hb0))
    have hlim_rhs : Tendsto (fun N => ∫ s in a..b, Fc (s, pN N s)) atTop (𝓝 (∫ s in a..b, Fc (s, p_ext s))) := by
      have hshift : Tendsto (fun k : ℕ => ∫ s in a..b, Fc (s, pN (K + k) s)) atTop
          (𝓝 (∫ s in a..b, Fc (s, p_ext s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
          intervalIntegrable_const ?_
        · refine Eventually.of_forall fun k => ?_
          have hsub_k : Icc a b ⊆ Icc (-((K + k : ℕ) : ℝ)) 0 := fun s hs =>
            ⟨by push_cast; linarith [hs.1], hs.2.trans hb0⟩
          have hcont_k : ContinuousOn (fun s => Fc (s, pN (K + k) s)) (Icc a b) :=
            hFc_c.comp (continuousOn_id.prodMk ((hpN_c (K + k)).mono hsub_k)) fun s hs => ⟨hab_K hs, mem_univ _⟩
          rw [uIoc_of_le hab]
          exact (hcont_k.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · refine Eventually.of_forall fun k => ae_of_all _ fun s hs => ?_
          rw [uIoc_of_le hab] at hs
          rw [Real.norm_eq_abs]; exact hFc_bnd s (hab_K (Ioc_subset_Icc_self hs)) _
        · refine ae_of_all _ fun s hs => ?_
          rw [uIoc_of_le hab] at hs
          have hs_ab : s ∈ Icc a b := Ioc_subset_Icc_self hs
          have hc_at : ContinuousAt (fun z => Fc (s, z)) (p_ext s) :=
            (hFc_c.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hab_K hs_ab, mem_univ z⟩).continuousAt univ_mem
          exact (hc_at.tendsto).comp ((hp_ext_tend s (hs_ab.2.trans hb0)).comp (by
            simpa only [add_comm _ K] using tendsto_add_atTop_nat K))
      rw [← tendsto_add_atTop_iff_nat K]
      simpa only [add_comm _ K] using hshift
    have heq_int : p_ext b - p_ext a = ∫ s in a..b, Fc (s, p_ext s) :=
      tendsto_nhds_unique (hlim_lhs.congr' ((eventually_ge_atTop K).mono hN_eq)) hlim_rhs
    rw [heq_int, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : s ≤ 0 := hs.2.trans hb0
    dsimp only [Fc]; rw [hclamp_eq s hs0 (p_ext s) (hp_ext_btw s hs0).1 (hp_ext_btw s hs0).2]
  -- Continuity of `p_ext` on `(-∞, 0]` (it is Lipschitz on each `[-K, 0]`)
  have hp_c : ContinuousOn p_ext (Iic 0) := by
    intro t ht
    obtain ⟨K, hK⟩ := exists_nat_ge (-t + 1)
    obtain ⟨_, _, M, hM, _, _, hFc_bnd⟩ := hFc_props K
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt1 : |s - t| < 1 := hdist.trans_le (min_le_left _ _)
    have hltε : |s - t| < ε / (M + 1) := hdist.trans_le (min_le_right _ _)
    have hsK : -(K : ℝ) ≤ s := by linarith [(abs_lt.mp hlt1).1]
    have htK : -(K : ℝ) ≤ t := by linarith
    have hlip_st : |p_ext s - p_ext t| ≤ M * |s - t| := by
      rcases le_total t s with hts | hst
      · rw [hp_int_eq t s hts hs, abs_of_nonneg (sub_nonneg.mpr hts)]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := M)
          (f := fun u => F (u, p_ext u)) fun u hu => by
            rw [uIoc_of_le hts] at hu
            have hu0 : u ≤ 0 := hu.2.trans hs
            have huK : u ∈ Icc (-(K : ℝ)) 0 := ⟨htK.trans hu.1.le, hu0⟩
            rw [Real.norm_eq_abs]
            have heq : F (u, p_ext u) = Fc (u, p_ext u) := by
              dsimp only [Fc]; rw [hclamp_eq u hu0 (p_ext u) (hp_ext_btw u hu0).1 (hp_ext_btw u hu0).2]
            rw [heq]; exact hFc_bnd u huK _
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] using h1
      · rw [abs_sub_comm (p_ext s), abs_sub_comm s, hp_int_eq s t hst ht, abs_of_nonneg (sub_nonneg.mpr hst)]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M)
          (f := fun u => F (u, p_ext u)) fun u hu => by
            rw [uIoc_of_le hst] at hu
            have hu0 : u ≤ 0 := hu.2.trans ht
            have huK : u ∈ Icc (-(K : ℝ)) 0 := ⟨hsK.trans hu.1.le, hu0⟩
            rw [Real.norm_eq_abs]
            have heq : F (u, p_ext u) = Fc (u, p_ext u) := by
              dsimp only [Fc]; rw [hclamp_eq u hu0 (p_ext u) (hp_ext_btw u hu0).1 (hp_ext_btw u hu0).2]
            rw [heq]; exact hFc_bnd u huK _
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h1
    calc |p_ext s - p_ext t| ≤ M * |s - t| := hlip_st
      _ ≤ (M + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hltε (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- Differentiability on `(-∞, 0)` by FTC!
  have hp_d : ∀ t < 0, HasDerivAt p_ext (F (t, p_ext t)) t := fun t ht => by
    let a := t - 1
    have hcont_Fp : ContinuousOn (fun s => F (s, p_ext s)) (Iic 0) :=
      hF_c.comp (continuousOn_id.prodMk hp_c) fun s hs => ⟨hs, hp_ext_btw s hs⟩
    have hd_int : HasDerivAt (fun x => p_ext a + ∫ s in a..x, F (s, p_ext s)) (F (t, p_ext t)) t :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hcont_Fp.mono fun s hs => hs.2.trans ht.le).intervalIntegrable_of_Icc (by linarith : a ≤ t))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Iio (hcont_Fp.mono Iio_subset_Iic_self) t ht)
        (hcont_Fp.continuousAt (Iic_mem_nhds ht))).const_add (p_ext a)
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : a < t) ht] with s hs
    linarith [hp_int_eq a s hs.1.le hs.2.le]
  exact ⟨p_ext, hp_c, hp_ext_btw, hp_d⟩

/-- Backward barrier existence on `[0, ∞)` via time reversal `s = -t` from
`exists_ode_Iic_between_of_forward`: here `F (t, v t) ≤ v' t` and `w' t ≤ F (t, w t)` on `(0, ∞)`. -/
lemma exists_ode_Ici_between_of_backward {v w : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hv_c : ContinuousOn v (Ici 0)) (hw_c : ContinuousOn w (Ici 0))
    (hv_d : ∀ t > 0, HasDerivAt v (deriv v t) t) (hw_d : ∀ t > 0, HasDerivAt w (deriv w t) t)
    (hvw : ∀ t ≥ 0, v t ≤ w t)
    (hF_c : ContinuousOn F {p : ℝ × ℝ | 0 ≤ p.1 ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hF_lip : ∀ N : ℕ, ∃ L ≥ 0, ∀ t ∈ Icc 0 (N : ℝ), ∀ z₁ z₂,
      v t ≤ z₁ → z₁ ≤ w t → v t ≤ z₂ → z₂ ≤ w t → |F (t, z₁) - F (t, z₂)| ≤ L * |z₁ - z₂|)
    (hv_back : ∀ t > 0, F (t, v t) ≤ deriv v t)
    (hw_back : ∀ t > 0, deriv w t ≤ F (t, w t)) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Ici 0) ∧ (∀ t ≥ 0, v t ≤ p t ∧ p t ≤ w t) ∧
      (∀ t > 0, HasDerivAt p (F (t, p t)) t) := by
  let vR : ℝ → ℝ := fun s => v (-s)
  let wR : ℝ → ℝ := fun s => w (-s)
  let FR : ℝ × ℝ → ℝ := fun p => -F (-p.1, p.2)
  have hvR_hd : ∀ s < 0, HasDerivAt vR (-deriv v (-s)) s := fun s hs => by
    exact ((hv_d (-s) (neg_pos.mpr hs)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have hwR_hd : ∀ s < 0, HasDerivAt wR (-deriv w (-s)) s := fun s hs => by
    exact ((hw_d (-s) (neg_pos.mpr hs)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  obtain ⟨q, hq_c, hq_btw, hq_d⟩ := exists_ode_Iic_between_of_forward (v := vR) (w := wR) (F := FR)
    (hv_c.comp continuous_neg.continuousOn fun s hs => mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
    (hw_c.comp continuous_neg.continuousOn fun s hs => mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
    (fun s hs => by rw [(hvR_hd s hs).deriv]; exact hvR_hd s hs)
    (fun s hs => by rw [(hwR_hd s hs).deriv]; exact hwR_hd s hs)
    (fun s hs => hvw (-s) (neg_nonneg.mpr hs))
    ((hF_c.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp =>
      ⟨neg_nonneg.mpr hp.1, hp.2.1, hp.2.2⟩).neg)
    (fun N => by
      obtain ⟨L, hL, hLip⟩ := hF_lip N
      refine ⟨L, hL, fun s hs z₁ z₂ h1 h2 h3 h4 => ?_⟩
      dsimp only [FR]; rw [neg_sub_neg, abs_sub_comm]
      exact hLip (-s) ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩ z₁ z₂ h1 h2 h3 h4)
    (fun s hs => by rw [(hvR_hd s hs).deriv]; exact neg_le_neg (hv_back (-s) (neg_pos.mpr hs)))
    (fun s hs => by rw [(hwR_hd s hs).deriv]; exact neg_le_neg (hw_back (-s) (neg_pos.mpr hs)))
  refine ⟨fun t => q (-t),
    hq_c.comp continuous_neg.continuousOn fun t ht => mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.mp ht)),
    fun t ht => by simpa [vR, wR] using hq_btw (-t) (neg_nonpos.mpr ht),
    fun t ht => ?_⟩
  have h1 := (hq_d (-t) (neg_lt_zero.mpr ht)).comp t (hasDerivAt_neg t)
  exact h1.congr_deriv (by dsimp only [FR]; rw [neg_neg]; ring)


/-! ### Local ODE & Assumption Definitions -/

private noncomputable def effCDF (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Iic x, f y
private lemma effCDF_def (f : ℝ → ℝ) (x : ℝ) : effCDF f x = ∫ y in Set.Iic x, f y := rfl

private noncomputable def effSurvival (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Ioi x, f y
private lemma effSurvival_def (f : ℝ → ℝ) (x : ℝ) : effSurvival f x = ∫ y in Set.Ioi x, f y := rfl

private noncomputable def odeNumA (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  γd * n - z + g (z + (K : ℝ) * γc * n)
private lemma odeNumA_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := rfl
private lemma odeNumA_apply (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := rfl

private noncomputable def odeDenMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z
private lemma odeDenMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenMinus K γc γd f g n z =
      effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z := rfl

private noncomputable def odeDenPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) - odeNumA K γc γd g n z
private lemma odeDenPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenPlus K γc γd f g n z =
      -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) - odeNumA K γc γd g n z := rfl

private def IsOligopolyODESol (K : ℕ) (γc γd : ℝ) (f g p : ℝ → ℝ) : Prop :=
  StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
    (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenMinus K γc γd f g n (p n)) ∧
    (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenPlus K γc γd f g n (p n))

private lemma isOligopolyODESol_iff {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} :
    IsOligopolyODESol K γc γd f g p ↔
      StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
        (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenMinus K γc γd f g n (p n)) ∧
        (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenPlus K γc γd f g n (p n)) := Iff.rfl

private def AssODEUni (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
    ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
      (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
      (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
      Tendsto (fun z : ℝ => |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2)) *
        effCDF f z) atBot (𝓝 0) ∧
      Tendsto (fun z : ℝ => |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2)) *
        effSurvival f z) atTop (𝓝 0)

private lemma assODEUni_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) :
    AssODEUni K γc γd f g =
      (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
        ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
          (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
          (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
          Tendsto (fun z : ℝ => |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2)) *
            effCDF f z) atBot (𝓝 0) ∧
          Tendsto (fun z : ℝ => |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2)) *
            effSurvival f z) atTop (𝓝 0)) := rfl

private lemma PosLogConcavePDF.deriv_cdf_div_nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    0 ≤ deriv (fun u => (∫ t in Iic u, f t) / f u) y := by
  have hhd := (hf.hasDerivAt_cdf y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne'
  have hmono := hf.monotone_cdf_div
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (((∫ s in Iic (y + t), f s) / f (y + t)) - (∫ s in Iic y, f s) / f y))
      (𝓝[>] 0) (𝓝 (deriv (fun u => (∫ t in Iic u, f t) / f u) y)) := by
    have h1 := hhd.tendsto_slope_zero_right
    rw [hhd.deriv]; simpa [smul_eq_mul] using h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmono (by linarith)))

private lemma PosLogConcavePDF.deriv_cdf_div_eq {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    deriv (fun u => (∫ t in Iic u, f t) / f u) y =
      (f y ^ 2 - (∫ t in Iic y, f t) * deriv f y) / f y ^ 2 := by
  have hhd := (hf.hasDerivAt_cdf y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne'
  rw [hhd.deriv]; ring

private lemma PosLogConcavePDF.deriv_neg_survival_div_nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    0 ≤ deriv (fun u => -((∫ t in Ioi u, f t) / f u)) y := by
  have hhd := ((hf.hasDerivAt_survival y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne').fun_neg
  have hmono := hf.monotone_neg_survival_div
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (-((∫ s in Ioi (y + t), f s) / f (y + t)) - -((∫ s in Ioi y, f s) / f y)))
      (𝓝[>] 0) (𝓝 (deriv (fun u => -((∫ t in Ioi u, f t) / f u)) y)) := by
    have h1 := hhd.tendsto_slope_zero_right
    rw [hhd.deriv]; simpa [smul_eq_mul] using h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmono (by linarith)))

private lemma strictMono_inv_continuousOn {φ ψ : ℝ → ℝ} {I J : Set ℝ}
    (hφ : StrictMonoOn φ I) (hψ_mem : ∀ y ∈ J, ψ y ∈ I) (hright : ∀ y ∈ J, φ (ψ y) = y)
    (hI_conv : Convex ℝ I) : ContinuousOn ψ J := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δ₁ > 0, ∀ z ∈ J, y - δ₁ < z → z ≤ y → ψ y - ε < ψ z := by
    by_cases hex : ∃ z₀ ∈ J, z₀ < y ∧ ψ z₀ ≤ ψ y - ε / 2
    · obtain ⟨z₀, hz₀J, _, hz₀_le⟩ := hex
      have hx_mem : ψ y - ε / 2 ∈ I :=
        hI_conv.ordConnected.out (hψ_mem z₀ hz₀J) (hψ_mem y hy) ⟨hz₀_le, by linarith⟩
      have hφ_lt : φ (ψ y - ε / 2) < y := by
        calc φ (ψ y - ε / 2) < φ (ψ y) := hφ hx_mem (hψ_mem y hy) (by linarith)
          _ = y := hright y hy
      refine ⟨y - φ (ψ y - ε / 2), sub_pos.mpr hφ_lt, fun z hz hgt _ => ?_⟩
      have hlt : ψ y - ε / 2 < ψ z := by
        by_contra hle; push Not at hle
        have := hφ.monotoneOn (hψ_mem z hz) hx_mem hle
        rw [hright z hz] at this; linarith
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun z hz _ hzy => ?_⟩
      rcases eq_or_lt_of_le hzy with rfl | hlt
      · linarith
      · linarith [hex z hz hlt]
  have hright_b : ∃ δ₂ > 0, ∀ z ∈ J, y ≤ z → z < y + δ₂ → ψ z < ψ y + ε := by
    by_cases hex : ∃ z₀ ∈ J, y < z₀ ∧ ψ y + ε / 2 ≤ ψ z₀
    · obtain ⟨z₀, hz₀J, _, hz₀_ge⟩ := hex
      have hx_mem : ψ y + ε / 2 ∈ I :=
        hI_conv.ordConnected.out (hψ_mem y hy) (hψ_mem z₀ hz₀J) ⟨by linarith, hz₀_ge⟩
      have hφ_gt : y < φ (ψ y + ε / 2) := by
        calc y = φ (ψ y) := (hright y hy).symm
          _ < φ (ψ y + ε / 2) := hφ (hψ_mem y hy) hx_mem (by linarith)
      refine ⟨φ (ψ y + ε / 2) - y, sub_pos.mpr hφ_gt, fun z hz _ hltz => ?_⟩
      have hlt : ψ z < ψ y + ε / 2 := by
        by_contra hge; push Not at hge
        have := hφ.monotoneOn hx_mem (hψ_mem z hz) hge
        rw [hright z hz] at this; linarith
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun z hz hyz _ => ?_⟩
      rcases eq_or_lt_of_le hyz with rfl | hlt
      · linarith
      · linarith [hex z hz hlt]
  obtain ⟨δ₁, hδ₁, hL⟩ := hleft
  obtain ⟨δ₂, hδ₂, hR⟩ := hright_b
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hd1 : y - δ₁ < z := by linarith [min_le_left δ₁ δ₂]
  have hd2 : z < y + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rcases le_total z y with hzy | hyz
  · have hψ_le : ψ z ≤ ψ y := by
      by_contra hgt; push Not at hgt
      have := hφ (hψ_mem y hy) (hψ_mem z hz) hgt
      rw [hright y hy, hright z hz] at this; linarith
    exact ⟨by linarith [hL z hz hd1 hzy], by linarith⟩
  · have hψ_ge : ψ y ≤ ψ z := by
      by_contra hlt; push Not at hlt
      have := hφ (hψ_mem z hz) (hψ_mem y hy) hlt
      rw [hright y hy, hright z hz] at this; linarith
    exact ⟨by linarith, by linarith [hR z hz hyz hd2]⟩

private lemma ode_comparison_le_wrapper {a b L : ℝ} (_hL : 0 ≤ L) {u v : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc a b)) (hv_c : ContinuousOn v (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (F t (u t)) t)
    (hv_d : ∀ t ∈ Ioo a b, HasDerivAt v (F t (v t)) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ L * (y₁ - y₂))
    (_hu_le : ∀ t ∈ Ioo a b, F t (u t) ≤ F t (u t))
    (_hv_ge : ∀ t ∈ Ioo a b, F t (v t) ≤ F t (v t))
    (hinit : u a ≤ v a) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  by_contra hgt; push Not at hgt
  let S : Set ℝ := {s ∈ Icc a t | u s ≤ v s}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hinit⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  let t₀ := sSup S
  have hS_cl : IsClosed S := by
    have hsub_c : ContinuousOn (fun s => u s - v s) (Icc a t) :=
      (hu_c.mono (Icc_subset_Icc le_rfl ht.2)).sub (hv_c.mono (Icc_subset_Icc le_rfl ht.2))
    have hpre := hsub_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    have heq : S = Icc a t ∩ (fun s => u s - v s) ⁻¹' Iic 0 := by ext s; simp [S]
    rwa [heq]
  have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq => by
    have := ht₀_mem.2; rw [heq] at this; linarith
  have hpos_on : ∀ s ∈ Ioo t₀ t, v s < u s := fun s hs => by
    by_contra hle; push Not at hle
    exact (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩).not_gt hs.1
  let g : ℝ → ℝ := fun s => Real.exp (-L * s) * (u s - v s)
  have hg_c : ContinuousOn g (Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu_c.mono (Icc_subset_Icc ht₀_mem.1.1 ht.2)).sub (hv_c.mono (Icc_subset_Icc ht₀_mem.1.1 ht.2)))
  have hg_d : ∀ s ∈ Ioo t₀ t, HasDerivAt g (Real.exp (-L * s) * ((F s (u s) - F s (v s)) - L * (u s - v s))) s :=
    fun s hs => by
      have hs_ab : s ∈ Ioo a b := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      have he : HasDerivAt (fun x => Real.exp (-L * x)) (Real.exp (-L * s) * (-L)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-L)).exp
      exact (he.mul ((hu_d s hs_ab).sub (hv_d s hs_ab))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hanti : AntitoneOn g (Icc t₀ t) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hg_c
    (fun s hs => by rw [interior_Icc] at hs; exact (hg_d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      have hs_ab : s ∈ Ioo a b := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      rw [(hg_d s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hF_lip s hs_ab (u s) (v s) (hpos_on s hs).le)))
  have hle_g : g t ≤ g t₀ := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  have hg_t0 : g t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ht₀_mem.2)
  have hg_t : 0 < g t := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt)
  linarith

private lemma ode_comparison_ge_backward_wrapper {a b L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc a b)) (hv_c : ContinuousOn v (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (F t (u t)) t)
    (hv_d : ∀ t ∈ Ioo a b, HasDerivAt v (F t (v t)) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ L * |y₁ - y₂|)
    (_hu_le : ∀ t ∈ Ioo a b, F t (u t) ≤ F t (u t))
    (_hv_ge : ∀ t ∈ Ioo a b, F t (v t) ≤ F t (v t))
    (hterm : v b ≤ u b) :
    ∀ t ∈ Icc a b, v t ≤ u t := by
  intro t ht
  exact ode_comparison_ge_of_backward (F := Function.uncurry F) hL hv_c hu_c
    (fun s hs => by rw [(hv_d s hs).deriv]; exact hv_d s hs)
    (fun s hs => by rw [(hu_d s hs).deriv]; exact hu_d s hs)
    (fun s hs => hF_lip s hs)
    (fun s hs => by rw [(hv_d s hs).deriv]; exact le_rfl)
    (fun s hs => by rw [(hu_d s hs).deriv]; exact le_rfl)
    (ht.1.trans ht.2) hterm t ht

private lemma exists_pos_one_sub_deriv_of_params (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ, δ ≤ 1 - deriv (condMean M) y := by
  have hfS := PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := posLogConcavePDF_scaledPDF (PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hg_cd : ContDiff ℝ 1 (condMean M) := condMean_eq_condMeanConvPDF hS.2.1 ▸ contDiff_condMeanConvPDF hfS hfM
  have hg_lt1 : ∀ y, deriv (condMean M) y < 1 := fun y =>
    condMean_eq_condMeanConvPDF hS.2.1 ▸ deriv_lt_one_condMeanConvPDF hfS hfM y
  obtain ⟨⟨c₁, hc₁, htop⟩, ⟨c₂, hc₂, hbot⟩⟩ := h37
  let c : ℝ := max c₁ c₂
  have hc : c < 1 := max_lt hc₁ hc₂
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp htop
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp hbot
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by dsimp [R]; linarith [le_max_right (max R₁ (-R₂)) 1] : -R ≤ R))
    (contDiff_one_iff_deriv.mp hg_cd).2.continuousOn
  refine ⟨min (1 - c) (1 - deriv (condMean M) m), lt_min (sub_pos.mpr hc) (sub_pos.mpr (hg_lt1 m)), fun y => ?_⟩
  rcases lt_or_ge y (-R) with h1 | h1
  · have hle : y ≤ R₂ := by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1]
    have := (hR₂ y hle).trans (le_max_right c₁ c₂)
    linarith [min_le_left (1 - c) (1 - deriv (condMean M) m)]
  · rcases lt_or_ge R y with h2 | h2
    · have hge : R₁ ≤ y := by linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1]
      have := (hR₁ y hge).trans (le_max_left c₁ c₂)
      linarith [min_le_left (1 - c) (1 - deriv (condMean M) m)]
    · have hmy : deriv (condMean M) y ≤ deriv (condMean M) m := hm ⟨h1, h2⟩
      linarith [min_le_right (1 - c) (1 - deriv (condMean M) m)]


private def ODEBarrierHypotheses (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) : Prop :=
  2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
    Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
    (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
    (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
      1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
    (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
      1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)

private theorem odeBarrierHypotheses_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf =
      (2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)) := by rfl

private theorem odeBarrierHypotheses_iff {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ} :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf ↔
      2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf) := by
  rw [odeBarrierHypotheses_def]

/-- Lower barrier `v(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:v}`, `July26.tex:1013`). -/
private noncomputable def odeLowerMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeLowerMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeLowerMinus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `w(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:w}`, `July26.tex:1014`). -/
private noncomputable def odeUpperMinus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeUpperMinus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeUpperMinus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Lower barrier `w_+(n)` on `[0, ∞)` where `A(n, w_+(n)) = 0`. -/
private noncomputable def odeLowerPlus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeLowerPlus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeLowerPlus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `v_+(n)` on `[0, ∞)` where `B_+(n, v_+(n)) = 0`. -/
private noncomputable def odeUpperPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeUpperPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeUpperPlus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- First quadratic barrier parameter inequality (`July26.tex:953`). -/
private def odeLowerEpsCond (K : ℕ) (γc γd δ Cf εv : ℝ) : Prop :=
  (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0

private theorem odeLowerEpsCond_def (K : ℕ) (γc γd δ Cf εv : ℝ) :
    odeLowerEpsCond K γc γd δ Cf εv =
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0) := by rfl

private theorem odeLowerEpsCond_iff {K : ℕ} {γc γd δ Cf εv : ℝ} :
    odeLowerEpsCond K γc γd δ Cf εv ↔
      (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0 := by rw [odeLowerEpsCond_def]

/-- Second quadratic barrier parameter inequality (`July26.tex:954`). -/
private def odeUpperEpsCond (K : ℕ) (γc γd δ Cg Cf εw : ℝ) : Prop :=
  (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0

private theorem odeUpperEpsCond_def (K : ℕ) (γc γd δ Cg Cf εw : ℝ) :
    odeUpperEpsCond K γc γd δ Cg Cf εw =
      ((1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0) := by rfl

private theorem odeUpperEpsCond_iff {K : ℕ} {γc γd δ Cg Cf εw : ℝ} :
    odeUpperEpsCond K γc γd δ Cg Cf εw ↔
      (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0 := by rw [odeUpperEpsCond_def]



private lemma mvt_on_Icc_lower {p : ℝ → ℝ} {a b c : ℝ} {s : Set ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ s) (hcd : ContDiffOn ℝ 1 p s) (hge : ∀ x ∈ s, c ≤ deriv p x) :
    c * (b - a) ≤ p b - p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope p hlt (hcd.mono hsub).continuousOn
    (((hcd.mono hsub).differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm]
  exact mul_le_mul_of_nonneg_right (hge ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) (sub_nonneg.mpr hab)

private lemma mvt_lower_bound {ψ : ℝ → ℝ} {a b l : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y) : l * (b - a) ≤ ψ b - ψ a :=
  mvt_on_Icc_lower hab Subset.rfl hψ_cd.contDiffOn hbnd

private lemma mvt_interval_bounds {ψ : ℝ → ℝ} {a b l u : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y ∧ deriv ψ y ≤ u) :
    l * (b - a) ≤ ψ b - ψ a ∧ ψ b - ψ a ≤ u * (b - a) :=
  ⟨mvt_lower_bound hψ_cd hab fun y hy ↦ (hbnd y hy).1, by
    have hneg := mvt_lower_bound hψ_cd.neg hab fun y hy ↦ by
      rw [(hψ_cd.differentiable one_ne_zero y).hasDerivAt.fun_neg.deriv]
      exact neg_le_neg (hbnd y hy).2
    linarith⟩

private lemma contDiff_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun u : ℝ ↦ -φ (-u)) := (hφ.comp contDiff_neg).neg

private lemma deriv_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (u : ℝ) :
    deriv (fun t ↦ -φ (-t)) u = deriv φ (-u) := by
  have h1 : HasDerivAt (fun t ↦ -φ (-t)) (-(deriv φ (-u) * -1)) u :=
    ((hφ.differentiable one_ne_zero (-u)).hasDerivAt.comp u (hasDerivAt_id u).neg).fun_neg
  rw [h1.deriv]; ring

private lemma integrable_eff_props {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, effCDF f x + effSurvival f x = ∫ y, f y) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧ (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma barrier_phi_derivs {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) ∧
      ContDiff ℝ 1 (fun u : ℝ ↦ u - g u) ∧
      (∀ y, deriv (fun u : ℝ ↦ u - g u) y = 1 - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ effCDF f u / f u + u - g u) ∧
      (∀ y, deriv (fun u ↦ effCDF f u / f u + u - g u) y =
        1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ -(effSurvival f u / f u) + u - g u) ∧
      (∀ y, deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y =
        1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) := by
  obtain ⟨hFp, hFbp, _, hFd, hFbd, hFc, hFbc⟩ := integrable_eff_props hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  refine ⟨hFp, hFbp, hFc, hFbc, contDiff_id.sub hg_cd, fun y ↦
    ((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv,
    ((hFc.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring,
    (((hFbc.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_neg.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring⟩

private lemma deriv_pos_invFun_global {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y : ℝ, δ ≤ deriv φ y) :
    StrictMono φ ∧ (∀ t : ℝ, ∃! y : ℝ, φ y = t) ∧
      (∀ t : ℝ, φ (Function.invFun φ t) = t) ∧ (∀ y : ℝ, Function.invFun φ (φ y) = y) ∧
      StrictMono (Function.invFun φ) ∧ Continuous (Function.invFun φ) ∧
      (∀ t : ℝ, HasDerivAt (Function.invFun φ) (deriv φ (Function.invFun φ t))⁻¹ t) := by
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos fun y ↦ hδ.trans_le (hφ_deriv y)
  have hex : ∀ t : ℝ, ∃! y : ℝ, φ y = t := fun t ↦ by
    let d := (t - φ 0) / δ
    have hlin (u v : ℝ) (huv : u ≤ v) := mvt_lower_bound hφ_cd huv fun c _ ↦ hφ_deriv c
    have hlo : φ (min 0 d) ≤ t := by
      linarith [hlin (min 0 d) 0 (min_le_left _ _), (le_div_iff₀ hδ).mp (min_le_right 0 d)]
    have hhi : t ≤ φ (max 0 d) := by
      linarith [hlin 0 (max 0 d) (le_max_left _ _), (div_le_iff₀ hδ).mp (le_max_right 0 d)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_left 0 d))
      hφ_cd.continuous.continuousOn (⟨hlo, hhi⟩ : t ∈ Icc _ _)
    exact ⟨y, hy, fun y' hy' ↦ hφ_sm.injective (hy'.trans hy.symm)⟩
  let ψ := Function.invFun φ
  have hright : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ Function.invFun_eq (hex t).exists
  have hψ_cont : Continuous ψ := continuousOn_univ.mp <| strictMono_inv_continuousOn
    (hφ_sm.strictMonoOn univ) (fun _ _ ↦ mem_univ _) (fun t _ ↦ hright t) convex_univ
  exact ⟨hφ_sm, hex, hright, fun y ↦ hφ_sm.injective (hright (φ y)),
    fun t₁ t₂ hlt ↦ hφ_sm.lt_iff_lt.mp (by rw [hright t₁, hright t₂]; exact hlt), hψ_cont,
    fun t ↦ HasDerivAt.of_local_left_inverse hψ_cont.continuousAt (hφ_cd.differentiable
      one_ne_zero (ψ t)).hasDerivAt (hδ.trans_le (hφ_deriv (ψ t))).ne'
      (Eventually.of_forall hright)⟩

private lemma exists_root_of_deriv_pos_left {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_pos_top : ∃ R : ℝ, ∀ y ≥ R, 0 < φ y)
    (hφ_deriv : ∀ y ≤ sInf {u : ℝ | φ u = 0}, δ ≤ deriv φ y) :
    {u : ℝ | φ u = 0}.Nonempty ∧ BddBelow {u : ℝ | φ u = 0} ∧
      φ (sInf {u : ℝ | φ u = 0}) = 0 := by
  let S : Set ℝ := {u : ℝ | φ u = 0}; let r := sInf S
  have hsm : StrictMonoOn φ (Iic r) := strictMonoOn_of_deriv_pos (convex_Iic r)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (mem_Iic.mp (interior_subset hy)))
  have hne : S.Nonempty := by
    by_contra hSe; rw [not_nonempty_iff_eq_empty] at hSe
    have hr0 : r = 0 := by simp [r, S, hSe]
    obtain ⟨R, hR⟩ := hφ_pos_top; let d := (-1 - φ 0) / δ
    have hbot := mvt_lower_bound hφ_cd (min_le_left 0 d) fun c hc ↦ hφ_deriv c (hc.2.trans hr0.ge)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_right R 0))
      hφ_cd.continuous.continuousOn (⟨by linarith [(le_div_iff₀ hδ).mp (min_le_right 0 d)],
        (hR (max R 0) (le_max_left _ _)).le⟩ : (0 : ℝ) ∈ Icc _ _)
    exact eq_empty_iff_forall_notMem.mp hSe u hu
  have hbdd : BddBelow S := by
    by_contra hnb; have hr0 : r = 0 := Real.sInf_of_not_bddBelow hnb
    obtain ⟨u₂, hu₂S, hu₂⟩ : ∃ u₂ ∈ S, u₂ < 0 := by by_contra! h; exact hnb ⟨0, h⟩
    obtain ⟨u₁, hu₁S, hu₁⟩ : ∃ u₁ ∈ S, u₁ < u₂ := by by_contra! h; exact hnb ⟨u₂, h⟩
    have hlt := hsm (hu₁.le.trans (hu₂.le.trans hr0.ge)) (hu₂.le.trans hr0.ge) hu₁
    change φ u₁ = 0 at hu₁S; change φ u₂ = 0 at hu₂S; linarith
  exact ⟨hne, hbdd, (isClosed_eq hφ_cd.continuous continuous_const).csInf_mem hne hbdd⟩

private lemma inv_scaled_deriv_bounds {ψ : ℝ → ℝ} {c k n d l u : ℝ} (hc : 0 ≤ c) (hl : 0 < l)
    (hd_l : l ≤ d) (hd_u : d ≤ u) (hd : HasDerivAt ψ d⁻¹ (c * n)) :
    HasDerivAt (fun t ↦ ψ (c * t) - k * t) (c / d - k) n ∧
      c / u - k ≤ c / d - k ∧ c / d - k ≤ c / l - k :=
  ⟨((hd.comp n (by simpa using (hasDerivAt_id n).const_mul c)).sub
      (by simpa using (hasDerivAt_id n).const_mul k)).congr_deriv (by rw [div_eq_mul_inv]; ring),
    by linarith [div_le_div_of_nonneg_left hc (hl.trans_le hd_l) hd_u],
    by linarith [div_le_div_of_nonneg_left hc hl hd_l]⟩

private lemma deriv_pos_invFunOn_Iic {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≤ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Iic b)
    StrictMonoOn φ (Set.Iic b) ∧
      (∀ t < φ b, ψ t < b ∧ φ (ψ t) = t ∧ (∀ y ≤ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) ∧
      (∀ y ≤ b, ψ (φ y) = y) := by
  let ψ := Function.invFunOn φ (Iic b)
  have hφ_sm : StrictMonoOn φ (Iic b) := strictMonoOn_of_deriv_pos (convex_Iic b)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (mem_Iic.mp (interior_subset hy)))
  have hex : ∀ t < φ b, ∃ y ∈ Iic b, φ y = t := fun t ht ↦ by
    let a := min (b - 1) (b + (t - φ b) / δ)
    have ha_lt : a < b := min_lt_of_left_lt (by linarith)
    have hd : a - b ≤ (t - φ b) / δ := sub_le_iff_le_add'.mpr (min_le_right _ _)
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc ha_lt.le hφ_cd.continuous.continuousOn
      ⟨by linarith [mvt_lower_bound hφ_cd ha_lt.le fun c hc ↦ hφ_deriv c hc.2,
        (le_div_iff₀ hδ).mp hd], ht.le⟩
    exact ⟨y, hyIcc.2, hy_eq⟩
  have hlt : ∀ t < φ b, ψ t < b := fun t ht ↦ (Function.invFunOn_mem (hex t ht)).lt_of_ne
    fun heq ↦ ht.ne (by rw [← Function.invFunOn_eq (hex t ht)]; exact congrArg φ heq)
  have heq : ∀ t < φ b, φ (ψ t) = t := fun t ht ↦ Function.invFunOn_eq (hex t ht)
  have hcont : ∀ t < φ b, ContinuousAt ψ t := fun t ht ↦
    (strictMono_inv_continuousOn hφ_sm (fun s hs ↦ (hlt s hs).le)
      heq (convex_Iic b)).continuousAt (isOpen_Iio.mem_nhds ht)
  exact ⟨hφ_sm, fun t ht ↦ ⟨hlt t ht, heq t ht, fun y hy hy_eq ↦
      hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht)) (hy_eq.trans (heq t ht).symm),
    hcont t ht, HasDerivAt.of_local_left_inverse (hcont t ht)
      (hφ_cd.differentiable one_ne_zero (ψ t)).hasDerivAt
      (hδ.trans_le (hφ_deriv (ψ t) (hlt t ht).le)).ne'
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ heq s hs)⟩,
    fun y hy ↦ hφ_sm.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy)⟩

private lemma deriv_pos_invFunOn_Ici {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≥ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Ici b)
    StrictMonoOn φ (Set.Ici b) ∧
      (∀ t > φ b, b < ψ t ∧ φ (ψ t) = t ∧ (∀ y ≥ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) := by
  let φn : ℝ → ℝ := fun u ↦ -φ (-u)
  obtain ⟨hsm_n, hprops_n, _⟩ := deriv_pos_invFunOn_Iic (b := -b) hδ
    (contDiff_neg_comp_neg hφ_cd) fun u _ ↦ (deriv_neg_comp_neg hφ_cd u).symm ▸ hφ_deriv (-u)
      (by linarith)
  have hφ_sm : StrictMonoOn φ (Ici b) := fun x hx y hy hxy ↦ by
    have h1 := hsm_n (neg_le_neg (mem_Ici.mp hy)) (neg_le_neg (mem_Ici.mp hx)) (neg_lt_neg hxy)
    simpa [φn] using h1
  let ψ := Function.invFunOn φ (Ici b); let ψn := Function.invFunOn φn (Iic (-b))
  have hnt : ∀ t > φ b, -t < φn (-b) := fun t ht ↦ by simp only [φn, neg_neg]; linarith
  have hex : ∀ t > φ b, ∃ y ∈ Ici b, φ y = t := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    ⟨-ψn (-t), mem_Ici.mpr (by linarith), by change -φ (-ψn (-t)) = -t at hn_eq; linarith⟩
  have heq_neg : ∀ t > φ b, ψ t = -ψn (-t) := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    hφ_sm.injOn (Function.invFunOn_mem (hex t ht)) (mem_Ici.mpr (by linarith)) <| by
      change -φ (-ψn (-t)) = -t at hn_eq; rw [Function.invFunOn_eq (hex t ht)]; linarith
  refine ⟨hφ_sm, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, hn_cont, hn_deriv⟩ := hprops_n (-t) (hnt t ht)
  have hev : ψ =ᶠ[𝓝 t] fun s ↦ -ψn (-s) := eventually_of_mem (Ioi_mem_nhds ht) fun _ ↦ heq_neg _
  exact ⟨by change b < ψ t; rw [heq_neg t ht]; linarith, Function.invFunOn_eq (hex t ht),
    fun y hy hy_eq ↦ hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht))
      (hy_eq.trans (Function.invFunOn_eq (hex t ht)).symm),
    ((hn_cont.comp continuousAt_neg).neg).congr_of_eventuallyEq hev,
    ((hn_deriv.comp t (hasDerivAt_id t).neg).fun_neg.congr_of_eventuallyEq hev).congr_deriv
      (by rw [deriv_neg_comp_neg hφ_cd (ψn (-t)),
        show -ψn (-t) = ψ t from (heq_neg t ht).symm]; ring)⟩

/-- Basic properties, identity `A(n, w n) = 0`, and derivative bounds (`\label{eq:w prime}`)
for `odeUpperMinus` and `odeLowerPlus`. -/
private theorem odeUpperMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    odeLowerPlus K γc γd g = w ∧ w 0 = z0 ∧ Continuous w ∧
      (∀ n : ℝ, odeNumA K γc γd g n (w n) = 0) ∧
      (∀ n ≤ 0, w n + (K : ℝ) * γc * n ≤ z0) ∧ (∀ n ≥ 0, z0 ≤ w n + (K : ℝ) * γc * n) ∧
      (∀ n : ℝ, ∃ w' : ℝ, HasDerivAt w w' n ∧
        (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ w' ∧
        w' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc ∧ 0 < w') := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, hg_lt, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _⟩ := barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨_, _, hright, _, hψ_sm, hψ_cont, hψ_deriv⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  let ψ0 := Function.invFun (fun u : ℝ ↦ u - g u); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  refine ⟨rfl, by simp [odeUpperMinus_def],
    (hψ_cont.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul continuous_id),
    fun n ↦ ?_,
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using
      hψ_sm.monotone (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn),
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using hψ_sm.monotone (mul_nonneg hc_pos.le hn),
    fun n ↦ ?_⟩
  · have hr := hright (c * n); simp only [odeUpperMinus_def, odeNumA_apply] at hr ⊢
    change ψ0 (c * n) - g (ψ0 (c * n)) = c * n at hr
    rw [show ψ0 ((γd + ↑K * γc) * n) - ↑K * γc * n + ↑K * γc * n = ψ0 (c * n) by ring]
    dsimp [c] at hr; linarith
  · let y := ψ0 (c * n)
    obtain ⟨hd, h1, h2⟩ := inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ
      (hg_bnd y).1 (hg_bnd y).2 ((hψ_deriv (c * n)).congr_deriv (by rw [hφ0_d y]))
    exact ⟨_, hd, h1, h2, sub_pos.mpr <| (lt_div_iff₀ (hδ.trans_le (hg_bnd y).1)).mpr
      (by linarith [(lt_div_iff₀ (by positivity : 0 < (K : ℝ) * γc)).mp (hg_lt y)])⟩

/-- Properties, root identity `B_-(n, v n) = 0`, `v < w`, and derivative bounds
(`\label{eq:v prime}`) for `odeLowerMinus` on `(-∞, 0]`. -/
private theorem odeLowerMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let v := odeLowerMinus K γc γd f g
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    v 0 = yMinus ∧ ContinuousOn v (Set.Iic 0) ∧
      (∀ n ≤ 0, v n < w n ∧ v n + (K : ℝ) * γc * n < z0 ∧
        odeDenMinus K γc γd f g n (v n) = 0) ∧
      (∀ n ≤ 0, ∃ v' : ℝ, HasDerivAt v v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨hF_pos, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  obtain ⟨hφM_sm, hprops, _⟩ :=
    deriv_pos_invFunOn_Iic hδ hφM_cd fun y hy ↦ (hφM_d y).symm ▸ (hfM_bnd y hy).1
  let ψM := Function.invFunOn φM (Iic z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφM_z0 : 0 < φM z0 := by have := div_pos (hF_pos z0) (hf_pos z0); dsimp [φM]; linarith
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  have hv_eq (t : ℝ) : v t + (K : ℝ) * γc * t = ψM (c * t) := by
    simp [v, odeLowerMinus_def, ψM, φM, z0, c]
  have hcn (n : ℝ) (hn : n ≤ 0) : c * n < φM z0 :=
    (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn).trans_lt hφM_z0
  have hv0_root : v 0 = sInf {u : ℝ | φM u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφM_z0
    have hset : {u : ℝ | φM u = 0} = {ψM 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt u z0 with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hF_pos u) (hf_pos u); change φM u = 0 at hu
        dsimp [φM] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show v 0 = ψM 0 by simpa using hv_eq 0, hset, csInf_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hlt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_lt : v n + (K : ℝ) * γc * n < z0 := hv_eq n ▸ hlt
    have heq' : φM (v n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_A := hw_spec.2.2.2.1 n; rw [odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_lt, by
      rw [odeDenMinus_def, odeNumA_apply]; dsimp [φM, c] at heq'; linarith⟩
    have := hφM_sm.monotoneOn (hw_spec.2.2.2.2.1 n hn) hvn_lt.le (by linarith)
    have := div_pos (hF_pos (w n + (K : ℝ) * γc * n)) (hf_pos (w n + (K : ℝ) * γc * n))
    dsimp [φM, c] at heq' this; linarith
  · obtain ⟨hlt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfM_bnd (ψM (c * n)) hlt.le; rw [← hφM_d (ψM (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Properties, root identity `B_+(n, v_+ n) = 0`, `w_+ < v_+`, and derivative bounds for
`odeUpperPlus` on `[0, ∞)`. -/
private theorem odeUpperPlus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let wPlus := odeLowerPlus K γc γd g
    let vPlus := odeUpperPlus K γc γd f g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    vPlus 0 = yPlus ∧ ContinuousOn vPlus (Set.Ici 0) ∧
      (∀ n ≥ 0, wPlus n < vPlus n ∧ z0 < vPlus n + (K : ℝ) * γc * n ∧
        odeDenPlus K γc γd f g n (vPlus n) = 0) ∧
      (∀ n ≥ 0, ∃ v' : ℝ, HasDerivAt vPlus v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, hFb_pos, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  obtain ⟨hφP_sm, hprops⟩ :=
    deriv_pos_invFunOn_Ici hδ hφP_cd fun y hy ↦ (hφP_d y).symm ▸ (hfP_bnd y hy).1
  let ψP := Function.invFunOn φP (Ici z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφP_z0 : φP z0 < 0 := by have := div_pos (hFb_pos z0) (hf_pos z0); dsimp [φP]; linarith
  let vPlus := odeUpperPlus K γc γd f g; let wPlus := odeLowerPlus K γc γd g
  have hv_eq (t : ℝ) : vPlus t + (K : ℝ) * γc * t = ψP (c * t) := by
    simp [vPlus, odeUpperPlus_def, ψP, φP, z0, c]
  have hcn (n : ℝ) (hn : 0 ≤ n) : φP z0 < c * n := hφP_z0.trans_le (mul_nonneg hc_pos.le hn)
  have hv0_root : vPlus 0 = sSup {u : ℝ | φP u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφP_z0
    have hset : {u : ℝ | φP u = 0} = {ψP 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt z0 u with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hFb_pos u) (hf_pos u); change φP u = 0 at hu
        dsimp [φP] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show vPlus 0 = ψP 0 by simpa using hv_eq 0, hset, csSup_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hgt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_gt : z0 < vPlus n + (K : ℝ) * γc * n := hv_eq n ▸ hgt
    have heq' : φP (vPlus n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_eq := hw_spec.1; have hw_z := hw_eq ▸ hw_spec.2.2.2.2.2.1 n hn
    have hw_A := hw_spec.2.2.2.1 n; rw [← hw_eq, odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_gt, by
      rw [odeDenPlus_def, odeNumA_apply]; dsimp [φP, c] at heq'; linarith⟩
    have := hφP_sm.monotoneOn hvn_gt.le hw_z (by linarith)
    have := div_pos (hFb_pos (wPlus n + (K : ℝ) * γc * n)) (hf_pos (wPlus n + (K : ℝ) * γc * n))
    dsimp [φP, c] at heq' this; linarith
  · obtain ⟨hgt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfP_bnd (ψP (c * n)) hgt.le; rw [← hφP_d (ψP (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Comparison bounds on `A(n, z)` and `B_-(n, z)` for `n ≤ 0` and `v(n) ≤ z ≤ w(n)`
(`\label{eq:pf:thm:ODE:A comp}`, `\label{eq:pf:thm:ODE:B comp}`). -/
private theorem odeNumA_odeDenMinus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : n ≤ 0)
    (hvz : odeLowerMinus K γc γd f g n ≤ z) (hzw : z ≤ odeUpperMinus K γc γd g n) :
    δ * (odeUpperMinus K γc γd g n - z) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ Cg * (odeUpperMinus K γc γd g n - z) ∧
      δ * (z - odeLowerMinus K γc γd f g n) ≤ odeDenMinus K γc γd f g n z ∧
      odeDenMinus K γc γd f g n z ≤ Cf * (z - odeLowerMinus K γc γd f g n) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : z + k * n ≤ w n + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hA_eq : odeNumA K γc γd g n z = φ0 (w n + k * n) - φ0 (z + k * n) := by
    have hw_A := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφM_cd (by linarith : v n + k * n ≤ z + k * n)
    fun y hy ↦ hφM_d y ▸ hfM_bnd y (hy.2.trans (by linarith [hw_s.2.2.2.2.1 n hn]))
  have hB_eq : odeDenMinus K γc γd f g n z = φM (z + k * n) - φM (v n + k * n) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenMinus_def, odeNumA_apply] at hv_B ⊢; dsimp [φM, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Comparison bounds on `A(n, z)` and `B_+(n, z)` for `n ≥ 0` and `w_+(n) ≤ z ≤ v_+(n)`. -/
private theorem odeNumA_odeDenPlus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : 0 ≤ n)
    (hwz : odeLowerPlus K γc γd g n ≤ z) (hzv : z ≤ odeUpperPlus K γc γd f g n) :
    -Cg * (z - odeLowerPlus K γc γd g n) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ -δ * (z - odeLowerPlus K γc γd g n) ∧
      -Cf * (odeUpperPlus K γc γd f g n - z) ≤ odeDenPlus K γc γd f g n z ∧
      odeDenPlus K γc γd f g n z ≤ -δ * (odeUpperPlus K γc γd f g n - z) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeUpperPlus_props hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : wPlus n + k * n ≤ z + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hw_eq := hw_s.1; have hw_z0 := hw_eq ▸ hw_s.2.2.2.2.2.1 n hn
  have hA_eq : odeNumA K γc γd g n z = -(φ0 (z + k * n) - φ0 (wPlus n + k * n)) := by
    have hw_A := hw_s.2.2.2.1 n
    rw [← hw_eq] at hw_A; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφP_cd (by linarith : z + k * n ≤ vPlus n + k * n)
    fun y hy ↦ hφP_d y ▸ hfP_bnd y (hw_z0.trans (by linarith [hy.1]))
  have hB_eq : odeDenPlus K γc γd f g n z = -(φP (vPlus n + k * n) - φP (z + k * n)) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenPlus_def, odeNumA_apply] at hv_B ⊢; dsimp [φP, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩



/-- Under `ODEBarrierHypotheses`, `δ < Cf` always holds strictly at `z0 = (id - g)⁻¹(0)`. -/
private theorem ODEBarrierHypotheses.delta_lt_Cf {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) : δ < Cf := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, _, hF_deriv, hFb_deriv, _⟩ := integrable_eff_props hf_cd hf_pos hf_int
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  have hM := hfM_bnd z0 le_rfl; have hP := hfP_bnd z0 le_rfl; have hg0 := (hg_bnd z0).1
  by_contra! hle
  have hf_sq : 0 < f z0 ^ 2 := sq_pos_of_pos (hf_pos z0)
  have hf_d := (hf_cd.differentiable one_ne_zero z0).hasDerivAt
  have hF_le := ((hF_deriv z0).fun_div hf_d (hf_pos z0).ne').deriv ▸
    (by linarith : deriv (fun u ↦ effCDF f u / f u) z0 ≤ 0)
  have hFb_ge := ((hFb_deriv z0).fun_div hf_d (hf_pos z0).ne').deriv ▸
    (by linarith : 0 ≤ deriv (fun u ↦ effSurvival f u / f u) z0)
  nlinarith [(div_le_iff₀ hf_sq).mp (by simpa using hF_le),
    (le_div_iff₀ hf_sq).mp (by simpa using hFb_ge), hF_pos z0, hFb_pos z0, hf_pos z0]

/-- Any `εv, εw ∈ (0, 1)` satisfying the two quadratic inequalities (`July26.tex:953-954`)
automatically satisfy `εv + εw < 1` (`July26.tex:956`). -/
private theorem eps_add_lt_one_of_odeEpsCond {K : ℕ} {γc γd δ Cg Cf εv εw : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hδ : 0 < δ) (hδCg : δ ≤ Cg) (hδCf : δ < Cf)
    (hεv : εv ∈ Set.Ioo 0 1) (hεw : εw ∈ Set.Ioo 0 1)
    (hCv : odeLowerEpsCond K γc γd δ Cf εv) (hCw : odeUpperEpsCond K γc γd δ Cg Cf εw) :
    εv + εw < 1 := by
  rw [odeLowerEpsCond_iff] at hCv; rw [odeUpperEpsCond_iff] at hCw
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  set a := γd + (K : ℝ) * γc; set b := ((K : ℝ) - 1) * γc; have hc : 0 < a := by positivity
  have h1w : (0 : ℝ) < 1 - εw := sub_pos.mpr hεw.2
  have hLHS : b * (εw / (1 - εw)) ≤ b * Cg * εw / (δ * (1 - εw)) := by
    rw [le_div_iff₀ (mul_pos hδ h1w), show b * (εw / (1 - εw)) * (δ * (1 - εw)) = b * δ * εw by
      field_simp [h1w.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδCg (by positivity)) hεw.1.le
  have hRHS : b * δ * (1 - εv) / (Cf * εv) < b * ((1 - εv) / εv) := by
    rw [show b * δ * (1 - εv) / (Cf * εv) = b * ((1 - εv) / εv) * (δ / Cf) by ring]
    exact mul_lt_of_lt_one_right (mul_pos (mul_pos hK1 hγc) (div_pos (sub_pos.mpr hεv.2) hεv.1))
      ((div_lt_one (hδ.trans hδCf)).mpr hδCf)
  have hratio' : εw / (1 - εw) < (1 - εv) / εv := lt_of_mul_lt_mul_left (by
    linarith [div_le_div_of_nonneg_left (mul_nonneg h1w.le hc.le) hδ hδCg,
      div_lt_div_of_pos_left (mul_pos hεw.1 hc) hδ hδCf,
      show (1 - εw) * a / δ + εw * a / δ = a / δ by ring]) (mul_nonneg hK1.le hγc.le)
  rw [div_lt_div_iff₀ h1w hεv.1] at hratio'; linarith

/-- Existence of the exact quadratic root `εv ∈ (0, 1)` solving `odeLowerEpsCond` with
equality (`\label{rem:recipe}(a)`, `July26.tex:953`). -/
private theorem exists_lower_eps_root {K : ℕ} {γc γd δ Cf : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    (hδ : 0 < δ) (hδ_lt : δ < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) (hCf : 0 < Cf) :
    ∃ εv ∈ Set.Ioo (0 : ℝ) 1,
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) = 0) ∧
      odeLowerEpsCond K γc γd δ Cf εv := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hk : 0 < (K : ℝ) * γc := mul_pos (by positivity) hγc
  set a := (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc; set b := ((K : ℝ) - 1) * γc * δ / Cf
  have ha : 0 < a := sub_pos.mpr ((lt_div_iff₀ hδ).mpr (by linarith [(lt_div_iff₀ hk).mp hδ_lt]))
  have hb : 0 < b := div_pos (mul_pos (mul_pos hK1 hγc) hδ) hCf
  have heq : (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
      ((K : ℝ) - 1) * γc * δ * (1 - b / (a + b)) / (Cf * (b / (a + b))) = 0 := by
    rw [show (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc = a from rfl,
      show ((K : ℝ) - 1) * γc * δ = b * Cf by dsimp [b]; field_simp [hCf.ne']]
    field_simp [ha.ne', hb.ne', hCf.ne']; ring
  exact ⟨b / (a + b), ⟨div_pos hb (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr
    (lt_add_of_pos_left b ha)⟩, heq, odeLowerEpsCond_iff.mpr heq.le⟩

private lemma convex_combo_strict_between {a b ε : ℝ} (hab : a < b) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    a < (1 - ε) * a + ε * b ∧ (1 - ε) * a + ε * b < b ∧
      a < (1 - ε) * b + ε * a ∧ (1 - ε) * b + ε * a < b := by
  have h1 := mul_pos hε.1 (sub_pos.mpr hab)
  have h2 := mul_pos (sub_pos.mpr hε.2) (sub_pos.mpr hab)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma lt_of_local_le_of_hasDerivAt {u v : ℝ → ℝ} {n u' v' : ℝ}
    (hle : u n ≤ v n) (hev : ∀ᶠ t in 𝓝 n, u t ≤ v t)
    (hu : u n = v n → HasDerivAt u u' n) (hv : u n = v n → HasDerivAt v v' n)
    (hne : u' ≠ v') : u n < v n := by
  refine hle.lt_of_ne fun heq ↦ hne ?_
  have hmin : IsLocalMin (fun t ↦ v t - u t) n :=
    hev.mono fun t ht ↦ by simp only [heq, sub_self, sub_nonneg]; exact ht
  linarith [hmin.hasDerivAt_eq_zero ((hv heq).sub (hu heq))]

private lemma ode_rhs_continuous (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) :
    Continuous (fun p : ℝ × ℝ ↦ odeNumA K γc γd g p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ odeDenMinus K γc γd f g p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ odeDenPlus K γc γd f g p.1 p.2) := by
  obtain ⟨_, _, hFc, hFbc, _⟩ := barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hlin : Continuous (fun p : ℝ × ℝ ↦ p.2 + (K : ℝ) * γc * p.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA : Continuous (fun p : ℝ × ℝ ↦ odeNumA K γc γd g p.1 p.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  refine ⟨hA,
    by simp only [odeDenMinus_def]; exact ((hFc.continuous.comp hlin).div
      (hf_cd.continuous.comp hlin) fun p ↦ (hf_pos _).ne').sub hA,
    by simp only [odeDenPlus_def]; exact (((hFbc.continuous.comp hlin).div
      (hf_cd.continuous.comp hlin) fun p ↦ (hf_pos _).ne').neg).sub hA⟩

private lemma ratio_band_bounds {cK δ Cg Cf v w εv εw z A B : ℝ}
    (hcK : 0 < cK) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf) (hvw : v < w)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hεw1 : εw < 1)
    (hz_low : (1 - εv) * v + εv * w ≤ z) (hz_high : z ≤ (1 - εw) * w + εw * v) (hzw : z < w)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v)) :
    cK * A / B ≤ cK * Cg * (1 - εv) / (δ * εv) ∧
      (0 < εw → cK * δ * εw / (Cf * (1 - εw)) ≤ cK * A / B) := by
  have hzv : v < z := (convex_combo_strict_between hvw hεv).1.trans_le hz_low
  have hwv : 0 < w - v := sub_pos.mpr hvw
  have hL : cK * δ * (w - z) / (Cf * (z - v)) ≤ cK * A / B := by
    simpa only [mul_assoc] using div_le_div₀
      (mul_nonneg hcK.le ((mul_nonneg hδ.le (sub_nonneg.mpr hzw.le)).trans hb.1))
      (mul_le_mul_of_nonneg_left hb.1 hcK.le) ((mul_pos hδ (sub_pos.mpr hzv)).trans_le hb.2.2.1)
      hb.2.2.2
  have hU : cK * A / B ≤ cK * Cg * (w - z) / (δ * (z - v)) := by
    simpa only [mul_assoc] using div_le_div₀
      (mul_nonneg hcK.le (mul_nonneg hCg.le (sub_nonneg.mpr hzw.le)))
      (mul_le_mul_of_nonneg_left hb.2.1 hcK.le) (mul_pos hδ (sub_pos.mpr hzv)) hb.2.2.1
  refine ⟨hU.trans ?_, fun hεw0 ↦ le_trans ?_ hL⟩
  · rw [show cK * Cg * (1 - εv) / (δ * εv) = cK * Cg * ((1 - εv) * (w - v)) /
        (δ * (εv * (w - v))) by field_simp [hwv.ne', hδ.ne', hεv.1.ne']]
    exact div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hεv.2.le) hwv.le))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_pos hδ (mul_pos hεv.1 hwv)) (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
  · rw [show cK * δ * εw / (Cf * (1 - εw)) = cK * δ * (εw * (w - v)) /
        (Cf * ((1 - εw) * (w - v))) by field_simp [hwv.ne', hCf.ne', (sub_pos.mpr hεw1).ne']]
    exact div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hzw.le))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_pos hCf (sub_pos.mpr hzv)) (mul_le_mul_of_nonneg_left (by linarith) hCf.le)

private lemma lower_eps_ratio_ineq {K : ℕ} {γc γd δ Cg Cf εv v w z A B v' w' : ℝ}
    (hcK : 0 < ((K : ℝ) - 1) * γc) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv) (hvw : v < w)
    (hz : z = (1 - εv) * v + εv * w)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v))
    (hv' : v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc)
    (hw' : w' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) :
    (1 - εv) * v' + εv * w' ≤ ((K : ℝ) - 1) * γc * A / B := by
  have hL := (ratio_band_bounds hcK hδ hCg hCf hvw hεv (sub_lt_self 1 hεv.1) hz.ge
    (by linarith) (hz ▸ (convex_combo_strict_between hvw hεv).2.1) hb).2 (sub_pos.mpr hεv.2)
  rw [sub_sub_cancel] at hL
  nlinarith [sub_nonneg.mpr hεv.2.le, hεv.1, odeLowerEpsCond_iff.mp hCv]

private lemma upper_eps_ratio_ineq {K : ℕ} {γc γd δ Cg Cf εw v w z A B w' v' : ℝ}
    (hcK : 0 < ((K : ℝ) - 1) * γc) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf)
    (hεw : εw ∈ Set.Ioo (0 : ℝ) 1) (hCw : odeUpperEpsCond K γc γd δ Cg Cf εw) (hvw : v < w)
    (hz : z = (1 - εw) * w + εw * v)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v))
    (hw' : (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ w')
    (hv' : (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v') :
    ((K : ℝ) - 1) * γc * A / B ≤ (1 - εw) * w' + εw * v' := by
  have h1w : 1 - εw ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hεw.2, sub_lt_self 1 hεw.1⟩
  have hU := (ratio_band_bounds hcK hδ hCg hCf hvw h1w hεw.2 (by linarith) hz.le
    (hz ▸ (convex_combo_strict_between hvw hεw).2.2.2) hb).1
  rw [sub_sub_cancel] at hU
  have hCw' := odeUpperEpsCond_iff.mp hCw; rw [mul_div_assoc, mul_div_assoc] at hCw'
  nlinarith [sub_nonneg.mpr hεw.2.le, hεw.1]

private lemma barrier_eps_setup {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf εv εw : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    0 < ((K : ℝ) - 1) * γc ∧ 0 ≤ εw ∧ εw < 1 ∧ εv + εw < 1 := by
  rcases (odeBarrierHypotheses_iff.mp hB) with ⟨hK, hγc, hγd, hδ, _, _, _, _, _, _, _, hg_bnd, _⟩
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  rcases hεwCond with rfl | ⟨hεw, hCw⟩
  · exact ⟨hcK, le_rfl, zero_lt_one, by linarith [hεv.2]⟩
  · exact ⟨hcK, hεw.1.le, hεw.2, eps_add_lt_one_of_odeEpsCond hK hγc hγd hδ
      ((hg_bnd 0).1.trans (hg_bnd 0).2) hB.delta_lt_Cf hεv hεw hCv hCw⟩

private lemma barrier_derivs_pack {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    (∀ n : ℝ, HasDerivAt (odeUpperMinus K γc γd g) (deriv (odeUpperMinus K γc γd g) n) n ∧
      (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ deriv (odeUpperMinus K γc γd g) n ∧
      deriv (odeUpperMinus K γc γd g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc ∧
      0 < deriv (odeUpperMinus K γc γd g) n) ∧
    (∀ n ≤ 0, HasDerivAt (odeLowerMinus K γc γd f g) (deriv (odeLowerMinus K γc γd f g) n) n ∧
      (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ deriv (odeLowerMinus K γc γd f g) n ∧
      deriv (odeLowerMinus K γc γd f g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) ∧
    (∀ n ≥ 0, HasDerivAt (odeUpperPlus K γc γd f g) (deriv (odeUpperPlus K γc γd f g) n) n ∧
      (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ deriv (odeUpperPlus K γc γd f g) n ∧
      deriv (odeUpperPlus K γc γd f g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) :=
  ⟨fun n ↦ let ⟨_, hd, h⟩ := (odeUpperMinus_props hB).2.2.2.2.2.2 n; hd.deriv ▸ ⟨hd, h⟩,
   fun n hn ↦ let ⟨_, hd, h⟩ := (odeLowerMinus_props hB).2.2.2 n hn; hd.deriv ▸ ⟨hd, h⟩,
   fun n hn ↦ let ⟨_, hd, h⟩ := (odeUpperPlus_props hB).2.2.2 n hn; hd.deriv ▸ ⟨hd, h⟩⟩

private lemma odeNumA_odeDenPlus_neg_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : 0 ≤ n)
    (hwz : odeLowerPlus K γc γd g n ≤ z) (hzv : z ≤ odeUpperPlus K γc γd f g n) :
    δ * (-odeLowerPlus K γc γd g n - -z) ≤ -odeNumA K γc γd g n z ∧
      -odeNumA K γc γd g n z ≤ Cg * (-odeLowerPlus K γc γd g n - -z) ∧
      δ * (-z - -odeUpperPlus K γc γd f g n) ≤ -odeDenPlus K γc γd f g n z ∧
      -odeDenPlus K γc γd f g n z ≤ Cf * (-z - -odeUpperPlus K γc γd f g n) :=
  let hb := odeNumA_odeDenPlus_bounds hB hn hwz hzv
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma alphaP_neg_eq (c A B : ℝ) : c * A / B = c * (-A) / (-B) :=
  (neg_div_neg_eq (c * A) B).symm.trans (by rw [mul_neg])


private lemma params_satisfies_barrier_hypotheses (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) :
    ∃ δ Cf : ℝ, ODEBarrierHypotheses M.K M.γc M.γd (dens M) (condMean M) δ 1 Cf := by
  have hfS := PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := posLogConcavePDF_scaledPDF (PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hf_lc : PosLogConcavePDF (dens M) := dens_eq_pdfConv hS.2.1 ▸ posLogConcavePDF_pdfConv hfS hfM
  have hf_cd : ContDiff ℝ 1 (dens M) := dens_eq_pdfConv hS.2.1 ▸ contDiff_pdfConv hfS hfM
  have hg_cd : ContDiff ℝ 1 (condMean M) := condMean_eq_condMeanConvPDF hS.2.1 ▸ contDiff_condMeanConvPDF hfS hfM
  have hg_pos : ∀ y, 0 < deriv (condMean M) y := fun y =>
    condMean_eq_condMeanConvPDF hS.2.1 ▸ deriv_pos_condMeanConvPDF hfS hfM y
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_one_sub_deriv_of_params M hS h21 h37
  let f := dens M; let g := condMean M
  obtain ⟨hF_pos, hFb_pos, _, _, _, _, hφM_cd, hφM_d, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_lc.pos hf_lc.integrable
  have hCg_le : (1 : ℝ) ≤ (M.γd + (M.K : ℝ) * M.γc) / ((M.K : ℝ) * M.γc) := by
    rw [one_le_div (by have := hS.1; have := hS.2.1; positivity)]; linarith [hS.2.2.1]
  obtain ⟨xStar, _, hleft, hright⟩ := hf_lc.exists_mode_rightDeriv
  have hf_diff := hf_cd.differentiable one_ne_zero
  have hdr (y : ℝ) : derivWithin f (Ioi y) y = deriv f y :=
    (hf_diff y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)
  let z0 := Function.invFun (fun u : ℝ => u - g u) 0
  let φM : ℝ → ℝ := fun u => effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u => -(effSurvival f u / f u) + u - g u
  have hne : (Icc (min xStar z0) (max xStar z0)).Nonempty := nonempty_Icc.mpr min_le_max
  obtain ⟨m₁, _, hm₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφM_cd).2.continuousOn
  obtain ⟨m₂, _, hm₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφP_cd).2.continuousOn
  have hd_S (y : ℝ) :=
    (hf_lc.hasDerivAt_survival y).fun_div (hf_diff y).hasDerivAt (hf_lc.pos y).ne'
  refine ⟨δ, max 2 (max (deriv φM m₁) (deriv φP m₂)), hS.1, hS.2.1, hS.2.2.1, hδ, zero_lt_one,
    by positivity, hf_cd, hg_cd, hf_lc.pos, hf_lc.integrable, hCg_le,
    fun y => ⟨hδ_le y, by linarith [hg_pos y]⟩,
    fun y => (by linarith [hg_pos y] : 1 - deriv g y < 1).trans_le hCg_le,
    fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · have hnn := hf_lc.deriv_cdf_div_nonneg hf_cd y
    simp only [← effCDF_def] at hnn; linarith [hδ_le y]
  · by_cases hyx : y < xStar
    · have hFd := hf_lc.deriv_cdf_div_eq hf_cd y; simp only [← effCDF_def] at hFd
      have hle1 : deriv (fun u => effCDF f u / f u) y ≤ 1 := by
        rw [hFd, div_le_one (sq_pos_of_pos (hf_lc.pos y))]
        nlinarith [(hF_pos y).le, show 0 ≤ deriv f y from hdr y ▸ hleft y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φM y ≤ deriv φM m₁ :=
        hm₁ ⟨(min_le_left _ _).trans (not_lt.mp hyx), hy.trans (le_max_right _ _)⟩
      exact (hφM_d y ▸ h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hnn := hf_lc.deriv_neg_survival_div_nonneg hf_cd y
    simp only [← effSurvival_def] at hnn
    have hd_S' : HasDerivAt (fun u => effSurvival f u / f u)
        ((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) y := hd_S y
    rw [hd_S'.fun_neg.deriv] at hnn
    rw [hd_S'.deriv]; linarith [hδ_le y]
  · by_cases hyx : xStar ≤ y
    · have hle1 : -deriv (fun u => effSurvival f u / f u) y ≤ 1 := by
        have hd_S' : HasDerivAt (fun u => effSurvival f u / f u)
            ((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) y := hd_S y
        rw [hd_S'.deriv, show -((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) =
          (f y ^ 2 + effSurvival f y * deriv f y) / f y ^ 2 by ring,
          div_le_one (sq_pos_of_pos (hf_lc.pos y))]
        nlinarith [(hFb_pos y).le, show deriv f y ≤ 0 from hdr y ▸ hright y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φP y ≤ deriv φP m₂ :=
        hm₂ ⟨(min_le_right _ _).trans hy, (not_le.mp hyx).le.trans (le_max_left _ _)⟩
      exact (hφP_d y ▸ h).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma lip_quotient_of_C1_z {a b : ℝ} (hab : a ≤ b) {v w : ℝ → ℝ}
    (hv_c : ContinuousOn v (Icc a b)) (hw_c : ContinuousOn w (Icc a b)) (hvw : ∀ t ∈ Icc a b, v t ≤ w t)
    {N D Nz Dz : ℝ × ℝ → ℝ}
    (hN_c : Continuous N) (hD_c : Continuous D) (hNz_c : Continuous Nz) (hDz_c : Continuous Dz)
    (hN_d : ∀ t z, HasDerivAt (fun y => N (t, y)) (Nz (t, z)) z)
    (hD_d : ∀ t z, HasDerivAt (fun y => D (t, y)) (Dz (t, z)) z)
    (hD_ne : ∀ t ∈ Icc a b, ∀ z, v t ≤ z → z ≤ w t → D (t, z) ≠ 0) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ Icc a b, ∀ z₁ z₂, v t ≤ z₁ → z₁ ≤ w t → v t ≤ z₂ → z₂ ≤ w t →
      |N (t, z₁) / D (t, z₁) - N (t, z₂) / D (t, z₂)| ≤ L * |z₁ - z₂| := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1}
  obtain ⟨vMin, _, hvMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hv_c
  obtain ⟨wMax, _, hwMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hw_c
  have hS_sub : S ⊆ Icc a b ×ˢ Icc (v vMin) (w wMax) := fun p hp =>
    ⟨hp.1, (hvMin hp.1).trans hp.2.1, hp.2.2.trans (hwMax hp.1)⟩
  have hS_cl : IsClosed S := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b} := isClosed_Icc.preimage continuous_fst
    have h2 : ContinuousOn (fun p : ℝ × ℝ => v p.1 - p.2) (Icc a b ×ˢ univ) :=
      (hv_c.comp continuousOn_fst fun p hp => hp.1).sub continuousOn_snd
    have h3 : ContinuousOn (fun p : ℝ × ℝ => p.2 - w p.1) (Icc a b ×ˢ univ) :=
      continuousOn_snd.sub (hw_c.comp continuousOn_fst fun p hp => hp.1)
    have hcl2 := h2.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) (isClosed_Iic (a := (0 : ℝ)))
    have hcl3 := h3.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) (isClosed_Iic (a := (0 : ℝ)))
    have heq : S = ((Icc a b ×ˢ univ) ∩ (fun p : ℝ × ℝ => v p.1 - p.2) ⁻¹' Iic 0) ∩
        ((Icc a b ×ˢ univ) ∩ (fun p : ℝ × ℝ => p.2 - w p.1) ⁻¹' Iic 0) := by
      ext p; simp [S]; tauto
    rw [heq]; exact hcl2.inter hcl3
  have hS_comp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_cl hS_sub
  have hS_ne : S.Nonempty := ⟨(a, v a), ⟨le_rfl, hab⟩, le_rfl, hvw a ⟨le_rfl, hab⟩⟩
  let derivZ : ℝ × ℝ → ℝ := fun p => (Nz p * D p - N p * Dz p) / D p ^ 2
  have hderivZ_c : ContinuousOn (fun p => |derivZ p|) S :=
    ((((hNz_c.mul hD_c).sub (hN_c.mul hDz_c)).continuousOn.div (hD_c.pow 2).continuousOn
      fun p hp => pow_ne_zero 2 (hD_ne p.1 hp.1 p.2 hp.2.1 hp.2.2)).abs)
  obtain ⟨pM, _, hpM⟩ := hS_comp.exists_isMaxOn hS_ne hderivZ_c
  refine ⟨|derivZ pM|, abs_nonneg _, fun t ht z₁ z₂ h1a h1b h2a h2b => ?_⟩
  have hstep : ∀ x y, v t ≤ x → x ≤ y → y ≤ w t → |N (t, y) / D (t, y) - N (t, x) / D (t, x)| ≤ |derivZ pM| * (y - x) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hd_on : ∀ z ∈ Icc x y, HasDerivAt (fun u => N (t, u) / D (t, u)) (derivZ (t, z)) z := fun z hz =>
      (hN_d t z).fun_div (hD_d t z) (hD_ne t ht z (hx.trans hz.1) (hz.2.trans hy))
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (fun u => N (t, u) / D (t, u)) hlt
      (fun z hz => (hd_on z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd_on z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
    have hξ_mem : (t, ξ) ∈ S := ⟨ht, hx.trans hξ.1.le, hξ.2.le.trans hy⟩
    rw [(hd_on ξ (Ioo_subset_Icc_self hξ)).deriv] at hξ_eq
    have hdiff : N (t, y) / D (t, y) - N (t, x) / D (t, x) = derivZ (t, ξ) * (y - x) := by
      have := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm; linarith
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hpM hξ_mem) (sub_nonneg.mpr hxy)
  rcases le_total z₁ z₂ with h12 | h21
  · rw [abs_sub_comm (N (t, z₁) / D (t, z₁)), abs_sub_comm z₁, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hstep z₁ z₂ h1a h12 h2b
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hstep z₂ z₁ h2a h21 h1b


private lemma integrable_eff_derivs {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧
      (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma deriv_nonneg_of_strictMonoOn {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsm : StrictMonoOn p s) (hcd : ContDiffOn ℝ 1 p s) {n : ℝ} (hn : n ∈ s) :
    0 ≤ deriv p n := by
  have hd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hn)).hasDerivAt
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono n (s := Ioi n) fun _ hx ↦ ne_of_gt hx)
  refine ge_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds hn), self_mem_nhdsWithin] with x hxs hxn
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hsm hn hxs hxn).le) (sub_pos.mpr hxn).le

private lemma exists_zero_limits_of_strictMonoOn {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ)) :
    ∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P := by
  let p0M := sSup (p '' Iio 0); let p0P := sInf (p '' Ioi 0)
  have hneM : (p '' Iio 0).Nonempty := ⟨p (-1), -1, by norm_num, rfl⟩
  have hneP : (p '' Ioi 0).Nonempty := ⟨p 1, 1, by norm_num, rfl⟩
  have hbddM : BddAbove (p '' Iio 0) := ⟨p 1, by
    rintro _ ⟨x, hx, rfl⟩; exact (hsm (ne_of_lt hx) one_ne_zero (hx.trans zero_lt_one)).le⟩
  have hbddP : BddBelow (p '' Ioi 0) := ⟨p (-1), by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsm (by norm_num) (ne_of_gt hx) ((by norm_num : (-1 : ℝ) < 0).trans hx)).le⟩
  refine ⟨p0M, p0P, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, csSup_le hneM ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup hneM ha
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    exact hax.trans (hsm (ne_of_lt hx) (ne_of_lt ht.2) ht.1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (le_csSup hbddM ⟨t, ht, rfl⟩).trans_lt hb
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (csInf_le hbddP ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxb⟩ := exists_lt_of_csInf_lt hneP hb
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact (hsm (ne_of_gt ht.1) (ne_of_gt hx) ht.2).trans hxb
  · rintro _ ⟨x, hx, rfl⟩; refine le_csInf hneP ?_
    rintro _ ⟨y, hy, rfl⟩; exact (hsm (ne_of_lt hx) (ne_of_gt hy) (hx.trans hy)).le

private lemma hasDerivAt_odeSol_minus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : n < 0) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenMinus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, hM, _⟩
  rw [← (hM n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne)).hasDerivAt

private lemma hasDerivAt_odeSol_plus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : 0 < n) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenPlus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, _, hP⟩
  rw [← (hP n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne')).hasDerivAt

private lemma hasDerivAt_odeNumA_z (K : ℕ) (γc γd : ℝ) {g : ℝ → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (t z : ℝ) :
    HasDerivAt (fun y ↦ odeNumA K γc γd g t y) (-1 + deriv g (z + (K : ℝ) * γc * t)) z := by
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hd : HasDerivAt (fun y ↦ γd * t - y + g (y + (K : ℝ) * γc * t))
      (0 - 1 + deriv g (z + (K : ℝ) * γc * t) * 1) z :=
    ((hasDerivAt_const z (γd * t)).fun_sub (hasDerivAt_id z)).fun_add
      ((hg_cd.differentiable one_ne_zero _).hasDerivAt.comp z h1)
  exact (show (fun y ↦ odeNumA K γc γd g t y) = fun y ↦ γd * t - y + g (y + (K : ℝ) * γc * t)
    from funext fun _ ↦ odeNumA_apply _ _ _ _ _ _).symm ▸ hd.congr_deriv (by ring)

private lemma hasDerivAt_odeDenMinus_z (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) (t z : ℝ) :
    HasDerivAt (fun y ↦ odeDenMinus K γc γd f g t y)
      (1 + deriv (fun u ↦ effCDF f u / f u) (z + (K : ℝ) * γc * t) -
        deriv g (z + (K : ℝ) * γc * t)) z := by
  obtain ⟨_, _, hFd, _, _, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hq : HasDerivAt (fun u ↦ effCDF f u / f u)
      (deriv (fun u ↦ effCDF f u / f u) (z + (K : ℝ) * γc * t)) (z + (K : ℝ) * γc * t) :=
    ((hFd _).fun_div (hf_cd.differentiable one_ne_zero _).hasDerivAt
      (hf_pos _).ne').differentiableAt.hasDerivAt
  have hd := (hq.comp z h1).fun_sub (hasDerivAt_odeNumA_z K γc γd hg_cd t z)
  exact (show (fun y ↦ odeDenMinus K γc γd f g t y) =
      fun y ↦ effCDF f (y + (K : ℝ) * γc * t) / f (y + (K : ℝ) * γc * t) -
        odeNumA K γc γd g t y from funext fun _ ↦ odeDenMinus_def _ _ _ _ _ _ _).symm ▸
    hd.congr_deriv (by ring)

private lemma hasDerivAt_odeDenPlus_z (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) (t z : ℝ) :
    HasDerivAt (fun y ↦ odeDenPlus K γc γd f g t y)
      (1 - deriv (fun u ↦ effSurvival f u / f u) (z + (K : ℝ) * γc * t) -
        deriv g (z + (K : ℝ) * γc * t)) z := by
  obtain ⟨_, _, _, hFbd, _, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hq0 := (hFbd (z + (K : ℝ) * γc * t)).fun_div
    (hf_cd.differentiable one_ne_zero _).hasDerivAt (hf_pos _).ne'
  have hq : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
      (-deriv (fun u ↦ effSurvival f u / f u) (z + (K : ℝ) * γc * t)) (z + (K : ℝ) * γc * t) :=
    hq0.deriv ▸ hq0.fun_neg
  have hd := (hq.comp z h1).fun_sub (hasDerivAt_odeNumA_z K γc γd hg_cd t z)
  exact (show (fun y ↦ odeDenPlus K γc γd f g t y) =
      fun y ↦ -(effSurvival f (y + (K : ℝ) * γc * t) / f (y + (K : ℝ) * γc * t)) -
        odeNumA K γc γd g t y from funext fun _ ↦ odeDenPlus_def _ _ _ _ _ _ _).symm ▸
    hd.congr_deriv (by ring)

private lemma mvt_upper_of_hasDerivAt {φ φ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hle : ∀ x ∈ Ioo a b, φ' x ≤ M) : φ b - φ a ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope φ hlt hc fun x hx ↦
    (hd x hx).differentiableAt.differentiableWithinAt
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm, (hd ξ hξ).deriv]
  exact mul_le_mul_of_nonneg_right (hle ξ hξ) (sub_nonneg.mpr hab)


private lemma exists_left_sol_between_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
    let αM := fun n z => ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenMinus K γc γd f g n z
    ∃ pM : ℝ → ℝ, ContinuousOn pM (Set.Iic 0) ∧ StrictMonoOn pM (Set.Iic 0) ∧
      (∀ n ≤ 0, (1 - εv) * v n + εv * w n ≤ pM n ∧ pM n ≤ (1 - εw) * w n + εw * v n ∧
        v n < pM n) ∧
      (∀ n < 0, pM n < w n ∧ HasDerivAt pM (αM n (pM n)) n ∧
        0 < αM n (pM n) ∧ odeDenMinus K γc γd f g n (pM n) ≠ 0) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, _, hsum⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, hBM_cont, _⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  obtain ⟨hw_d, hv_d, _⟩ := barrier_derivs_pack hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let vEps : ℝ → ℝ := fun n => (1 - εv) * v n + εv * w n
  let wEps : ℝ → ℝ := fun n => (1 - εw) * w n + εw * v n
  let αM (n z : ℝ) := ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenMinus K γc γd f g n z
  have hvEps_c : ContinuousOn vEps (Iic 0) :=
    (continuousOn_const.mul hv_s.2.1).add (continuousOn_const.mul hw_s.2.2.1.continuousOn)
  have hwEps_c : ContinuousOn wEps (Iic 0) :=
    (continuousOn_const.mul hw_s.2.2.1.continuousOn).add (continuousOn_const.mul hv_s.2.1)
  have hvwEps : ∀ n ≤ 0, vEps n ≤ wEps n := fun n hn => by
    dsimp [vEps, wEps]; nlinarith [hsum, (hv_s.2.2.1 n hn).1]
  have hD_ne : ∀ n ≤ 0, ∀ z, vEps n ≤ z → z ≤ wEps n → odeDenMinus K γc γd f g n z ≠ 0 := fun n hn z h1 h2 =>
    let hg := (hv_s.2.2.1 n hn).1
    let hv_lt := (convex_combo_strict_between hg hεv).1.trans_le h1
    (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr hv_lt)) (odeNumA_odeDenMinus_bounds hB hn
      hv_lt.le (h2.trans (by dsimp [wEps]; nlinarith [hεw0, hg]))).2.2.1).ne'
  have hαM_cont : ContinuousOn (Function.uncurry αM)
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ vEps p.1 ≤ p.2 ∧ p.2 ≤ wEps p.1} :=
    (continuousOn_const.mul hA_cont.continuousOn).div hBM_cont.continuousOn fun p hp =>
      hD_ne p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hαM_lip : ∀ N : ℕ, ∃ L ≥ 0, ∀ n ∈ Icc (-(N : ℝ)) 0, ∀ z₁ z₂,
      vEps n ≤ z₁ → z₁ ≤ wEps n → vEps n ≤ z₂ → z₂ ≤ wEps n → |αM n z₁ - αM n z₂| ≤ L * |z₁ - z₂| := fun N => by
    obtain ⟨_, _, _, _, hFc_cd, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
    have hq_cd : ContDiff ℝ 1 (fun u => effCDF f u / f u) := hFc_cd.div hf_cd fun u => (hf_pos u).ne'
    have harg_c : Continuous (fun p : ℝ × ℝ => p.2 + (K : ℝ) * γc * p.1) :=
      continuous_snd.add (continuous_const.mul continuous_fst)
    exact lip_quotient_of_C1_z (by linarith : -(N : ℝ) ≤ 0)
      (hvEps_c.mono fun t ht => ht.2) (hwEps_c.mono fun t ht => ht.2)
      (fun t ht => hvwEps t ht.2)
      (N := fun p => ((K : ℝ) - 1) * γc * odeNumA K γc γd g p.1 p.2)
      (D := fun p => odeDenMinus K γc γd f g p.1 p.2)
      (Nz := fun p => ((K : ℝ) - 1) * γc * (-1 + deriv g (p.2 + (K : ℝ) * γc * p.1)))
      (Dz := fun p => 1 + deriv (fun u => effCDF f u / f u) (p.2 + (K : ℝ) * γc * p.1) -
        deriv g (p.2 + (K : ℝ) * γc * p.1))
      (continuous_const.mul hA_cont) hBM_cont
      (continuous_const.mul (continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp harg_c)))
      ((continuous_const.add ((contDiff_one_iff_deriv.mp hq_cd).2.comp harg_c)).sub
        ((contDiff_one_iff_deriv.mp hg_cd).2.comp harg_c))
      (fun t z => (hasDerivAt_odeNumA_z K γc γd hg_cd t z).const_mul (((K : ℝ) - 1) * γc))
      (fun t z => hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int t z)
      (fun t ht z h1 h2 => hD_ne t ht.2 z h1 h2)
  have hvEps_hd : ∀ n < 0, HasDerivAt vEps ((1 - εv) * deriv v n + εv * deriv w n) n := fun n hn =>
    ((hv_d n hn.le).1.const_mul (1 - εv)).add ((hw_d n).1.const_mul εv)
  have hwEps_hd : ∀ n < 0, HasDerivAt wEps ((1 - εw) * deriv w n + εw * deriv v n) n := fun n hn =>
    ((hw_d n).1.const_mul (1 - εw)).add ((hv_d n hn.le).1.const_mul εw)
  obtain ⟨pM, hpM_cont, hpM_btw, hpM_deriv⟩ :=
    exists_ode_Iic_between_of_forward (v := vEps) (w := wEps) (F := Function.uncurry αM)
      hvEps_c hwEps_c
      (fun n hn => by rw [(hvEps_hd n hn).deriv]; exact hvEps_hd n hn)
      (fun n hn => by rw [(hwEps_hd n hn).deriv]; exact hwEps_hd n hn)
      hvwEps hαM_cont hαM_lip
      (fun n hn' => by
        rw [(hvEps_hd n hn').deriv]
        let hg := (hv_s.2.2.1 n hn'.le).1
        let ⟨hv_lt, hw_gt, _⟩ := convex_combo_strict_between hg hεv
        exact lower_eps_ratio_ineq hcK hδ hCg hCf hεv hCv hg rfl
          (odeNumA_odeDenMinus_bounds hB hn'.le hv_lt.le hw_gt.le) (hv_d n hn'.le).2.2
          (hw_d n).2.2.1)
      (fun n hn' => by
        rw [(hwEps_hd n hn').deriv]
        rcases hεwCond with rfl | ⟨hεw, hCw⟩
        · dsimp [Function.uncurry, αM, wEps]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hw_s.2.2.2.1 n, mul_zero, zero_div]; exact (hw_d n).2.2.2.le
        · let hg := (hv_s.2.2.1 n hn'.le).1
          let ⟨_, _, hv_lt, hw_gt⟩ := convex_combo_strict_between hg hεw
          exact upper_eps_ratio_ineq hcK hδ hCg hCf hεw hCw hg rfl
            (odeNumA_odeDenMinus_bounds hB hn'.le hv_lt.le hw_gt.le) (hw_d n).2.1
            (hv_d n hn'.le).2.1)
  have hpM_lt_w : ∀ n < 0, pM n < w n := fun n hn => by
    rcases hεwCond with rfl | ⟨hεw, _⟩
    · have hle : ∀ t ≤ 0, pM t ≤ w t := fun t ht =>
        (hpM_btw t ht).2.trans (by dsimp [wEps]; linarith)
      exact lt_of_local_le_of_hasDerivAt (u' := 0) (hle n hn.le) (Eventually.mono
        (Iio_mem_nhds hn) fun t ht => hle t ht.le) (fun h => (hpM_deriv n hn).congr_deriv
        (by dsimp [Function.uncurry, αM]; rw [h, hw_s.2.2.2.1 n, mul_zero, zero_div])) (fun _ => (hw_d n).1)
        (hw_d n).2.2.2.ne
    · exact (hpM_btw n hn.le).2.trans_lt
        (convex_combo_strict_between (hv_s.2.2.1 n hn.le).1 hεw).2.2.2
  have hv_lt_pM : ∀ n ≤ 0, v n < pM n := fun n hn =>
    (convex_combo_strict_between (hv_s.2.2.1 n hn).1 hεv).1.trans_le (hpM_btw n hn).1
  have hpM_pos : ∀ n < 0, 0 < αM n (pM n) ∧ odeDenMinus K γc γd f g n (pM n) ≠ 0 := fun n hn =>
    let hb := odeNumA_odeDenMinus_bounds hB hn.le (hv_lt_pM n hn.le).le (hpM_lt_w n hn).le
    let hD := lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hv_lt_pM n hn.le))) hb.2.2.1
    ⟨div_pos (mul_pos hcK (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hpM_lt_w n hn))) hb.1)) hD,
      hD.ne'⟩
  exact ⟨pM, hpM_cont, strictMonoOn_of_deriv_pos (convex_Iic 0) hpM_cont fun n hn => by
      rw [interior_Iic] at hn; rw [(hpM_deriv n hn).deriv]; exact (hpM_pos n hn).1,
    fun n hn => ⟨(hpM_btw n hn).1, (hpM_btw n hn).2, hv_lt_pM n hn⟩,
    fun n hn => ⟨hpM_lt_w n hn, hpM_deriv n hn, hpM_pos n hn⟩⟩

private lemma exists_right_sol_between_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
    let αP := fun n z => ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenPlus K γc γd f g n z
    ∃ pP : ℝ → ℝ, ContinuousOn pP (Set.Ici 0) ∧ StrictMonoOn pP (Set.Ici 0) ∧
      (∀ n ≥ 0, (1 - εw) * wPlus n + εw * vPlus n ≤ pP n ∧
        pP n ≤ (1 - εv) * vPlus n + εv * wPlus n ∧ pP n < vPlus n) ∧
      (∀ n > 0, wPlus n < pP n ∧ HasDerivAt pP (αP n (pP n)) n ∧
        0 < αP n (pP n) ∧ odeDenPlus K γc γd f g n (pP n) ≠ 0) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, _, hsum⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, _, hBP_cont⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hvP_s := odeUpperPlus_props hB
  obtain ⟨hw_d, _, hvP_d⟩ := barrier_derivs_pack hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  have hwP_eq : wPlus = odeUpperMinus K γc γd g := hw_s.1
  let wPlusEps : ℝ → ℝ := fun n => (1 - εw) * wPlus n + εw * vPlus n
  let vPlusEps : ℝ → ℝ := fun n => (1 - εv) * vPlus n + εv * wPlus n
  let αP (n z : ℝ) := ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenPlus K γc γd f g n z
  have hwP_c : Continuous wPlus := hwP_eq ▸ hw_s.2.2.1
  have hwPlusEps_c : ContinuousOn wPlusEps (Ici 0) :=
    (continuousOn_const.mul hwP_c.continuousOn).add (continuousOn_const.mul hvP_s.2.1)
  have hvPlusEps_c : ContinuousOn vPlusEps (Ici 0) :=
    (continuousOn_const.mul hvP_s.2.1).add (continuousOn_const.mul hwP_c.continuousOn)
  have hvwPlusEps : ∀ n ≥ 0, wPlusEps n ≤ vPlusEps n := fun n hn => by
    dsimp [wPlusEps, vPlusEps]; nlinarith [hsum, (hvP_s.2.2.1 n hn).1]
  have hD_ne : ∀ n ≥ 0, ∀ z, wPlusEps n ≤ z → z ≤ vPlusEps n → odeDenPlus K γc γd f g n z ≠ 0 := fun n hn z h1 h2 =>
    let hgap := (hvP_s.2.2.1 n hn).1
    let hw_le : wPlus n ≤ z := by dsimp [wPlusEps] at h1; nlinarith [hεw0, hgap, h1]
    let hv_gt := h2.trans_lt (convex_combo_strict_between hgap hεv).2.2.2
    ((odeNumA_odeDenPlus_bounds hB hn hw_le hv_gt.le).2.2.2.trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (sub_pos.mpr hv_gt))).ne
  have hαP_cont : ContinuousOn (Function.uncurry αP)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ wPlusEps p.1 ≤ p.2 ∧ p.2 ≤ vPlusEps p.1} :=
    (continuousOn_const.mul hA_cont.continuousOn).div hBP_cont.continuousOn fun p hp =>
      hD_ne p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hαP_lip : ∀ N : ℕ, ∃ L ≥ 0, ∀ n ∈ Icc 0 (N : ℝ), ∀ z₁ z₂,
      wPlusEps n ≤ z₁ → z₁ ≤ vPlusEps n → wPlusEps n ≤ z₂ → z₂ ≤ vPlusEps n →
      |αP n z₁ - αP n z₂| ≤ L * |z₁ - z₂| := fun N => by
    obtain ⟨_, _, _, _, _, hFbc_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
    have hq_cd : ContDiff ℝ 1 (fun u => effSurvival f u / f u) := hFbc_cd.div hf_cd fun u => (hf_pos u).ne'
    have harg_c : Continuous (fun p : ℝ × ℝ => p.2 + (K : ℝ) * γc * p.1) :=
      continuous_snd.add (continuous_const.mul continuous_fst)
    exact lip_quotient_of_C1_z (Nat.cast_nonneg N)
      (hwPlusEps_c.mono fun t ht => ht.1) (hvPlusEps_c.mono fun t ht => ht.1)
      (fun t ht => hvwPlusEps t ht.1)
      (N := fun p => ((K : ℝ) - 1) * γc * odeNumA K γc γd g p.1 p.2)
      (D := fun p => odeDenPlus K γc γd f g p.1 p.2)
      (Nz := fun p => ((K : ℝ) - 1) * γc * (-1 + deriv g (p.2 + (K : ℝ) * γc * p.1)))
      (Dz := fun p => 1 - deriv (fun u => effSurvival f u / f u) (p.2 + (K : ℝ) * γc * p.1) -
        deriv g (p.2 + (K : ℝ) * γc * p.1))
      (continuous_const.mul hA_cont) hBP_cont
      (continuous_const.mul (continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp harg_c)))
      ((continuous_const.sub ((contDiff_one_iff_deriv.mp hq_cd).2.comp harg_c)).sub
        ((contDiff_one_iff_deriv.mp hg_cd).2.comp harg_c))
      (fun t z => (hasDerivAt_odeNumA_z K γc γd hg_cd t z).const_mul (((K : ℝ) - 1) * γc))
      (fun t z => hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int t z)
      (fun t ht z h1 h2 => hD_ne t ht.1 z h1 h2)
  have hwPlusEps_hd : ∀ n > 0, HasDerivAt wPlusEps ((1 - εw) * deriv wPlus n + εw * deriv vPlus n) n := fun n hn =>
    ((hwP_eq ▸ (hw_d n).1).const_mul (1 - εw)).add ((hvP_d n hn.le).1.const_mul εw)
  have hvPlusEps_hd : ∀ n > 0, HasDerivAt vPlusEps ((1 - εv) * deriv vPlus n + εv * deriv wPlus n) n := fun n hn =>
    ((hvP_d n hn.le).1.const_mul (1 - εv)).add ((hwP_eq ▸ (hw_d n).1).const_mul εv)
  obtain ⟨pP, hpP_cont, hpP_btw, hpP_deriv⟩ :=
    exists_ode_Ici_between_of_backward (v := wPlusEps) (w := vPlusEps) (F := Function.uncurry αP)
      hwPlusEps_c hvPlusEps_c
      (fun n hn => by rw [(hwPlusEps_hd n hn).deriv]; exact hwPlusEps_hd n hn)
      (fun n hn => by rw [(hvPlusEps_hd n hn).deriv]; exact hvPlusEps_hd n hn)
      hvwPlusEps hαP_cont hαP_lip
      (fun n hn' => by
        rw [(hwPlusEps_hd n hn').deriv]
        rcases hεwCond with rfl | ⟨hεw, hCw⟩
        · dsimp [Function.uncurry, αP, wPlusEps]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hwP_eq, hw_s.2.2.2.1 n, mul_zero, zero_div]; exact (hw_d n).2.2.2.le
        · let hgap := (hvP_s.2.2.1 n hn'.le).1
          let ⟨hw_gt, hv_gt, _⟩ := convex_combo_strict_between hgap hεw
          dsimp [Function.uncurry, αP]; rw [alphaP_neg_eq]
          exact upper_eps_ratio_ineq hcK hδ hCg hCf hεw hCw (neg_lt_neg hgap) (by ring)
            (odeNumA_odeDenPlus_neg_bounds hB hn'.le hw_gt.le hv_gt.le)
            (hwP_eq ▸ (hw_d n).2.1) (hvP_d n hn'.le).2.1)
      (fun n hn' => by
        rw [(hvPlusEps_hd n hn').deriv]
        let hgap := (hvP_s.2.2.1 n hn'.le).1
        let ⟨_, _, hw_gt, hv_gt⟩ := convex_combo_strict_between hgap hεv
        dsimp [Function.uncurry, αP]; rw [alphaP_neg_eq]
        exact lower_eps_ratio_ineq hcK hδ hCg hCf hεv hCv (neg_lt_neg hgap) (by ring)
          (odeNumA_odeDenPlus_neg_bounds hB hn'.le hw_gt.le hv_gt.le) (hvP_d n hn'.le).2.2
          (hwP_eq ▸ (hw_d n).2.2.1))
  have hwP_lt_pP : ∀ n > 0, wPlus n < pP n := fun n hn => by
    rcases hεwCond with rfl | ⟨hεw, _⟩
    · have hle : ∀ t ≥ 0, wPlus t ≤ pP t := fun t ht =>
        (by dsimp [wPlusEps]; linarith : wPlus t ≤ wPlusEps t).trans (hpP_btw t ht).1
      exact lt_of_local_le_of_hasDerivAt (v' := 0) (hle n hn.le) (Eventually.mono
        (Ioi_mem_nhds hn) fun t ht => hle t ht.le) (fun _ => hwP_eq ▸ (hw_d n).1)
        (fun h => (hpP_deriv n hn).congr_deriv (by
          dsimp [Function.uncurry, αP]; rw [← h, hwP_eq, hw_s.2.2.2.1 n, mul_zero, zero_div])) (hw_d n).2.2.2.ne'
    · exact (convex_combo_strict_between (hvP_s.2.2.1 n hn.le).1 hεw).1.trans_le
        (hpP_btw n hn.le).1
  have hpP_lt_vP : ∀ n ≥ 0, pP n < vPlus n := fun n hn =>
    (hpP_btw n hn).2.trans_lt (convex_combo_strict_between (hvP_s.2.2.1 n hn).1 hεv).2.2.2
  have hpP_pos : ∀ n > 0, 0 < αP n (pP n) ∧ odeDenPlus K γc γd f g n (pP n) ≠ 0 := fun n hn =>
    let hb := odeNumA_odeDenPlus_bounds hB hn.le (hwP_lt_pP n hn).le (hpP_lt_vP n hn.le).le
    let hD : odeDenPlus K γc γd f g n (pP n) < 0 := by
      linarith [mul_pos hδ (sub_pos.mpr (hpP_lt_vP n hn.le)), hb.2.2.2]
    ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcK (by
      linarith [mul_pos hδ (sub_pos.mpr (hwP_lt_pP n hn)), hb.2.1])) hD, hD.ne⟩
  exact ⟨pP, hpP_cont, strictMonoOn_of_deriv_pos (convex_Ici 0) hpP_cont fun n hn => by
      rw [interior_Ici] at hn; rw [(hpP_deriv n hn).deriv]; exact (hpP_pos n hn).1,
    fun n hn => ⟨(hpP_btw n hn).1, (hpP_btw n hn).2, hpP_lt_vP n hn⟩,
    fun n hn => ⟨hwP_lt_pP n hn, hpP_deriv n hn, hpP_pos n hn⟩⟩


private lemma contDiffOn_ode_branch {s : Set ℝ} (hs_open : IsOpen s) {c : ℝ}
    {N D : ℝ × ℝ → ℝ} (hN : Continuous N) (hD : Continuous D) {p : ℝ → ℝ}
    (hp_c : ContinuousOn p s) (hD0 : ∀ n ∈ s, D (n, p n) ≠ 0)
    (hp_d : ∀ n ∈ s, HasDerivAt p (c * N (n, p n) / D (n, p n)) n) : ContDiffOn ℝ 1 p s :=
  (contDiffOn_one_iff_derivWithin hs_open.uniqueDiffOn).mpr
    ⟨fun n hn ↦ (hp_d n hn).differentiableAt.differentiableWithinAt,
     (((continuousOn_const (c := c)).mul (hN.comp_continuousOn (continuousOn_id.prodMk hp_c))).div
       (hD.comp_continuousOn (continuousOn_id.prodMk hp_c)) hD0).congr fun n hn ↦ by
       rw [derivWithin_of_isOpen hs_open hn, (hp_d n hn).deriv]; rfl⟩

/-- Core barrier existence theorem on `ℝ \ {0}` (`\label{thm:ODE}`, `July26.tex:948-1072`)
supporting both `εw = 0` (`Cg = 1` when `γd = 0`) and `εw ∈ (0, 1)` satisfying
`odeUpperEpsCond` (yielding uniform derivative bounds and `±∞` limits). -/
private theorem exists_oligopolyODESol_of_barrier_with_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, (1 - εv) * odeLowerMinus K γc γd f g n + εv * odeUpperMinus K γc γd g n ≤ p n ∧
        p n ≤ (1 - εw) * odeUpperMinus K γc γd g n + εw * odeLowerMinus K γc γd f g n ∧
        odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, (1 - εw) * odeLowerPlus K γc γd g n + εw * odeUpperPlus K γc γd f g n ≤ p n ∧
        p n ≤ (1 - εv) * odeUpperPlus K γc γd f g n + εv * odeLowerPlus K γc γd g n ∧
        odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∀ n ∈ ({0}ᶜ : Set ℝ),
        0 < deriv p n ∧ deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
        εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
      (0 < εw →
        (∀ n ∈ ({0}ᶜ : Set ℝ), ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n) ∧
        Tendsto p atBot atBot ∧ Tendsto p atTop atTop) := by
  classical
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, hεw1, _⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, hBM_cont, hBP_cont⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  obtain ⟨pM, hpM_c, hpM_sm, hpM_b, hpM_d⟩ := exists_left_sol_between_eps hB hεv hCv hεwCond
  obtain ⟨pP, hpP_c, hpP_sm, hpP_b, hpP_d⟩ := exists_right_sol_between_eps hB hεv hCv hεwCond
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB; let cK := ((K : ℝ) - 1) * γc
  let p : ℝ → ℝ := fun n ↦ if n < 0 then pM n else if 0 < n then pP n else (pM 0 + pP 0) / 2
  have hpM_eq : ∀ n < 0, p n = pM n := fun _ hn ↦ by simp [p, hn]
  have hpP_eq : ∀ n > 0, p n = pP n := fun _ hn ↦ by simp [p, hn.not_gt, hn]
  have hp_dM : ∀ n < 0, HasDerivAt p (cK * odeNumA K γc γd g n (p n) /
      odeDenMinus K γc γd f g n (p n)) n := fun n hn ↦ hpM_eq n hn ▸
    (hpM_d n hn).2.1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hn) hpM_eq)
  have hp_dP : ∀ n > 0, HasDerivAt p (cK * odeNumA K γc γd g n (p n) /
      odeDenPlus K γc γd f g n (p n)) n := fun n hn ↦ hpP_eq n hn ▸
    (hpP_d n hn).2.1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hn) hpP_eq)
  have hpM0_le_hpP0 : pM 0 ≤ pP 0 := by
    have h1 := (hpM_b 0 le_rfl).2.1; have h2 := (hpP_b 0 le_rfl).1
    have h3 := (hvP_s.2.2.1 0 le_rfl).1; rw [hw_s.1] at h2 h3
    nlinarith [hεw0, (hv_s.2.2.1 0 le_rfl).1]
  have hp_sm : StrictMonoOn p ({0}ᶜ) := fun n₁ hn₁ n₂ hn₂ hlt ↦ by
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₁) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₂) with h₂ | h₂
    · rw [hpM_eq n₁ h₁, hpM_eq n₂ h₂]; exact hpM_sm h₁.le h₂.le hlt
    · rw [hpM_eq n₁ h₁, hpP_eq n₂ h₂]
      exact (hpM_sm h₁.le (mem_Iic.mpr le_rfl) h₁).trans_le (hpM0_le_hpP0.trans (hpP_sm (mem_Ici.mpr le_rfl) h₂.le h₂).le)
    · linarith
    · rw [hpP_eq n₁ h₁, hpP_eq n₂ h₂]; exact hpP_sm h₁.le h₂.le hlt
  have hp_cdM : ContDiffOn ℝ 1 p (Iio 0) := contDiffOn_ode_branch isOpen_Iio hA_cont hBM_cont
    ((hpM_c.mono Iio_subset_Iic_self).congr hpM_eq) (fun n hn ↦ hpM_eq n hn ▸ (hpM_d n hn).2.2.2)
    hp_dM
  have hp_cdP : ContDiffOn ℝ 1 p (Ioi 0) := contDiffOn_ode_branch isOpen_Ioi hA_cont hBP_cont
    ((hpP_c.mono Ioi_subset_Ici_self).congr hpP_eq) (fun n hn ↦ hpP_eq n hn ▸ (hpP_d n hn).2.2.2)
    hp_dP
  have hcompl : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := Set.ext fun _ ↦ ne_iff_lt_or_gt
  have hp_dbnd : ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧
      deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv) ∧
      (0 < εw → ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n) := fun n hn ↦ by
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn) with hn' | hn'
    · rw [(hp_dM n hn').deriv, hpM_eq n hn']
      exact ⟨(hpM_d n hn').2.2.1, ratio_band_bounds hcK hδ hCg hCf (hv_s.2.2.1 n hn'.le).1 hεv
        hεw1 (hpM_b n hn'.le).1 (hpM_b n hn'.le).2.1 (hpM_d n hn').1
        (odeNumA_odeDenMinus_bounds hB hn'.le (hpM_b n hn'.le).2.2.le (hpM_d n hn').1.le)⟩
    · rw [(hp_dP n hn').deriv, hpP_eq n hn']
      refine ⟨(hpP_d n hn').2.2.1, ?_⟩; rw [alphaP_neg_eq]
      exact ratio_band_bounds hcK hδ hCg hCf (neg_lt_neg (hvP_s.2.2.1 n hn'.le).1) hεv hεw1
        (by linarith [(hpP_b n hn'.le).2.1]) (by linarith [(hpP_b n hn'.le).1])
        (neg_lt_neg (hpP_d n hn').1)
        (odeNumA_odeDenPlus_neg_bounds hB hn'.le (hpP_d n hn').1.le (hpP_b n hn'.le).2.2.le)
  refine ⟨p, isOligopolyODESol_iff.mpr ⟨hp_sm, hcompl ▸ hp_cdM.union_of_isOpen hp_cdP isOpen_Iio
      isOpen_Ioi, fun n hn ↦ ⟨hpM_eq n hn ▸ (hpM_d n hn).2.2.2, (hp_dM n hn).deriv⟩,
      fun n hn ↦ ⟨hpP_eq n hn ▸ (hpP_d n hn).2.2.2, (hp_dP n hn).deriv⟩⟩,
    fun n hn ↦ let h := hpM_b n hn.le; hpM_eq n hn ▸ ⟨h.1, h.2.1, h.2.2, (hpM_d n hn).1⟩,
    fun n hn ↦ let h := hpP_b n hn.le; hpP_eq n hn ▸ ⟨h.1, h.2.1, (hpP_d n hn).1, h.2.2⟩,
    fun n hn ↦ ⟨(hp_dbnd n hn).1, (hp_dbnd n hn).2.1⟩,
    ⟨pM 0, pP 0,
      ((hpM_c 0 (mem_Iic.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)).congr'
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hpM_eq t ht).symm),
      ((hpP_c 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hpP_eq t ht).symm),
      hpM0_le_hpP0, by
        have hbM := hpM_b 0 le_rfl; have hbP := hpP_b 0 le_rfl
        rw [hv_s.1, hw_s.2.1] at hbM; rw [hw_s.1, hw_s.2.1, hvP_s.1] at hbP
        exact ⟨hbM.1, by linarith [hbM.2.1], by linarith [hbP.1], hbP.2.1⟩⟩,
    fun hεw_pos ↦
      let c := ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw))
      let hc : 0 < c :=
        div_pos (mul_pos (mul_pos hcK hδ) hεw_pos) (mul_pos hCf (sub_pos.mpr hεw1))
      ⟨fun n hn ↦ (hp_dbnd n hn).2.2 hεw_pos,
        tendsto_atBot.mpr fun B ↦ (eventually_le_atBot (min (-1) (-1 - (p (-1) - B) / c))).mono
          fun n hn ↦ by
            linarith [mvt_on_Icc_lower (hn.trans (min_le_left _ _))
              (fun _ ht ↦ lt_of_le_of_lt ht.2 (by norm_num)) hp_cdM
              fun x hx ↦ (hp_dbnd x (mem_Iio.mp hx).ne).2.2 hεw_pos, (div_le_iff₀ hc).mp
              (by linarith [hn.trans (min_le_right _ _)] : (p (-1) - B) / c ≤ -1 - n)],
        tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (max 1 (1 + (B - p 1) / c))).mono
          fun n hn ↦ by
            linarith [mvt_on_Icc_lower ((le_max_left _ _).trans hn)
              (fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht.1) hp_cdP
              fun x hx ↦ (hp_dbnd x (mem_Ioi.mp hx).ne').2.2 hεw_pos, (div_le_iff₀ hc).mp
              (by linarith [(le_max_right _ _).trans hn] : (B - p 1) / c ≤ n - 1)]⟩⟩

private lemma yMinus_lt_z0_lt_yPlus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    sInf {u : ℝ | effCDF f u / f u + u - g u = 0} < Function.invFun (fun u ↦ u - g u) 0 ∧
      Function.invFun (fun u ↦ u - g u) 0 <
        sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} :=
  ⟨by have h := (odeLowerMinus_props hB).2.2.1 0 le_rfl
      rw [(odeLowerMinus_props hB).1, (odeUpperMinus_props hB).2.1] at h; exact h.1,
   by have h := (odeUpperPlus_props hB).2.2.1 0 le_rfl
      rw [(odeUpperPlus_props hB).1, (odeUpperMinus_props hB).1,
        (odeUpperMinus_props hB).2.1] at h; exact h.1⟩

/-- Unconditional existence of an increasing `C¹` solution on `ℝ \ {0}` to the oligopoly
equilibrium ODE under `ODEBarrierHypotheses` (covering both `γd = 0` and `γd > 0`). -/
private theorem exists_oligopolyODESol_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ C > 0, ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧ deriv p n ≤ C) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M ≤ z0 ∧ z0 ≤ p0P ∧ p0P < yPlus) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, _, hδ, hCg, hCf, _, _, _, _, _, hg_bnd, hg_lt, _⟩
  obtain ⟨εv, hεv, _, hCv⟩ :=
    exists_lower_eps_root hK hγc hδ ((hg_bnd 0).1.trans_lt (hg_lt 0)) hCf
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, ⟨p0M, p0P, h0M, h0P, h0le, h0_1, h0_2, h0_3, h0_4⟩, _⟩ :=
    exists_oligopolyODESol_of_barrier_with_eps hB hεv hCv (Or.inl rfl)
  obtain ⟨hv0, hvP0⟩ := yMinus_lt_z0_lt_yPlus hB
  exact ⟨p, hp_sol, fun n hn ↦ (hpM n hn).2.2, fun n hn ↦ (hpP n hn).2.2,
    ⟨_, (hp_d 1 one_ne_zero).1.trans_le (hp_d 1 one_ne_zero).2, hp_d⟩,
    p0M, p0P, h0M, h0P, h0le, (convex_combo_strict_between hv0 hεv).1.trans_le h0_1,
    by linarith, by linarith, h0_4.trans_lt (convex_combo_strict_between hvP0 hεv).2.2.2⟩

/-- **A priori sign and fraction bounds (`eq:thm:estimate:R-`, `eq:thm:estimate:R+`,
`July26.tex:988-992`)** together with existence and ordering of one-sided limits at `0` for any
increasing `C¹` solution `p` of the oligopoly equilibrium ODE. -/
private theorem odeSol_apriori_estimates {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hf_pos : ∀ y, 0 < f y) (hF_pos : ∀ y, 0 < effCDF f y)
    (hFb_pos : ∀ y, 0 < effSurvival f y) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, 0 < odeDenMinus K γc γd f g n (p n) ∧ 0 ≤ odeNumA K γc γd g n (p n) ∧
        odeNumA K γc γd g n (p n) <
          effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) ∧
      (∀ n > 0, odeDenPlus K γc γd f g n (p n) < 0 ∧ odeNumA K γc γd g n (p n) ≤ 0 ∧
        -(effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) <
          odeNumA K γc γd g n (p n)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, exists_zero_limits_of_strictMonoOn hsm⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne
    obtain ⟨hBne, heq⟩ := hM n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenMinus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hR : 0 < effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hF_pos _) (hf_pos _)
    have hB_def := odeDenMinus_def K γc γd f g n (p n)
    have hB_pos : 0 < odeDenMinus K γc γd f g n (p n) := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · have hA_np : odeNumA K γc γd g n (p n) ≤ 0 := by
          by_contra! hA_pos; exact absurd hAB (not_le.mpr (div_neg_of_pos_of_neg hA_pos hB_neg))
        linarith
      · exact hB_pos
    have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) :=
      (div_nonneg_iff.mp hAB).elim And.left fun h ↦ absurd hB_pos (not_lt.mpr h.2)
    exact ⟨hB_pos, hA_nn, by linarith⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne'
    obtain ⟨hBne, heq⟩ := hP n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenPlus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hS : 0 < effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hFb_pos _) (hf_pos _)
    have hB_def := odeDenPlus_def K γc γd f g n (p n)
    have hB_neg : odeDenPlus K γc γd f g n (p n) < 0 := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · exact hB_neg
      · have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) := by
          by_contra! hA_neg; exact absurd hAB (not_le.mpr (div_neg_of_neg_of_pos hA_neg hB_pos))
        linarith
    have hA_np : odeNumA K γc γd g n (p n) ≤ 0 :=
      (div_nonneg_iff.mp hAB).elim (fun h ↦ absurd hB_neg (not_lt.mpr h.2)) And.left
    exact ⟨hB_neg, hA_np, by linarith⟩

/-- **Limit ordering (`July26.tex:993-996`)**: any left branch satisfying `A(n, pM n) ≥ 0` on
`(-∞, 0)` and right branch satisfying `A(n, pP n) ≤ 0` on `(0, ∞)` satisfy
`lim_{n → 0-} pM n ≤ lim_{n → 0+} pP n` whenever `g` is continuous and `id - g` is strictly
increasing. -/
private theorem leftLim_le_rightLim_of_apriori_estimates {K : ℕ} {γc γd : ℝ} {g pM pP : ℝ → ℝ}
    {L₁ L₂ : ℝ} (hg_cont : Continuous g) (hsm : StrictMono (fun y : ℝ ↦ y - g y))
    (hM_est : ∀ n < 0, 0 ≤ odeNumA K γc γd g n (pM n))
    (hP_est : ∀ n > 0, odeNumA K γc γd g n (pP n) ≤ 0)
    (hL₁ : Tendsto pM (𝓝[<] 0) (𝓝 L₁)) (hL₂ : Tendsto pP (𝓝[>] 0) (𝓝 L₂)) : L₁ ≤ L₂ := by
  have h1 : Tendsto (fun n ↦ odeNumA K γc γd g n (pM n)) (𝓝[<] 0) (𝓝 (-(L₁ - g L₁))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pM n + (K : ℝ) * γc * n) (𝓝[<] 0) (𝓝 L₁) := by
      simpa only [mul_zero, add_zero] using hL₁.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₁).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₁ + g L₁ = g L₁ - L₁ by ring] using ht
  have h2 : Tendsto (fun n ↦ odeNumA K γc γd g n (pP n)) (𝓝[>] 0) (𝓝 (-(L₂ - g L₂))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pP n + (K : ℝ) * γc * n) (𝓝[>] 0) (𝓝 L₂) := by
      simpa only [mul_zero, add_zero] using hL₂.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₂).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₂ + g L₂ = g L₂ - L₂ by ring] using ht
  have hle₁ := ge_of_tendsto h1 (Eventually.mono self_mem_nhdsWithin hM_est)
  have hle₂ := le_of_tendsto h2 (Eventually.mono self_mem_nhdsWithin hP_est)
  exact hsm.le_iff_le.mp (by linarith)

/-- **Strict a priori barrier enclosure** under `ODEBarrierHypotheses`: every solution `p` of the
oligopoly ODE lies strictly between `odeLowerMinus` and `odeUpperMinus` on `(-∞, 0)`, strictly
between `odeLowerPlus` and `odeUpperPlus` on `(0, ∞)`, has strictly positive derivative on
`ℝ \ {0}`, and has finite ordered limits at `0-` and `0+`. -/
private theorem odeSol_barrier_enclosure {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, hFd, hFbd, hF_cd, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  obtain ⟨hM_est, hP_est, hlims⟩ := odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let φ0 : ℝ → ℝ := fun u ↦ u - g u
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let z0 := Function.invFun φ0 0; let k := (K : ℝ) * γc
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hφ0_sm : StrictMono φ0 := strictMono_of_deriv_pos fun y ↦ by
    rw [((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv]; exact hδ.trans_le (hg_bnd y).1
  have hφM_sm : StrictMonoOn φM (Iic z0) := strictMonoOn_of_deriv_pos (convex_Iic z0)
    (((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd).continuous.continuousOn
    fun y hy ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfM_bnd y (mem_Iic.mp (interior_subset hy))).1]
  have hφP_sm : StrictMonoOn φP (Ici z0) := strictMonoOn_of_deriv_pos (convex_Ici z0)
    ((((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub
      hg_cd).continuous.continuousOn fun y hy ↦ by
      have hq0 := (hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne'
      have hq : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
          (-deriv (fun u ↦ effSurvival f u / f u) y) y := hq0.deriv ▸ hq0.fun_neg
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfP_bnd y (mem_Ici.mp (interior_subset hy))).1]
  have hM_le : ∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n ≤ odeUpperMinus K γc γd g n :=
    fun n hn ↦ by
      obtain ⟨hBpos, hAnn, _⟩ := hM_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hAnn hwA
      have hp_le_w : p n ≤ odeUpperMinus K γc γd g n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (p n + k * n) ≤
          φ0 (odeUpperMinus K γc γd g n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hv_lt_p : odeLowerMinus K γc γd f g n < p n := by
        obtain ⟨_, hv_lt_z0, hvB⟩ := hv_s.2.2.1 n hn.le
        rw [odeDenMinus_def, odeNumA_apply] at hBpos hvB
        by_contra! hle
        have hmono := hφM_sm.monotoneOn ((by linarith : p n + k * n ≤
          odeUpperMinus K γc γd g n + k * n).trans (hw_s.2.2.2.2.1 n hn.le)) hv_lt_z0.le
          (by linarith)
        dsimp [φM, k] at hmono; linarith
      exact ⟨hv_lt_p, hp_le_w⟩
  have hP_le : ∀ n > 0, odeLowerPlus K γc γd g n ≤ p n ∧ p n < odeUpperPlus K γc γd f g n :=
    fun n hn ↦ by
      obtain ⟨hBneg, hAnp, _⟩ := hP_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [← hw_s.1] at hwA; rw [odeNumA_apply] at hAnp hwA
      have hw_le_p : odeLowerPlus K γc γd g n ≤ p n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (odeLowerPlus K γc γd g n + k * n) ≤
          φ0 (p n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hp_lt_v : p n < odeUpperPlus K γc γd f g n := by
        obtain ⟨_, hv_gt_z0, hvB⟩ := hvP_s.2.2.1 n hn.le
        have hw_z0 := hw_s.2.2.2.2.2.1 n hn.le; rw [← hw_s.1] at hw_z0
        rw [odeDenPlus_def, odeNumA_apply] at hBneg hvB
        by_contra! hle
        have hmono := hφP_sm.monotoneOn hv_gt_z0.le
          (hw_z0.trans (show odeLowerPlus K γc γd g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith))
          (show odeUpperPlus K γc γd f g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith)
        dsimp [φP] at hmono; linarith
      exact ⟨hw_le_p, hp_lt_v⟩
  have hM_strict : ∀ n < 0, p n < odeUpperMinus K γc γd g n := fun n hn ↦ by
    refine (hM_le n hn).2.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ odeUpperMinus K γc γd g t - p t) n :=
      Eventually.mono (Iio_mem_nhds hn) fun t ht ↦ by
        simp only [heq, sub_self, sub_nonneg]; exact (hM_le t ht).2
    have hpd : HasDerivAt p 0 n := by
      simpa only [heq, hw_s.2.2.2.1 n, mul_zero, zero_div] using hasDerivAt_odeSol_minus hp hn
    linarith [hmin.hasDerivAt_eq_zero (hw'_d.sub hpd)]
  have hP_strict : ∀ n > 0, odeLowerPlus K γc γd g n < p n := fun n hn ↦ by
    refine (hP_le n hn).1.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ p t - odeLowerPlus K γc γd g t) n :=
      Eventually.mono (Ioi_mem_nhds hn) fun t ht ↦ by
        simp only [← heq, sub_self, sub_nonneg]; exact (hP_le t ht).1
    have hpd : HasDerivAt p 0 n := by
      have hA0 : odeNumA K γc γd g n (p n) = 0 := by rw [← heq, hw_s.1]; exact hw_s.2.2.2.1 n
      simpa only [hA0, mul_zero, zero_div] using hasDerivAt_odeSol_plus hp hn
    rw [hw_s.1] at hmin; linarith [hmin.hasDerivAt_eq_zero (hpd.sub hw'_d)]
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ⟨(hM_le n hn).1, hM_strict n hn⟩,
    fun n hn ↦ ⟨hP_strict n hn, (hP_le n hn).2⟩, fun n hn ↦ ?_, hlims⟩
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn) with hn' | hn'
  · have hb := odeNumA_odeDenMinus_bounds hB hn'.le (hM_le n hn').1.le (hM_strict n hn').le
    rw [(hasDerivAt_odeSol_minus hp hn').deriv]
    exact div_pos (mul_pos hcK (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_strict n hn'))) hb.1))
      (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_le n hn').1)) hb.2.2.1)
  · have hb := odeNumA_odeDenPlus_bounds hB hn'.le (hP_strict n hn').le (hP_le n hn').2.le
    rw [(hasDerivAt_odeSol_plus hp hn').deriv]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcK (by
      linarith [mul_pos hδ (sub_pos.mpr (hP_strict n hn')), hb.2.1]))
      (by linarith [mul_pos hδ (sub_pos.mpr (hP_le n hn').2), hb.2.2.2])



private lemma abs_clamp_sub_le (a b y₁ y₂ : ℝ) :
    |max a (min b y₁) - max a (min b y₂)| ≤ |y₁ - y₂| := by
  have h1 : |max a (min b y₁) - max a (min b y₂)| ≤ |min b y₁ - min b y₂| := by
    simpa only [max_comm] using abs_max_sub_max_le_abs (min b y₁) (min b y₂) a
  have h2 : |min b y₁ - min b y₂| ≤ |y₁ - y₂| := by
    rcases le_total b y₁ with h₁ | h₁ <;> rcases le_total b y₂ with h₂ | h₂
    · simp [min_eq_left h₁, min_eq_left h₂]
    · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h₁, min_eq_right h₂]
  exact h1.trans h2

/-- General uniqueness on a connected open set `s` for a `C¹` quotient scalar ODE
`p'(t) = c * N(t, p(t)) / D(t, p(t))` when `D` never vanishes along solutions. -/
private lemma ode_eqOn_of_eq_at_quotient {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {c : ℝ} {N D Nz Dz : ℝ × ℝ → ℝ}
    (hN_c : Continuous N) (hD_c : Continuous D) (hNz_c : Continuous Nz) (hDz_c : Continuous Dz)
    (hN_d : ∀ t z, HasDerivAt (fun y ↦ N (t, y)) (Nz (t, z)) z)
    (hD_d : ∀ t z, HasDerivAt (fun y ↦ D (t, y)) (Dz (t, z)) z)
    {p₁ p₂ : ℝ → ℝ} (hp₁_c : ContinuousOn p₁ s) (hp₂_c : ContinuousOn p₂ s)
    (hD₁ : ∀ t ∈ s, D (t, p₁ t) ≠ 0)
    (hp₁_d : ∀ t ∈ s, HasDerivAt p₁ (c * N (t, p₁ t) / D (t, p₁ t)) t)
    (hp₂_d : ∀ t ∈ s, HasDerivAt p₂ (c * N (t, p₂ t) / D (t, p₂ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (heq₀ : p₁ t₀ = p₂ t₀) : Set.EqOn p₁ p₂ s := by
  let A : Set ℝ := {t ∈ s | p₁ t = p₂ t}
  let B : Set ℝ := {t ∈ s | p₁ t ≠ p₂ t}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun a ⟨ha_s, ha_eq⟩ ↦ by
    let z₀ := p₁ a
    have hU : IsOpen {q : ℝ × ℝ | q.1 ∈ s ∧ D q ≠ 0} :=
      (hs_open.preimage continuous_fst).inter (isOpen_ne.preimage hD_c)
    obtain ⟨δ₁, hδ₁_pos, hbox⟩ := Metric.isOpen_iff.mp hU (a, z₀) ⟨ha_s, hD₁ a ha_s⟩
    let r₁ := δ₁ / 2; have hr₁_pos : 0 < r₁ := half_pos hδ₁_pos
    let Kbox : Set (ℝ × ℝ) := Icc (a - r₁) (a + r₁) ×ˢ Icc (z₀ - r₁) (z₀ + r₁)
    have hK_sub : Kbox ⊆ {q : ℝ × ℝ | q.1 ∈ s ∧ D q ≠ 0} := fun q hq ↦ by
      apply hbox
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only
      have h1 : |q.1 - a| ≤ r₁ := abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h2 : |q.2 - z₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      exact ⟨by dsimp [r₁] at h1; linarith, by dsimp [r₁] at h2; linarith⟩
    let α : ℝ → ℝ → ℝ := fun t y ↦ c * N (t, y) / D (t, y)
    let αz : ℝ × ℝ → ℝ := fun q ↦ c * (Nz q * D q - N q * Dz q) / D q ^ 2
    have hαz_c : ContinuousOn (fun q ↦ |αz q|) Kbox :=
      (((continuousOn_const.mul ((hNz_c.mul hD_c).sub (hN_c.mul hDz_c)).continuousOn).div
        ((hD_c.pow 2).continuousOn) fun q hq ↦ pow_ne_zero 2 (hK_sub hq).2)).abs
    obtain ⟨qM, -, hqM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr (by linarith))) hαz_c
    let L := |αz qM|; have hL_nn : 0 ≤ L := abs_nonneg _
    have hα_lip : ∀ t ∈ Icc (a - r₁) (a + r₁), ∀ y₁ ∈ Icc (z₀ - r₁) (z₀ + r₁),
        ∀ y₂ ∈ Icc (z₀ - r₁) (z₀ + r₁), |α t y₁ - α t y₂| ≤ L * |y₁ - y₂| := by
      intro t ht y₁ hy₁ y₂ hy₂
      have hdiff : ∀ y ∈ Icc (z₀ - r₁) (z₀ + r₁), HasDerivAt (α t) (αz (t, y)) y := fun y hy ↦
        (((hN_d t y).const_mul c).div (hD_d t y) (hK_sub ⟨ht, hy⟩).2).congr_deriv
          (by dsimp [αz]; ring)
      have hseg : ∀ u v : ℝ, u ∈ Icc (z₀ - r₁) (z₀ + r₁) → v ∈ Icc (z₀ - r₁) (z₀ + r₁) →
          u < v → |α t v - α t u| ≤ L * (v - u) := fun u v hu hv huv ↦ by
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (α t) huv
          (fun y hy ↦ (hdiff y ⟨hu.1.trans hy.1,
            hy.2.trans hv.2⟩).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hdiff y ⟨hu.1.trans hy.1.le,
            hy.2.le.trans hv.2⟩).differentiableAt.differentiableWithinAt)
        have hξm : (t, ξ) ∈ Kbox := ⟨ht, hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
        rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hξ_eq.symm, abs_mul,
          abs_of_pos (sub_pos.mpr huv), (hdiff ξ hξm.2).deriv]
        exact mul_le_mul_of_nonneg_right (hqM hξm) (sub_pos.mpr huv).le
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · rw [abs_sub_comm, abs_sub_comm y₁ y₂, abs_of_pos (sub_pos.mpr hlt)]
        exact hseg y₁ y₂ hy₁ hy₂ hlt
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hseg y₂ y₁ hy₂ hy₁ hgt
    let clamp : ℝ → ℝ := fun y ↦ max (z₀ - r₁) (min (z₀ + r₁) y)
    have hclamp_mem : ∀ y, clamp y ∈ Icc (z₀ - r₁) (z₀ + r₁) := fun y ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_id : ∀ y ∈ Icc (z₀ - r₁) (z₀ + r₁), clamp y = y := fun y hy ↦ by
      dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
    let αc : ℝ → ℝ → ℝ := fun t y ↦ α t (clamp y)
    have hαc_lip : ∀ t ∈ Icc (a - r₁) (a + r₁), ∀ y₁ y₂, |αc t y₁ - αc t y₂| ≤ L * |y₁ - y₂| :=
      fun t ht y₁ y₂ ↦ (hα_lip t ht _ (hclamp_mem y₁) _ (hclamp_mem y₂)).trans
        (mul_le_mul_of_nonneg_left (abs_clamp_sub_le (z₀ - r₁) (z₀ + r₁) y₁ y₂) hL_nn)
    have hp₁_at : ContinuousAt p₁ a := hp₁_c.continuousAt (hs_open.mem_nhds ha_s)
    have hp₂_at : ContinuousAt p₂ a := hp₂_c.continuousAt (hs_open.mem_nhds ha_s)
    have hmem0 : Icc (a - r₁) (a + r₁) ∈ 𝓝 a :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hmem1 : ∀ᶠ t in 𝓝 a, p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      hp₁_at.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    have hmem2 : ∀ᶠ t in 𝓝 a, p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      hp₂_at.preimage_mem_nhds (by
        rw [← ha_eq]; exact Icc_mem_nhds (by dsimp [z₀]; linarith) (by dsimp [z₀]; linarith))
    have hball : ∀ᶠ t in 𝓝 a, t ∈ Icc (a - r₁) (a + r₁) ∧
        p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) ∧ p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      Eventually.and hmem0 (Eventually.and hmem1 hmem2)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hball
    let r₂ := δ₂ / 2; have hr₂_pos : 0 < r₂ := half_pos hδ₂_pos
    have hr₂_mem : ∀ t ∈ Icc (a - r₂) (a + r₂), t ∈ Icc (a - r₁) (a + r₁) ∧
        p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) ∧ p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) := fun t ht ↦ by
      have hdist : |t - a| ≤ r₂ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hδ₂ (by rw [Real.dist_eq]; dsimp [r₂] at hdist; linarith)
    have hsub_s : Icc (a - r₂) (a + r₂) ⊆ s := fun t ht ↦
      (@hK_sub (t, p₁ t) ⟨(hr₂_mem t ht).1, (hr₂_mem t ht).2.1⟩).1
    have hlip_one : ∀ t ∈ Icc (a - r₂) (a + r₂), ∀ y₁ y₂, y₂ ≤ y₁ →
        αc t y₁ - αc t y₂ ≤ L * (y₁ - y₂) := fun t ht y₁ y₂ hy ↦
      (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hαc_lip t (hr₂_mem t ht).1 y₁ y₂
    have hd1 : ∀ t ∈ Icc (a - r₂) (a + r₂), HasDerivAt p₁ (αc t (p₁ t)) t := fun t ht ↦ by
      dsimp [αc]; rw [hclamp_id (p₁ t) (hr₂_mem t ht).2.1]; exact hp₁_d t (hsub_s ht)
    have hd2 : ∀ t ∈ Icc (a - r₂) (a + r₂), HasDerivAt p₂ (αc t (p₂ t)) t := fun t ht ↦ by
      dsimp [αc]; rw [hclamp_id (p₂ t) (hr₂_mem t ht).2.2]; exact hp₂_d t (hsub_s ht)
    have hR1 := ode_comparison_le_wrapper hL_nn
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hd1 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hd2 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hlip_one t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.le
    have hR2 := ode_comparison_le_wrapper hL_nn
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hd2 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hd1 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hlip_one t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.ge
    have hL1 := ode_comparison_ge_backward_wrapper hL_nn
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ hd1 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hd2 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hαc_lip t (hr₂_mem t ⟨ht.1.le, by linarith [ht.2]⟩).1)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.ge
    have hL2 := ode_comparison_ge_backward_wrapper hL_nn
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ hd2 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hd1 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hαc_lip t (hr₂_mem t ⟨ht.1.le, by linarith [ht.2]⟩).1)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.le
    refine Filter.mem_of_superset (Icc_mem_nhds (by linarith : a - r₂ < a)
      (by linarith : a < a + r₂)) fun t ht ↦ ⟨hsub_s ht, ?_⟩
    rcases le_total t a with hta | hat
    · exact le_antisymm (hL2 t ⟨ht.1, hta⟩) (hL1 t ⟨ht.1, hta⟩)
    · exact le_antisymm (hR1 t ⟨hat, ht.2⟩) (hR2 t ⟨hat, ht.2⟩)
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun a ⟨ha_s, ha_ne⟩ ↦
    Filter.inter_mem (hs_open.mem_nhds ha_s) <|
      (((hp₁_c.continuousAt (hs_open.mem_nhds ha_s)).sub
        (hp₂_c.continuousAt (hs_open.mem_nhds ha_s))).eventually_ne (sub_ne_zero.mpr ha_ne)).mono
        fun _ ht ↦ sub_ne_zero.mp ht
  intro t ht; by_contra hne
  obtain ⟨y, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hs_conn A B hA_open hB_open
    (fun x hx ↦ (em (p₁ x = p₂ x)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩))
    ⟨t₀, ht₀, ht₀, heq₀⟩ ⟨t, ht, ht, hne⟩
  exact h2 h1

/-- If two solutions of the oligopoly ODE agree at a single `n₀ < 0`, they agree on `(-∞, 0)`. -/
private theorem odeSol_eqOn_Iio_of_eq_at {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) {n₀ : ℝ} (hn₀ : n₀ < 0) (heq : p₁ n₀ = p₂ n₀) :
    Set.EqOn p₁ p₂ (Set.Iio 0) := by
  obtain ⟨_, _, _, _, hF_cd, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have hqM_cd : ContDiff ℝ 1 (fun u ↦ effCDF f u / f u) := hF_cd.div hf_cd fun u ↦ (hf_pos u).ne'
  have hlin : Continuous (fun q : ℝ × ℝ ↦ q.2 + (K : ℝ) * γc * q.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA_c : Continuous (fun q : ℝ × ℝ ↦ odeNumA K γc γd g q.1 q.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  have hBM_c : Continuous (fun q : ℝ × ℝ ↦ odeDenMinus K γc γd f g q.1 q.2) := by
    simp only [odeDenMinus_def]; exact (hqM_cd.continuous.comp hlin).sub hA_c
  have hAz_c : Continuous (fun q : ℝ × ℝ ↦ -1 + deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hBMz_c : Continuous (fun q : ℝ × ℝ ↦
      1 + deriv (fun u ↦ effCDF f u / f u) (q.2 + (K : ℝ) * γc * q.1) -
        deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    (continuous_const.add ((contDiff_one_iff_deriv.mp hqM_cd).2.comp hlin)).sub
      ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
  exact ode_eqOn_of_eq_at_quotient isOpen_Iio isPreconnected_Iio hA_c hBM_c hAz_c hBMz_c
    (hasDerivAt_odeNumA_z K γc γd hg_cd)
    (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht ↦ ((isOligopolyODESol_iff.mp hp₁).2.2.1 t ht).1)
    (fun t ht ↦ hasDerivAt_odeSol_minus hp₁ ht)
    (fun t ht ↦ hasDerivAt_odeSol_minus hp₂ ht) hn₀ heq

/-- If two solutions of the oligopoly ODE agree at a single `n₀ > 0`, they agree on `(0, ∞)`. -/
private theorem odeSol_eqOn_Ioi_of_eq_at {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) {n₀ : ℝ} (hn₀ : 0 < n₀) (heq : p₁ n₀ = p₂ n₀) :
    Set.EqOn p₁ p₂ (Set.Ioi 0) := by
  obtain ⟨_, _, _, _, _, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have hqP_cd : ContDiff ℝ 1 (fun u ↦ effSurvival f u / f u) :=
    hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne'
  have hlin : Continuous (fun q : ℝ × ℝ ↦ q.2 + (K : ℝ) * γc * q.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA_c : Continuous (fun q : ℝ × ℝ ↦ odeNumA K γc γd g q.1 q.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  have hBP_c : Continuous (fun q : ℝ × ℝ ↦ odeDenPlus K γc γd f g q.1 q.2) := by
    simp only [odeDenPlus_def]; exact (hqP_cd.continuous.neg.comp hlin).sub hA_c
  have hAz_c : Continuous (fun q : ℝ × ℝ ↦ -1 + deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hBPz_c : Continuous (fun q : ℝ × ℝ ↦
      1 - deriv (fun u ↦ effSurvival f u / f u) (q.2 + (K : ℝ) * γc * q.1) -
        deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    (continuous_const.sub ((contDiff_one_iff_deriv.mp hqP_cd).2.comp hlin)).sub
      ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  exact ode_eqOn_of_eq_at_quotient isOpen_Ioi isPreconnected_Ioi hA_c hBP_c hAz_c hBPz_c
    (hasDerivAt_odeNumA_z K γc γd hg_cd)
    (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht ↦ ((isOligopolyODESol_iff.mp hp₁).2.2.2 t ht).1)
    (fun t ht ↦ hasDerivAt_odeSol_plus hp₁ ht)
    (fun t ht ↦ hasDerivAt_odeSol_plus hp₂ ht) hn₀ heq

private lemma strict_order_of_ne_on_interval {s : Set ℝ} (hs_conv : Convex ℝ s) {p₁ p₂ : ℝ → ℝ}
    (hp₁_c : ContinuousOn p₁ s) (hp₂_c : ContinuousOn p₂ s)
    (hne : ∀ t ∈ s, p₁ t ≠ p₂ t) {n₀ : ℝ} (hn₀ : n₀ ∈ s) :
    (∀ n ∈ s, p₁ n < p₂ n) ∨ (∀ n ∈ s, p₂ n < p₁ n) := by
  have hdiff_c : ContinuousOn (fun t ↦ p₁ t - p₂ t) s := hp₁_c.sub hp₂_c
  rcases lt_or_gt_of_ne (hne n₀ hn₀) with hlt | hgt
  · refine Or.inl fun n hn ↦ lt_of_not_ge fun hge ↦ ?_
    have hgt' : p₂ n < p₁ n := hge.lt_of_ne' (hne n hn)
    rcases le_total n₀ n with hord | hord
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn₀ hn))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn₀ hn hc) (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn hn₀))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn hn₀ hc) (sub_eq_zero.mp hc0)
  · refine Or.inr fun n hn ↦ lt_of_not_ge fun hge ↦ ?_
    have hlt' : p₁ n < p₂ n := hge.lt_of_ne (hne n hn)
    rcases le_total n₀ n with hord | hord
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn₀ hn))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn₀ hn hc) (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn hn₀))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn hn₀ hc) (sub_eq_zero.mp hc0)

/-- **Strict ordering on `(-∞, 0)` (`July26.tex:1081`)**: two distinct solutions of the oligopoly
ODE on `(-∞, 0)` are strictly ordered everywhere on `(-∞, 0)`. -/
private theorem odeSol_strict_order_Iio {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) (hdiff : ∃ n₀ < 0, p₁ n₀ ≠ p₂ n₀) :
    (∀ n < 0, p₁ n < p₂ n) ∨ (∀ n < 0, p₂ n < p₁ n) := by
  obtain ⟨n₀, hn₀, hne₀⟩ := hdiff
  have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
  exact strict_order_of_ne_on_interval (convex_Iio 0)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht heq ↦ hne₀ (odeSol_eqOn_Iio_of_eq_at hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ht heq hn₀))
    hn₀

/-- **Strict ordering on `(0, ∞)` (`July26.tex:1081`)**: two distinct solutions of the oligopoly
ODE on `(0, ∞)` are strictly ordered everywhere on `(0, ∞)`. -/
private theorem odeSol_strict_order_Ioi {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) (hdiff : ∃ n₀ > 0, p₁ n₀ ≠ p₂ n₀) :
    (∀ n > 0, p₁ n < p₂ n) ∨ (∀ n > 0, p₂ n < p₁ n) := by
  obtain ⟨n₀, hn₀, hne₀⟩ := hdiff
  have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  exact strict_order_of_ne_on_interval (convex_Ioi 0)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht heq ↦ hne₀ (odeSol_eqOn_Ioi_of_eq_at hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ht heq hn₀))
    hn₀



private lemma tendsto_abs_mul_rpow_of_tail {h : ℝ → ℝ} {p : ℝ} {l : Filter ℝ}
    (hp : 0 < p) (hh_pos : ∀ z, 0 < h z)
    (htail : Tendsto (fun z : ℝ ↦ |z| ^ p⁻¹ * h z) l (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ |z| * (h z) ^ p) l (𝓝 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ (|z| ^ p⁻¹ * h z) ^ p) l (𝓝 ((0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt.tendsto).comp htail
  rw [Real.zero_rpow hp.ne'] at hpow
  refine hpow.congr fun z ↦ ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg z) _) (hh_pos z).le,
    ← Real.rpow_mul (abs_nonneg z), inv_mul_cancel₀ hp.ne', Real.rpow_one]

private lemma tendsto_rpow_of_abs_mul_rpow {h : ℝ → ℝ} {p : ℝ} {l : Filter ℝ}
    (hh_pos : ∀ z, 0 < h z) (habs : ∀ᶠ z in l, (1 : ℝ) ≤ |z|)
    (hlim : Tendsto (fun z : ℝ ↦ |z| * (h z) ^ p) l (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ (h z) ^ p) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun z ↦ (Real.rpow_pos_of_pos (hh_pos z) p).le)
    (habs.mono fun z hz ↦ le_mul_of_one_le_left (Real.rpow_pos_of_pos (hh_pos z) p).le hz) hlim

private lemma odeUpperMinus_shift_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let u := fun t ↦ odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
    let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
    Monotone u ∧ Continuous u ∧
      (∀ n : ℝ, ∃ u' : ℝ, HasDerivAt u u' n ∧ 0 < u' ∧
        (1 - deriv g (u n)) * u' = γd + (K : ℝ) * γc) ∧
      (∀ n ≤ 0, (γd + (K : ℝ) * γc) * (-n) ≤ Cg * (z0 - u n)) ∧
      (∀ n ≥ 0, (γd + (K : ℝ) * γc) * n ≤ Cg * (u n - z0)) ∧
      Tendsto u atBot atBot ∧ Tendsto u atTop atTop := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, hγc, hγd, _, hCg, _, _, hg_cd, _, _, _, hg_bnd, _⟩
  have hw_s := odeUpperMinus_props hB
  let u : ℝ → ℝ := fun t ↦ odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let c := γd + (K : ℝ) * γc; have hc_pos : 0 < c := by positivity
  have hu_eq : ∀ t, u t - g (u t) = c * t := fun t ↦ by
    have hA := hw_s.2.2.2.1 t; rw [odeNumA_apply] at hA; dsimp [u, c]; linarith
  have hu_d : ∀ n : ℝ, ∃ u' : ℝ, HasDerivAt u u' n ∧ 0 < u' ∧ (1 - deriv g (u n)) * u' = c :=
    fun n ↦ by
      obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
      have hd : HasDerivAt u (w' + (K : ℝ) * γc) n :=
        hw'_d.add (by simpa using (hasDerivAt_id n).const_mul ((K : ℝ) * γc))
      have h1 : HasDerivAt (fun t ↦ u t - g (u t))
          ((1 - deriv g (u n)) * (w' + (K : ℝ) * γc)) n :=
        ((hasDerivAt_id' (u n)).fun_sub
          (hg_cd.differentiable one_ne_zero (u n)).hasDerivAt).comp n hd
      have h2 : HasDerivAt (fun t ↦ c * t) c n := by simpa using (hasDerivAt_id n).const_mul c
      exact ⟨w' + (K : ℝ) * γc, hd, by positivity, ((funext hu_eq) ▸ h1).unique h2⟩
  have h0 : z0 - g z0 = 0 := by
    have := hu_eq 0; simp only [u, mul_zero, add_zero, hw_s.2.1] at this; exact this
  have hφ_mvt : ∀ a b : ℝ, a ≤ b → (b - g b) - (a - g a) ≤ Cg * (b - a) := fun a b hab ↦
    mvt_upper_of_hasDerivAt hab (continuous_id.sub hg_cd.continuous).continuousOn
      (fun x _ ↦ (hasDerivAt_id' x).fun_sub (hg_cd.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ ↦ (hg_bnd x).2)
  have hle : ∀ n ≤ 0, c * (-n) ≤ Cg * (z0 - u n) := fun n hn ↦ by
    linarith [hφ_mvt (u n) z0 (hw_s.2.2.2.2.1 n hn), hu_eq n]
  have hge : ∀ n ≥ 0, c * n ≤ Cg * (u n - z0) := fun n hn ↦ by
    linarith [hφ_mvt z0 (u n) (hw_s.2.2.2.2.2.1 n hn), hu_eq n]
  refine ⟨monotone_of_deriv_nonneg (fun n ↦ let ⟨_, hd, _, _⟩ := hu_d n; hd.differentiableAt)
      (fun n ↦ let ⟨_, hd, hp, _⟩ := hu_d n; hd.deriv.symm ▸ hp.le),
    hw_s.2.2.1.add (continuous_const.mul continuous_id), hu_d, hle, hge,
    tendsto_atBot.mpr fun B ↦ (eventually_le_atBot (min 0 (Cg * (B - z0) / c))).mono fun n hn ↦ by
      have h1 := hle n (hn.trans (min_le_left _ _))
      have h2 : n * c ≤ Cg * (B - z0) := (le_div_iff₀ hc_pos).mp (hn.trans (min_le_right _ _))
      nlinarith,
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (max 0 (Cg * (B - z0) / c))).mono fun n hn ↦ by
      have h1 := hge n ((le_max_left _ _).trans hn)
      have h2 : Cg * (B - z0) ≤ n * c := (div_le_iff₀ hc_pos).mp ((le_max_right _ _).trans hn)
      nlinarith⟩

private lemma gronwall_contra_Iio {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂)
    (hlt : ∀ n < 0, p₂ n < p₁ n) : False := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  rcases assODEUni_def K γc γd f g ▸ hUni with
    ⟨_, _, nMinus, _, δMinus, _, _, _, hδM, _, hdgM, _, htailM, _⟩
  obtain ⟨hF_pos, _, hF_d, _, hF_cd, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1_enc := odeSol_barrier_enclosure hB hp₁; have h2_enc := odeSol_barrier_enclosure hB hp₂
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  obtain ⟨hu_mono, hu_c, hu_d, hu_le, _, hu_bot, _⟩ := odeUpperMinus_shift_props hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let k := (K : ℝ) * γc; let c := γd + k; let cK := ((K : ℝ) - 1) * γc
  have hc_pos : 0 < c := by positivity
  have hcK_pos : 0 < cK := mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  let u : ℝ → ℝ := fun n ↦ w n + k * n
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  obtain ⟨m₀, hm₀_neg, hm₀_u⟩ : ∃ m₀ < 0, u m₀ ≤ nMinus := by
    obtain ⟨m₀, h1, h2⟩ := ((hu_bot.eventually (eventually_le_atBot nMinus)).and
      (eventually_lt_atBot (0 : ℝ))).exists
    exact ⟨m₀, h2, h1⟩
  let pExp : ℝ := cK * δMinus ^ 2 / c; have hpExp_pos : 0 < pExp := by positivity
  let Δ : ℝ → ℝ := fun n ↦ p₁ n - p₂ n
  let Φ : ℝ → ℝ := fun n ↦ Δ n * (effCDF f (u n)) ^ pExp
  have hΦ_anti : AntitoneOn Φ (Iic m₀) := by
    have hΔ_c : ContinuousOn Δ (Iic m₀) :=
      ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_le_of_lt ht hm₀_neg).ne).sub
      ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_le_of_lt ht hm₀_neg).ne)
    have hFp_c : Continuous (fun n ↦ (effCDF f (u n)) ^ pExp) :=
      (Real.continuous_rpow_const hpExp_pos.le).comp (hF_cd.continuous.comp hu_c)
    have hΦ_d : ∀ n ∈ Iic m₀, ∃ d : ℝ, HasDerivAt Φ d n ∧ d ≤ 0 := fun n hn ↦ by
      have hn_neg : n < 0 := lt_of_le_of_lt hn hm₀_neg
      have hun_le : u n ≤ nMinus := (hu_mono hn).trans hm₀_u
      obtain ⟨u', hu'_d, hu'_pos, hu'_eq⟩ := hu_d n
      have hΔ_d :=
        (hasDerivAt_odeSol_minus hp₁ hn_neg).fun_sub (hasDerivAt_odeSol_minus hp₂ hn_neg)
      have hFp_d : HasDerivAt (fun t ↦ (effCDF f (u t)) ^ pExp)
          ((f (u n) * u') * pExp * (effCDF f (u n)) ^ (pExp - 1)) n :=
        ((hF_d (u n)).comp n hu'_d).rpow_const (Or.inl (hF_pos (u n)).ne')
      refine ⟨_, hΔ_d.mul hFp_d, ?_⟩
      have hB_eq : odeDenMinus K γc γd f g n (w n) = effCDF f (u n) / f (u n) := by
        rw [odeDenMinus_def, hw_s.2.2.2.1 n, sub_zero]
      have hB_mono : MonotoneOn (fun z ↦ odeDenMinus K γc γd f g n z) (Icc (v n) (w n)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ ↦ (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            rw [(hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n z).deriv]
            linarith [(hfM_bnd (z + k * n) (by linarith [hz.2, hw_s.2.2.2.2.1 n hn_neg.le])).1])
      have h1b := h1_enc.1 n hn_neg; have h2b := h2_enc.1 n hn_neg; have h12 := hlt n hn_neg
      have hB2_pos : 0 < odeDenMinus K γc γd f g n (p₂ n) :=
        lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr h2b.1))
          (odeNumA_odeDenMinus_bounds hB hn_neg.le h2b.1.le h2b.2.le).2.2.1
      have hB2_le_B1 := hB_mono ⟨h2b.1.le, h2b.2.le⟩ ⟨h1b.1.le, h1b.2.le⟩ h12.le
      have hB1_le_Bw :=
        hB_mono ⟨h1b.1.le, h1b.2.le⟩ ⟨(hv_s.2.2.1 n hn_neg.le).1.le, le_rfl⟩ h1b.2.le
      have hB1_pos := hB2_pos.trans_le hB2_le_B1
      have hA2_nn : 0 ≤ odeNumA K γc γd g n (p₂ n) :=
        (mul_nonneg hδ.le (sub_nonneg.mpr h2b.2.le)).trans
          (odeNumA_odeDenMinus_bounds hB hn_neg.le h2b.1.le h2b.2.le).1
      have hA_diff : odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n) ≤ -δMinus * Δ n :=
        mvt_upper_of_hasDerivAt h12.le
          (fun z _ ↦ (hasDerivAt_odeNumA_z K γc γd hg_cd n z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_odeNumA_z K γc γd hg_cd n z)
          (fun z hz ↦ by
            have hz_le : z + k * n ≤ nMinus :=
              (by linarith [hz.2, h1b.2] : z + k * n ≤ u n).trans hun_le
            linarith [hdgM (z + k * n) hz_le])
      have hstep1 : odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) ≤
          (odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n)) /
            odeDenMinus K γc γd f g n (p₁ n) := by
        rw [sub_div]; linarith [div_le_div_of_nonneg_left hA2_nn hB2_pos hB2_le_B1]
      have hstep2 : (odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n)) /
          odeDenMinus K γc γd f g n (p₁ n) ≤
          (-δMinus * Δ n) / odeDenMinus K γc γd f g n (w n) := by
        refine (div_le_div_of_nonneg_right hA_diff hB1_pos.le).trans ?_
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (mul_nonneg hδM.le (sub_pos.mpr h12).le) hB1_pos hB1_le_Bw
      have hΔ'_le : cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) ≤
          -(cK * δMinus * (f (u n) / effCDF f (u n)) * Δ n) := by
        have hmul := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hcK_pos.le
        rw [hB_eq] at hmul
        have hrew : cK * ((-δMinus * Δ n) / (effCDF f (u n) / f (u n))) =
            -(cK * δMinus * (f (u n) / effCDF f (u n)) * Δ n) := by
          field_simp [(hF_pos (u n)).ne', (hf_pos (u n)).ne']
        have hlhs : cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) =
            cK * (odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
              odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) := by ring
        rw [hlhs]; linarith
      have hu'_bnd : pExp * u' ≤ cK * δMinus := by
        have h1 : δMinus * u' ≤ c := by nlinarith [hdgM (u n) hun_le]
        dsimp [pExp]; rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hcK_pos.le hδM.le)]
      have hpow_sub : (effCDF f (u n)) ^ (pExp - 1) =
          (effCDF f (u n)) ^ pExp / effCDF f (u n) := by
        rw [Real.rpow_sub (hF_pos (u n)), Real.rpow_one]
      have hfac : (cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) *
            (effCDF f (u n)) ^ pExp +
          Δ n * (f (u n) * u' * pExp * (effCDF f (u n)) ^ (pExp - 1)) =
          ((cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) +
            pExp * u' * (f (u n) / effCDF f (u n)) * Δ n) * (effCDF f (u n)) ^ pExp := by
        rw [hpow_sub]; field_simp [(hF_pos (u n)).ne']
      dsimp only [cK] at hfac; rw [hfac]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_pos_of_pos (hF_pos (u n)) pExp).le
      have h2 := mul_le_mul_of_nonneg_right hu'_bnd
        (mul_nonneg (div_nonneg (hf_pos (u n)).le (hF_pos (u n)).le) (sub_pos.mpr h12).le)
      dsimp only [cK] at hΔ'_le h2; linarith
    exact antitoneOn_of_deriv_nonpos (convex_Iic m₀) (hΔ_c.mul hFp_c.continuousOn)
      (fun n hn ↦ let ⟨_, hd, _⟩ := hΦ_d n (interior_subset hn)
        hd.differentiableAt.differentiableWithinAt)
      (fun n hn ↦ let ⟨_, hd, hle⟩ := hΦ_d n (interior_subset hn); hd.deriv.symm ▸ hle)
  have hΦm₀_pos : 0 < Φ m₀ :=
    mul_pos (sub_pos.mpr (hlt m₀ hm₀_neg)) (Real.rpow_pos_of_pos (hF_pos (u m₀)) pExp)
  have hgap_bnd : ∀ n ≤ 0, w n - v n ≤ (w 0 - v 0) + (Cg / δ - 1) * (z0 - u n) := fun n hn ↦ by
    have hmvt := mvt_upper_of_hasDerivAt (φ := fun s ↦ v s - w s) (M := c * (1 / δ - 1 / Cg)) hn
      ((hv_s.2.1.sub hw_s.2.2.1.continuousOn).mono fun _ h ↦ h.2)
      (fun t ht ↦ let ⟨_, hv'_d, _⟩ := hv_s.2.2.2 t ht.2.le
        let ⟨_, hw'_d, _⟩ := hw_s.2.2.2.2.2.2 t
        (hv'_d.sub hw'_d).deriv.symm ▸ (hv'_d.sub hw'_d))
      (fun t ht ↦ by
        obtain ⟨v', hv'_d, _, hv'_u⟩ := hv_s.2.2.2 t ht.2.le
        obtain ⟨w', hw'_d, hw'_l, _, _⟩ := hw_s.2.2.2.2.2.2 t
        rw [(hv'_d.sub hw'_d).deriv]; dsimp [c, k] at *
        linarith [show c * (1 / δ - 1 / Cg) = c / δ - c / Cg by ring])
    have hδCg : 0 ≤ 1 / δ - 1 / Cg := by
      rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hδ ((hg_bnd 0).1.trans (hg_bnd 0).2)
    have hmul := mul_le_mul_of_nonneg_left (hu_le n hn) hδCg
    have halg : (1 / δ - 1 / Cg) * (Cg * (z0 - u n)) = (Cg / δ - 1) * (z0 - u n) := by
      field_simp [hδ.ne', hCg.ne']
    linarith
  have hexp_eq : pExp⁻¹ = ((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2) := by
    dsimp [pExp, cK, c, k]; field_simp [hγc.ne']; ring
  have hlim1 := tendsto_abs_mul_rpow_of_tail hpExp_pos hF_pos (hexp_eq ▸ htailM)
  have hlim0 := tendsto_rpow_of_abs_mul_rpow hF_pos
    ((eventually_le_atBot (-1 : ℝ)).mono fun z hz ↦ by
      rw [abs_of_neg (by linarith)]; linarith) hlim1
  let C₁ : ℝ := w 0 - v 0 + (Cg / δ - 1) * z0; let C₂ : ℝ := Cg / δ - 1
  have hlim_rhs :
      Tendsto (fun n : ℝ ↦ (C₁ + C₂ * |u n|) * (effCDF f (u n)) ^ pExp) atBot (𝓝 0) := by
    have hsum := (hlim0.const_mul C₁).add (hlim1.const_mul C₂)
    simp only [mul_zero, add_zero] at hsum
    exact (hsum.comp hu_bot).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hle_zero : Φ m₀ ≤ 0 := ge_of_tendsto hlim_rhs <| by
    filter_upwards [eventually_le_atBot m₀, hu_bot.eventually (eventually_le_atBot (0 : ℝ))]
      with n hn hun0
    change u n ≤ 0 at hun0
    have hn_neg : n < 0 := lt_of_le_of_lt hn hm₀_neg
    have hΔ_le : Δ n ≤ w n - v n := by
      have := h1_enc.1 n hn_neg; have := h2_enc.1 n hn_neg; dsimp [Δ, v, w]; linarith
    have hwv : w n - v n ≤ C₁ + C₂ * |u n| := by
      have hgap := hgap_bnd n hn_neg.le
      dsimp [C₁, C₂]; rw [abs_of_nonpos hun0]; linarith
    exact (hΦ_anti hn (mem_Iic.mpr le_rfl) hn).trans (mul_le_mul_of_nonneg_right (hΔ_le.trans hwv)
      (Real.rpow_pos_of_pos (hF_pos (u n)) pExp).le)
  linarith

private lemma gronwall_contra_Ioi {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂)
    (hlt : ∀ n > 0, p₂ n < p₁ n) : False := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  rcases assODEUni_def K γc γd f g ▸ hUni with
    ⟨_, _, _, nPlus, _, δPlus, _, _, _, hδP, _, hdgP, _, htailP⟩
  obtain ⟨_, hFb_pos, _, hFb_d, _, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1_enc := odeSol_barrier_enclosure hB hp₁; have h2_enc := odeSol_barrier_enclosure hB hp₂
  have hw_s := odeUpperMinus_props hB; have hvP_s := odeUpperPlus_props hB
  obtain ⟨hu_mono, hu_c, hu_d, _, hu_ge, _, hu_top⟩ := odeUpperMinus_shift_props hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  have hwP_eq : wPlus = odeUpperMinus K γc γd g := hw_s.1
  let k := (K : ℝ) * γc; let c := γd + k; let cK := ((K : ℝ) - 1) * γc
  have hc_pos : 0 < c := by positivity
  have hcK_pos : 0 < cK := mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  let u : ℝ → ℝ := fun n ↦ odeUpperMinus K γc γd g n + k * n
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  obtain ⟨m₀, hm₀_pos, hm₀_u⟩ : ∃ m₀ > 0, nPlus ≤ u m₀ := by
    obtain ⟨m₀, h1, h2⟩ := ((hu_top.eventually (eventually_ge_atTop nPlus)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨m₀, h2, h1⟩
  let pExp : ℝ := cK * δPlus ^ 2 / c; have hpExp_pos : 0 < pExp := by positivity
  let Δ : ℝ → ℝ := fun n ↦ p₁ n - p₂ n
  let Ψ : ℝ → ℝ := fun n ↦ Δ n * (effSurvival f (u n)) ^ pExp
  have hΨ_mono : MonotoneOn Ψ (Ici m₀) := by
    have hΔ_c : ContinuousOn Δ (Ici m₀) :=
      ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_lt_of_le hm₀_pos ht).ne').sub
      ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_lt_of_le hm₀_pos ht).ne')
    have hFbp_c : Continuous (fun n ↦ (effSurvival f (u n)) ^ pExp) :=
      (Real.continuous_rpow_const hpExp_pos.le).comp (hFb_cd.continuous.comp hu_c)
    have hΨ_d : ∀ n ∈ Ici m₀, ∃ d : ℝ, HasDerivAt Ψ d n ∧ 0 ≤ d := fun n hn ↦ by
      have hn_pos : 0 < n := lt_of_lt_of_le hm₀_pos hn
      have hun_ge : nPlus ≤ u n := hm₀_u.trans (hu_mono hn)
      obtain ⟨u', hu'_d, hu'_pos, hu'_eq⟩ := hu_d n
      have hΔ_d := (hasDerivAt_odeSol_plus hp₁ hn_pos).fun_sub (hasDerivAt_odeSol_plus hp₂ hn_pos)
      have hFbp_d : HasDerivAt (fun t ↦ (effSurvival f (u t)) ^ pExp)
          ((-f (u n) * u') * pExp * (effSurvival f (u n)) ^ (pExp - 1)) n :=
        ((hFb_d (u n)).comp n hu'_d).rpow_const (Or.inl (hFb_pos (u n)).ne')
      refine ⟨_, hΔ_d.mul hFbp_d, ?_⟩
      have hB_eq : -odeDenPlus K γc γd f g n (wPlus n) = effSurvival f (u n) / f (u n) := by
        rw [odeDenPlus_def, hwP_eq, hw_s.2.2.2.1 n, sub_zero, neg_neg]
      have hB_mono : MonotoneOn (fun z ↦ odeDenPlus K γc γd f g n z) (Icc (wPlus n) (vPlus n)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ ↦ (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            rw [(hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n z).deriv]
            have hw_z0 := hw_s.2.2.2.2.2.1 n hn_pos.le; rw [← hwP_eq] at hw_z0
            linarith [(hfP_bnd (z + k * n) (by linarith [hz.1])).1])
      have h1b := h1_enc.2.1 n hn_pos; have h2b := h2_enc.2.1 n hn_pos; have h12 := hlt n hn_pos
      have hB1_neg : odeDenPlus K γc γd f g n (p₁ n) < 0 := by
        linarith [mul_pos hδ (sub_pos.mpr h1b.2),
          (odeNumA_odeDenPlus_bounds hB hn_pos.le h1b.1.le h1b.2.le).2.2.2]
      have hB2_le_B1 := hB_mono ⟨h2b.1.le, h2b.2.le⟩ ⟨h1b.1.le, h1b.2.le⟩ h12.le
      have hBw_le_B2 :=
        hB_mono ⟨le_rfl, (hvP_s.2.2.1 n hn_pos.le).1.le⟩ ⟨h2b.1.le, h2b.2.le⟩ h2b.1.le
      have hA1_np : odeNumA K γc γd g n (p₁ n) ≤ 0 := by
        linarith [mul_nonneg hδ.le (sub_nonneg.mpr h1b.1.le),
          (odeNumA_odeDenPlus_bounds hB hn_pos.le h1b.1.le h1b.2.le).2.1]
      have hA_diff : odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n) ≤ -δPlus * Δ n :=
        mvt_upper_of_hasDerivAt h12.le
          (fun z _ ↦ (hasDerivAt_odeNumA_z K γc γd hg_cd n z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_odeNumA_z K γc γd hg_cd n z)
          (fun z hz ↦ by
            have hun_eq : u n = odeLowerPlus K γc γd g n + k * n := by
              dsimp [u]; rw [← hwP_eq]
            have hz_ge : nPlus ≤ z + k * n := hun_ge.trans (by linarith [hz.1, h2b.1])
            linarith [hdgP (z + k * n) hz_ge])
      have hstep1 : (-odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) /
          (-odeDenPlus K γc γd f g n (p₂ n)) ≤
          (-odeNumA K γc γd g n (p₁ n)) / (-odeDenPlus K γc γd f g n (p₁ n)) -
          (-odeNumA K γc γd g n (p₂ n)) / (-odeDenPlus K γc γd f g n (p₂ n)) := by
        rw [sub_div]
        linarith [div_le_div_of_nonneg_left (neg_nonneg.mpr hA1_np) (neg_pos.mpr hB1_neg)
          (neg_le_neg hB2_le_B1)]
      have hstep2 : (δPlus * Δ n) / (-odeDenPlus K γc γd f g n (wPlus n)) ≤
          (-odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) /
            (-odeDenPlus K γc γd f g n (p₂ n)) := by
        refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith : δPlus * Δ n ≤
          -odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) (by linarith))
        exact div_le_div_of_nonneg_left (mul_nonneg hδP.le (sub_pos.mpr h12).le)
          (by linarith) (neg_le_neg hBw_le_B2)
      have hΔ'_ge : cK * δPlus * (f (u n) / effSurvival f (u n)) * Δ n ≤
          cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n) := by
        have hmul := mul_le_mul_of_nonneg_left (hstep2.trans hstep1) hcK_pos.le
        rw [hB_eq] at hmul
        have hrew : cK * ((δPlus * Δ n) / (effSurvival f (u n) / f (u n))) =
            cK * δPlus * (f (u n) / effSurvival f (u n)) * Δ n := by
          field_simp [(hFb_pos (u n)).ne', (hf_pos (u n)).ne']
        have hrhs : cK * ((-odeNumA K γc γd g n (p₁ n)) / (-odeDenPlus K γc γd f g n (p₁ n)) -
            (-odeNumA K γc γd g n (p₂ n)) / (-odeDenPlus K γc γd f g n (p₂ n))) =
            cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n) := by
          rw [neg_div_neg_eq, neg_div_neg_eq]; ring
        linarith
      have hu'_bnd : pExp * u' ≤ cK * δPlus := by
        have h1 : δPlus * u' ≤ c := by nlinarith [hdgP (u n) hun_ge]
        dsimp [pExp]; rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hcK_pos.le hδP.le)]
      have hpow_sub : (effSurvival f (u n)) ^ (pExp - 1) =
          (effSurvival f (u n)) ^ pExp / effSurvival f (u n) := by
        rw [Real.rpow_sub (hFb_pos (u n)), Real.rpow_one]
      have hfac : (cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n)) *
            (effSurvival f (u n)) ^ pExp +
          Δ n * (-f (u n) * u' * pExp * (effSurvival f (u n)) ^ (pExp - 1)) =
          ((cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n)) -
            pExp * u' * (f (u n) / effSurvival f (u n)) * Δ n) *
            (effSurvival f (u n)) ^ pExp := by
        rw [hpow_sub]; field_simp [(hFb_pos (u n)).ne']; ring
      dsimp only [cK] at hfac; rw [hfac]
      refine mul_nonneg ?_ (Real.rpow_pos_of_pos (hFb_pos (u n)) pExp).le
      have h2 := mul_le_mul_of_nonneg_right hu'_bnd
        (mul_nonneg (div_nonneg (hf_pos (u n)).le (hFb_pos (u n)).le) (sub_pos.mpr h12).le)
      dsimp only [cK] at hΔ'_ge h2; linarith
    exact monotoneOn_of_deriv_nonneg (convex_Ici m₀) (hΔ_c.mul hFbp_c.continuousOn)
      (fun n hn ↦ let ⟨_, hd, _⟩ := hΨ_d n (interior_subset hn)
        hd.differentiableAt.differentiableWithinAt)
      (fun n hn ↦ let ⟨_, hd, hge⟩ := hΨ_d n (interior_subset hn); hd.deriv.symm ▸ hge)
  have hΨm₀_pos : 0 < Ψ m₀ :=
    mul_pos (sub_pos.mpr (hlt m₀ hm₀_pos)) (Real.rpow_pos_of_pos (hFb_pos (u m₀)) pExp)
  have hgap_bnd : ∀ n ≥ 0, vPlus n - wPlus n ≤ (vPlus 0 - wPlus 0) + (Cg / δ - 1) * (u n - z0) :=
    fun n hn ↦ by
      have hmvt := mvt_upper_of_hasDerivAt (φ := fun s ↦ vPlus s - wPlus s)
        (M := c * (1 / δ - 1 / Cg)) hn
        ((hvP_s.2.1.sub (hwP_eq ▸ hw_s.2.2.1).continuousOn).mono fun _ h ↦ h.1)
        (fun t ht ↦ let ⟨_, hv'_d, _⟩ := hvP_s.2.2.2 t ht.1.le
          let ⟨_, hw'_d, _⟩ := hw_s.2.2.2.2.2.2 t
          (hv'_d.sub (hwP_eq ▸ hw'_d)).deriv.symm ▸ (hv'_d.sub (hwP_eq ▸ hw'_d)))
        (fun t ht ↦ by
          obtain ⟨v', hv'_d, _, hv'_u⟩ := hvP_s.2.2.2 t ht.1.le
          obtain ⟨w', hw'_d, hw'_l, _, _⟩ := hw_s.2.2.2.2.2.2 t
          rw [(hv'_d.sub (hwP_eq ▸ hw'_d)).deriv]; dsimp [c, k] at *
          linarith [show c * (1 / δ - 1 / Cg) = c / δ - c / Cg by ring])
      have hδCg : 0 ≤ 1 / δ - 1 / Cg := by
        rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hδ ((hg_bnd 0).1.trans (hg_bnd 0).2)
      have hmul := mul_le_mul_of_nonneg_left (hu_ge n hn) hδCg
      have halg : (1 / δ - 1 / Cg) * (Cg * (u n - z0)) = (Cg / δ - 1) * (u n - z0) := by
        field_simp [hδ.ne', hCg.ne']
      linarith
  have hexp_eq : pExp⁻¹ = ((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2) := by
    dsimp [pExp, cK, c, k]; field_simp [hγc.ne']; ring
  have hlim1 := tendsto_abs_mul_rpow_of_tail hpExp_pos hFb_pos (hexp_eq ▸ htailP)
  have hlim0 := tendsto_rpow_of_abs_mul_rpow hFb_pos
    ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ by
      rw [abs_of_pos (by linarith)]; exact hz) hlim1
  let C₁ : ℝ := vPlus 0 - wPlus 0 - (Cg / δ - 1) * z0; let C₂ : ℝ := Cg / δ - 1
  have hlim_rhs : Tendsto (fun n : ℝ ↦ (C₁ + C₂ * |u n|) * (effSurvival f (u n)) ^ pExp)
      atTop (𝓝 0) := by
    have hsum := (hlim0.const_mul C₁).add (hlim1.const_mul C₂)
    simp only [mul_zero, add_zero] at hsum
    exact (hsum.comp hu_top).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hle_zero : Ψ m₀ ≤ 0 := ge_of_tendsto hlim_rhs <| by
    filter_upwards [eventually_ge_atTop m₀, hu_top.eventually (eventually_ge_atTop (0 : ℝ))]
      with n hn hun0
    change 0 ≤ u n at hun0
    have hn_pos : 0 < n := lt_of_lt_of_le hm₀_pos hn
    have hΔ_le : Δ n ≤ vPlus n - wPlus n := by
      have := h1_enc.2.1 n hn_pos; have := h2_enc.2.1 n hn_pos; dsimp [Δ, vPlus, wPlus]; linarith
    have hvw : vPlus n - wPlus n ≤ C₁ + C₂ * |u n| := by
      have hgap := hgap_bnd n hn_pos.le
      dsimp [C₁, C₂]; rw [abs_of_nonneg hun0]; linarith
    exact (hΨ_mono (mem_Ici.mpr le_rfl) hn hn).trans (mul_le_mul_of_nonneg_right (hΔ_le.trans hvw)
      (Real.rpow_pos_of_pos (hFb_pos (u n)) pExp).le)
  linarith

/-- **Left half-line uniqueness (`July26.tex:1073-1107`)**: under `ODEBarrierHypotheses` and
`AssODEUni`, any two solutions of the oligopoly ODE agree on `(-∞, 0)`. -/
private theorem odeSol_unique_on_Iio_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ (Set.Iio 0) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  intro n hn; by_contra hne
  rcases odeSol_strict_order_Iio hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ⟨n, hn, hne⟩ with h | h
  · exact gronwall_contra_Iio hB hUni hp₂ hp₁ h
  · exact gronwall_contra_Iio hB hUni hp₁ hp₂ h

/-- **Right half-line uniqueness (`July26.tex:1073-1107`)**: under `ODEBarrierHypotheses` and
`AssODEUni`, any two solutions of the oligopoly ODE agree on `(0, ∞)`. -/
private theorem odeSol_unique_on_Ioi_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ (Set.Ioi 0) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  intro n hn; by_contra hne
  rcases odeSol_strict_order_Ioi hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ⟨n, hn, hne⟩ with h | h
  · exact gronwall_contra_Ioi hB hUni hp₂ hp₁ h
  · exact gronwall_contra_Ioi hB hUni hp₁ hp₂ h

/-- **Global uniqueness on `ℝ \ {0}` (`\label{thm:ODE}`, `July26.tex:1073-1107`)**: under
`ODEBarrierHypotheses` and `AssODEUni`, any two solutions of the oligopoly ODE agree on
`{0}ᶜ`. -/
private theorem odeSol_unique_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ ({0}ᶜ) := fun _ hn ↦
  (lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn)).elim
    (fun h ↦ odeSol_unique_on_Iio_of_barrier hB hUni hp₁ hp₂ h)
    (fun h ↦ odeSol_unique_on_Ioi_of_barrier hB hUni hp₁ hp₂ h)


private lemma tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => x ^ α * Real.exp (-r * x)) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil (max α 0)
  let k : ℕ := m + 1
  have hdom : Tendsto (fun x : ℝ => ((k.factorial : ℝ) / r ^ k) * (1 / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using h1.const_mul ((k.factorial : ℝ) / r ^ k)
  refine squeeze_zero' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx =>
      mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le α) (Real.exp_pos _).le)
    ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => ?_) hdom
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hpow : x ^ α ≤ x ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx.le ((le_max_left α 0).trans (Nat.le_ceil _))
  have hexp_le : (r * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (r * x) :=
    Real.pow_div_factorial_le_exp (r * x) (mul_nonneg hr.le hx_pos.le) k
  have hexp_inv : Real.exp (-r * x) ≤ (k.factorial : ℝ) / (r * x) ^ k := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (pow_pos (mul_pos hr hx_pos) k), mul_comm]
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    have h1 := (div_le_iff₀ hfac).mp hexp_le
    linarith
  have hmul : x ^ α * Real.exp (-r * x) ≤ x ^ m * ((k.factorial : ℝ) / (r * x) ^ k) :=
    mul_le_mul hpow hexp_inv (Real.exp_pos _).le (pow_nonneg hx_pos.le _)
  have heq : x ^ m * ((k.factorial : ℝ) / (r * x) ^ k) = ((k.factorial : ℝ) / r ^ k) * (1 / x) := by
    have hpow_k : x ^ k = x ^ m * x := by dsimp only [k]; rw [pow_succ]
    rw [mul_pow, hpow_k]
    have hne1 : r ^ k ≠ 0 := (pow_pos hr k).ne'
    have hne2 : x ^ m ≠ 0 := (pow_pos hx_pos m).ne'
    field_simp [hne1, hne2, hx_pos.ne']
  linarith

private lemma params_satisfies_assODEUni (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) : AssODEUni M.K M.γc M.γd (dens M) (condMean M) := by
  have hfS := PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := posLogConcavePDF_scaledPDF (PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hf_lc : PosLogConcavePDF (dens M) := dens_eq_pdfConv hS.2.1 ▸ posLogConcavePDF_pdfConv hfS hfM
  have hf_cd : ContDiff ℝ 1 (dens M) := dens_eq_pdfConv hS.2.1 ▸ contDiff_pdfConv hfS hfM
  have hg_cd : ContDiff ℝ 1 (condMean M) := condMean_eq_condMeanConvPDF hS.2.1 ▸ contDiff_condMeanConvPDF hfS hfM
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_one_sub_deriv_of_params M hS h21 h37
  obtain ⟨C₁, _, r₁, hr₁, hF_dec⟩ := hf_lc.cdf_le_exp_decay
  obtain ⟨C₂, _, r₂, hr₂, hFb_dec⟩ := hf_lc.survival_le_exp_decay
  let α : ℝ := ((M.K : ℝ) + M.γd / M.γc) / (((M.K : ℝ) - 1) * δ ^ 2)
  have hF_lim : Tendsto (fun z : ℝ => |z| ^ α * effCDF (dens M) z) atBot (𝓝 0) := by
    have hexp : Tendsto (fun z : ℝ => C₁ * (|z| ^ α * Real.exp (r₁ * z))) atBot (𝓝 (C₁ * 0)) := by
      have hpos := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α r₁ hr₁
      refine ((hpos.comp tendsto_neg_atBot_atTop).congr' ?_).const_mul C₁
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      simp only [Function.comp_apply, abs_of_neg hz, mul_neg, neg_mul, neg_neg]
    rw [mul_zero] at hexp
    exact squeeze_zero'
      (Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α) (hf_lc.cdf_pos z).le)
      (Eventually.of_forall fun z => by
        calc |z| ^ α * effCDF (dens M) z ≤ |z| ^ α * (C₁ * Real.exp (r₁ * z)) :=
              mul_le_mul_of_nonneg_left (hF_dec z) (Real.rpow_nonneg (abs_nonneg z) α)
          _ = C₁ * (|z| ^ α * Real.exp (r₁ * z)) := by ring) hexp
  have hFb_lim : Tendsto (fun z : ℝ => |z| ^ α * effSurvival (dens M) z) atTop (𝓝 0) := by
    have hexp : Tendsto (fun z : ℝ => C₂ * (|z| ^ α * Real.exp (-r₂ * z))) atTop (𝓝 (C₂ * 0)) := by
      have hpos := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α r₂ hr₂
      refine (hpos.congr' ?_).const_mul C₂
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [abs_of_pos hz]
    rw [mul_zero] at hexp
    exact squeeze_zero'
      (Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α) (hf_lc.survival_pos z).le)
      (Eventually.of_forall fun z => by
        calc |z| ^ α * effSurvival (dens M) z ≤ |z| ^ α * (C₂ * Real.exp (-r₂ * z)) :=
              mul_le_mul_of_nonneg_left (hFb_dec z) (Real.rpow_nonneg (abs_nonneg z) α)
          _ = C₂ * (|z| ^ α * Real.exp (-r₂ * z)) := by ring) hexp
  rw [assODEUni_def]
  exact ⟨hf_cd, hg_cd, 0, 0, δ, δ, le_rfl, le_rfl, hδ, hδ, fun y _ => hδ_le y, fun y _ => hδ_le y, hF_lim, hFb_lim⟩

private lemma isODESol_iff_isOligopolyODESol (M : Params) (p : ℝ → ℝ) :
    IsODESol M p ↔ IsOligopolyODESol M.K M.γc M.γd (dens M) (condMean M) p := by
  have harg : ∀ n, odeArg M p n = p n + (M.K : ℝ) * M.γc * n := fun n => by unfold odeArg; ring
  have hcore : ∀ n, odeCore M p n = odeNumA M.K M.γc M.γd (condMean M) n (p n) := fun n => by
    unfold odeCore odeNumA; rw [harg]
  have hnum : ∀ n, odeNum M p n = ((M.K : ℝ) - 1) * M.γc * odeNumA M.K M.γc M.γd (condMean M) n (p n) := fun n => by
    unfold odeNum; rw [hcore]
  have hdenM : ∀ n, odeDenNeg M p n = odeDenMinus M.K M.γc M.γd (dens M) (condMean M) n (p n) := fun n => by
    unfold odeDenNeg odeDenMinus cdf effCDF; rw [harg, hcore]
  have hdenP : ∀ n, odeDenPos M p n = odeDenPlus M.K M.γc M.γd (dens M) (condMean M) n (p n) := fun n => by
    unfold odeDenPos odeDenPlus surv effSurvival; rw [harg, hcore]
  unfold IsODESol ODEHolds IsOligopolyODESol
  simp only [hnum, hdenM, hdenP]

end LiqProvThm38

open LiqProvision.Oligopoly

theorem solution (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) :
    ∃ p : ℝ → ℝ, IsODESol M p ∧ ∀ q : ℝ → ℝ, IsODESol M q → Set.EqOn q p {0}ᶜ := by
  obtain ⟨δ, Cf, hB⟩ := LiqProvThm38.params_satisfies_barrier_hypotheses M hS h21 h37
  have hUni := LiqProvThm38.params_satisfies_assODEUni M hS h21 h37
  obtain ⟨p, hp_sol, _⟩ := LiqProvThm38.exists_oligopolyODESol_of_barrier hB
  refine ⟨p, (LiqProvThm38.isODESol_iff_isOligopolyODESol M p).mpr hp_sol, fun q hq => ?_⟩
  exact LiqProvThm38.odeSol_unique_of_barrier hB hUni
    ((LiqProvThm38.isODESol_iff_isOligopolyODESol M q).mp hq) hp_sol

