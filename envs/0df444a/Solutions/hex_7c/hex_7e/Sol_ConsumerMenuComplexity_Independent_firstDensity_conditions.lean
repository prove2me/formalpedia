-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.firstDensity_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:41:43.516826+00:00
-- url     : https://prove2.me/submissions/7594040e-de68-4b05-8696-37d513ca525d

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace DensAux
open Real

lemma raw_pos_eq (v : ℝ) (hv : 0 < v) :
    rawDensity v = exp (-v) * (if v ≤ 2 then sqrt ((v + 2) / v) else sqrt 2) := by
  simp [rawDensity, hv]

lemma raw_nonpos (v : ℝ) (hv : v ≤ 0) : rawDensity v = 0 := by
  simp [rawDensity, not_lt.2 hv]

lemma raw_nonneg (v : ℝ) : 0 ≤ rawDensity v := by
  unfold rawDensity; split_ifs <;> positivity

lemma raw_pos (v : ℝ) (hv : 0 < v) : 0 < rawDensity v := by
  rw [raw_pos_eq v hv]
  split_ifs with h
  · exact mul_pos (exp_pos _) (Real.sqrt_pos.2 (by positivity))
  · exact mul_pos (exp_pos _) (Real.sqrt_pos.2 (by norm_num))

lemma measurable_raw : Measurable rawDensity := by
  unfold rawDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine (by fun_prop : Measurable fun v : ℝ => exp (-v)).mul ?_
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma sqrt_le_two {x : ℝ} (hx : x ≤ 4) : sqrt x ≤ 2 := by
  calc sqrt x ≤ sqrt 4 := Real.sqrt_le_sqrt hx
    _ = 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma rpow_half_sub_one {v : ℝ} (hv : 0 < v) : v ^ ((1/2 : ℝ) - 1) = 1 / sqrt v := by
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, one_div]

lemma rpow_three_half_sub_one {v : ℝ} (hv : 0 < v) : v ^ ((3/2 : ℝ) - 1) = sqrt v := by
  rw [show (3/2 : ℝ) - 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]

lemma raw_bound (v : ℝ) (hv : 0 < v) :
    rawDensity v ≤ 2 * (exp (-v) * v ^ ((1/2 : ℝ) - 1)) + 2 * (exp (-v) * v ^ ((1 : ℝ) - 1)) := by
  rw [raw_pos_eq v hv, rpow_half_sub_one hv]
  have he := exp_pos (-v)
  have hs := Real.sqrt_pos.2 hv
  have h1 : (0:ℝ) ≤ 2 * (exp (-v) * v ^ ((1 : ℝ) - 1)) := by positivity
  have h2 : (0:ℝ) ≤ 2 * (exp (-v) * (1 / sqrt v)) := by positivity
  split_ifs with h
  · rw [Real.sqrt_div (by linarith)]
    have : sqrt (v + 2) / sqrt v ≤ 2 * (1 / sqrt v) := by
      have h4 := sqrt_le_two (x := v + 2) (by linarith)
      have hp : 0 < 1 / sqrt v := by positivity
      calc sqrt (v + 2) / sqrt v = sqrt (v + 2) * (1 / sqrt v) := by ring
        _ ≤ 2 * (1 / sqrt v) := mul_le_mul_of_nonneg_right h4 hp.le
    have := mul_le_mul_of_nonneg_left this he.le
    have e : rexp (-v) * (2 * (1 / sqrt v)) = 2 * (rexp (-v) * (1 / sqrt v)) := by ring
    refine le_trans this ?_
    rw [e]
    exact le_add_of_nonneg_right h1
  · have : sqrt 2 ≤ 2 := sqrt_le_two (by norm_num)
    simp only [sub_self, Real.rpow_zero, mul_one]
    nlinarith

lemma mean_bound (v : ℝ) (hv : 0 < v) :
    v * rawDensity v ≤
      2 * (exp (-v) * v ^ ((3/2 : ℝ) - 1)) + 2 * (exp (-v) * v ^ ((2 : ℝ) - 1)) := by
  rw [raw_pos_eq v hv, rpow_three_half_sub_one hv]
  have he := exp_pos (-v)
  have hs := Real.sqrt_pos.2 hv
  have h1 : (0:ℝ) ≤ 2 * (exp (-v) * v ^ ((2 : ℝ) - 1)) := by positivity
  have h2 : (0:ℝ) ≤ 2 * (exp (-v) * sqrt v) := by positivity
  split_ifs with h
  · rw [Real.sqrt_div (by linarith)]
    have e : v * (sqrt (v + 2) / sqrt v) = sqrt v * sqrt (v + 2) := by
      calc v * (sqrt (v + 2) / sqrt v) = (sqrt v * sqrt v) * (sqrt (v + 2) / sqrt v) := by
            rw [Real.mul_self_sqrt hv.le]
        _ = sqrt v * sqrt (v + 2) := by field_simp
    have : sqrt v * sqrt (v + 2) ≤ sqrt v * 2 :=
      mul_le_mul_of_nonneg_left (sqrt_le_two (by linarith)) hs.le
    calc v * (exp (-v) * (sqrt (v + 2) / sqrt v)) = exp (-v) * (v * (sqrt (v + 2) / sqrt v)) := by ring
      _ ≤ exp (-v) * (sqrt v * 2) := by rw [e]; exact mul_le_mul_of_nonneg_left this he.le
      _ ≤ _ := by nlinarith
  · have : sqrt 2 ≤ 2 := sqrt_le_two (by norm_num)
    simp only [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    nlinarith [mul_pos he hv]

lemma integrableOn_raw : IntegrableOn rawDensity (Set.Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => 2 * (exp (-v) * v ^ ((1/2 : ℝ) - 1)) +
      2 * (exp (-v) * v ^ ((1 : ℝ) - 1))) (Set.Ioi 0) :=
    ((GammaIntegral_convergent (by norm_num : (0:ℝ) < 1/2)).const_mul 2).add
      ((GammaIntegral_convergent one_pos).const_mul 2)
  refine Integrable.mono' hg measurable_raw.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (raw_nonneg v)]
  exact raw_bound v hv

lemma integrable_raw : Integrable rawDensity :=
  integrableOn_raw.integrable_of_forall_notMem_eq_zero
    (fun x hx => raw_nonpos x (not_lt.1 hx))

lemma integrableOn_mean : IntegrableOn (fun v => v * rawDensity v) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => 2 * (exp (-v) * v ^ ((3/2 : ℝ) - 1)) +
      2 * (exp (-v) * v ^ ((2 : ℝ) - 1))) (Set.Ioi 0) :=
    ((GammaIntegral_convergent (by norm_num : (0:ℝ) < 3/2)).const_mul 2).add
      ((GammaIntegral_convergent two_pos).const_mul 2)
  refine Integrable.mono' hg (measurable_id.mul measurable_raw).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hv) (raw_nonneg v))]
  exact mean_bound v hv

lemma integral_raw_pos : 0 < ∫ v : ℝ, rawDensity v := by
  rw [integral_pos_iff_support_of_nonneg (fun v => raw_nonneg v) integrable_raw]
  have hsub : Set.Ioi (0:ℝ) ⊆ Function.support rawDensity :=
    fun v hv => (raw_pos v hv).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

lemma normalizer_pos : 0 < normalizer := inv_pos.2 integral_raw_pos

lemma firstDensity_nonneg (v : ℝ) : 0 ≤ firstDensity v :=
  mul_nonneg normalizer_pos.le (raw_nonneg v)

lemma firstDensity_pos (v : ℝ) (hv : 0 < v) : 0 < firstDensity v :=
  mul_pos normalizer_pos (raw_pos v hv)

lemma isDensity_first : IsDensity firstDensity := by
  refine ⟨measurable_const.mul measurable_raw, firstDensity_nonneg, fun v hv => ?_, ?_⟩
  · simp [firstDensity, raw_nonpos v hv]
  · have hI : Integrable firstDensity := integrable_raw.const_mul normalizer
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ firstDensity_nonneg)]
    simp only [firstDensity]
    rw [integral_const_mul, normalizer, inv_mul_cancel₀ integral_raw_pos.ne', ENNReal.ofReal_one]

lemma mean_first : Integrable (fun v : ℝ≥0 => (v : ℝ)) firstLaw := by
  unfold firstLaw densityLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  change Integrable _ (volume.withDensity fun v => ((firstDensity v).toNNReal : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul isDensity_first.1.real_toNNReal]
  have hon : IntegrableOn (fun v => normalizer * (v * rawDensity v)) (Set.Ioi 0) :=
    integrableOn_mean.const_mul _
  refine (hon.congr_fun (fun v hv => ?_) measurableSet_Ioi).integrable_of_forall_notMem_eq_zero
    (fun v hv => ?_)
  · simp only [Function.comp, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (firstDensity_nonneg v), Real.coe_toNNReal _ (le_of_lt (Set.mem_Ioi.1 hv))]
    simp only [firstDensity]
    ring
  · have hv' : v ≤ 0 := not_lt.1 hv
    simp [firstDensity, raw_nonpos v hv']

lemma mean_uniform : Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw := by
  unfold uniformLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  exact ((NNReal.continuous_coe.comp continuous_real_toNNReal).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self

end DensAux
end ConsumerMenuComplexity.Independent

namespace ConsumerMenuComplexity.Independent
namespace DensAux
open Real Filter Topology

noncomputable def hL (y : ℝ) : ℝ := normalizer * (exp (-y) * sqrt ((y + 2) / y))
noncomputable def hR (y : ℝ) : ℝ := normalizer * (exp (-y) * sqrt 2)

lemma f_eq_hL {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) : firstDensity y = hL y := by
  simp [firstDensity, hL, raw_pos_eq y hy0, hy2]

lemma f_eq_hR {y : ℝ} (hy2 : 2 < y) : firstDensity y = hR y := by
  simp [firstDensity, hR, raw_pos_eq y (by linarith), not_le.2 hy2]

lemma f_eventually_hL {v : ℝ} (hv0 : 0 < v) (hv2 : v < 2) : firstDensity =ᶠ[𝓝 v] hL :=
  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hv0, hv2⟩) (fun y hy => f_eq_hL hy.1 hy.2.le)

lemma f_eventually_hR {v : ℝ} (hv2 : 2 < v) : firstDensity =ᶠ[𝓝 v] hR :=
  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv2) (fun y hy => f_eq_hR hy)

noncomputable def gL (y : ℝ) : ℝ := sqrt ((y + 2) / y)

lemma gL_pos {y : ℝ} (hy : 0 < y) : 0 < gL y := Real.sqrt_pos.2 (by positivity)

lemma gL_sq {y : ℝ} (hy : 0 < y) : gL y * gL y = (y + 2) / y :=
  Real.mul_self_sqrt (by positivity)

lemma hasDerivAt_hL {v : ℝ} (hv : 0 < v) :
    HasDerivAt hL (normalizer * (exp (-v) * (-1) * gL v +
      exp (-v) * (((1 * v - (v + 2) * 1) / v ^ 2) / (2 * gL v)))) v := by
  have h1 : HasDerivAt (fun y : ℝ => (y + 2) / y) ((1 * v - (v + 2) * 1) / v ^ 2) v :=
    ((hasDerivAt_id v).add_const 2).div (hasDerivAt_id v) hv.ne'
  have h2 := h1.sqrt (by positivity)
  have h3 : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-v) * (-1)) v := (hasDerivAt_neg v).exp
  exact (h3.mul h2).const_mul normalizer

lemma hasDerivAt_hR (v : ℝ) : HasDerivAt hR (normalizer * (exp (-v) * (-1) * sqrt 2)) v := by
  have h3 : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-v) * (-1)) v := (hasDerivAt_neg v).exp
  exact (h3.mul_const (sqrt 2)).const_mul normalizer

lemma sum_left {v : ℝ} (hv0 : 0 < v) (hv2 : v < 2) :
    firstDensity v + deriv firstDensity v = -(normalizer * exp (-v)) / (v ^ 2 * gL v) := by
  rw [((hasDerivAt_hL hv0).congr_of_eventuallyEq (f_eventually_hL hv0 hv2)).deriv,
    f_eq_hL hv0 hv2.le]
  have hg := gL_pos hv0
  simp only [hL]
  rw [show sqrt ((v + 2) / v) = gL v from rfl]
  field_simp
  ring

lemma sum_right {v : ℝ} (hv2 : 2 < v) : firstDensity v + deriv firstDensity v = 0 := by
  rw [((hasDerivAt_hR v).congr_of_eventuallyEq (f_eventually_hR hv2)).deriv, f_eq_hR hv2]
  simp only [hR]; ring

lemma F2_first : F2 firstDensity := by
  intro v hv hd
  rcases lt_trichotomy v 2 with h | h | h
  · rw [sum_left hv h]
    have := gL_pos hv
    have := normalizer_pos
    have : 0 < normalizer * exp (-v) := mul_pos normalizer_pos (exp_pos _)
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · subst h
    have hw : HasDerivWithinAt firstDensity (normalizer * (exp (-2) * (-1) * sqrt 2))
        (Set.Ici 2) 2 := by
      refine (hasDerivAt_hR 2).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.1 hy) with h' | h'
        · subst h'
          simp [firstDensity, hR, raw_pos_eq 2 two_pos] <;> norm_num
        · exact f_eq_hR h'
      · simp [firstDensity, hR, raw_pos_eq 2 two_pos] <;> norm_num
    have hu := (uniqueDiffWithinAt_Ici (2:ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hw
    rw [hu]
    have : firstDensity 2 = normalizer * (exp (-2) * sqrt 2) := by
      simp [firstDensity, raw_pos_eq 2 two_pos] <;> norm_num
    rw [this]; ring_nf; try rfl
  · rw [sum_right h]

lemma F3_first : F3 firstDensity (1 / 8) := by
  refine ⟨fun v hv _ => firstDensity_pos v hv, ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioo (fun v hv => ?_)
  rw [sum_left hv.1 hv.2, targetUtility, if_pos hv.2.le, f_eq_hL hv.1 hv.2.le]
  have hg := gL_pos hv.1
  have hsq := gL_sq hv.1
  have hv0 := hv.1
  simp only [hL]
  rw [show sqrt ((v + 2) / v) = gL v from rfl]
  field_simp
  field_simp at hsq
  linear_combination (4 * normalizer * exp (-v)) * hsq

lemma F4_first : F4 firstDensity :=
  ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => sum_right hv)

lemma F1_first : F1 firstDensity := by
  refine ⟨?_, ?_, ?_, ?_, mean_first⟩
  · -- continuity
    have hEq : Set.EqOn firstDensity
        (fun y => normalizer * (exp (-y) * sqrt ((min y 2 + 2) / min y 2))) (Set.Ioi 0) := by
      intro y hy
      simp only [firstDensity, raw_pos_eq y hy]
      split_ifs with h
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_lt (not_le.1 h))]; norm_num
    refine ContinuousOn.congr ?_ hEq
    refine continuousOn_of_forall_continuousAt (fun y hy => ?_)
    have hm : ContinuousAt (fun y : ℝ => min y 2) y := (continuous_id.min continuous_const).continuousAt
    have hm0 : min y 2 ≠ 0 := (lt_min (Set.mem_Ioi.1 hy) two_pos).ne'
    exact continuousAt_const.mul ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (((hm.add continuousAt_const).div hm hm0).sqrt))
  · refine ⟨{2}, fun a b _ => (Set.finite_singleton 2).subset Set.inter_subset_left, ?_⟩
    intro y hy
    have hy0 : 0 < y := hy.1
    have hy2 : y ≠ 2 := hy.2
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_gt_of_ne hy2 with h | h
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (f_eventually_hL hy0 h)
      have hne : (y + 2) / y ≠ 0 := by positivity
      exact contDiffAt_const.mul ((Real.contDiff_exp.comp contDiff_neg).contDiffAt.mul
        (((contDiffAt_id.add contDiffAt_const).div contDiffAt_id hy0.ne').sqrt hne))
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (f_eventually_hR h)
      exact contDiffAt_const.mul ((Real.contDiff_exp.comp contDiff_neg).contDiffAt.mul
        contDiffAt_const)
  · -- limit at 0+
    have hT : Continuous (fun y : ℝ => normalizer * (exp (-y) * sqrt (y * (y + 2)))) := by
      fun_prop
    have h0 := (hT.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [neg_zero, Real.exp_zero, zero_mul, Real.sqrt_zero, mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (two_pos : (0:ℝ) < 2)] with y hy
    rw [f_eq_hL hy.1 hy.2.le, hL]
    have hy0 := hy.1.ne'
    have e : y * sqrt ((y + 2) / y) = sqrt (y * (y + 2)) := by
      calc y * sqrt ((y + 2) / y) = sqrt (y ^ 2) * sqrt ((y + 2) / y) := by
            rw [Real.sqrt_sq hy.1.le]
        _ = sqrt (y ^ 2 * ((y + 2) / y)) := (Real.sqrt_mul (sq_nonneg y) _).symm
        _ = sqrt (y * (y + 2)) := by
            congr 1
            first | (field_simp; done) | (field_simp; ring)
    rw [← e]; ring
  · -- limit at ∞
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (normalizer * sqrt 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 2] with y hy
    rw [f_eq_hR hy, hR]; ring

end DensAux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.DensAux

theorem solution :
    F1 firstDensity ∧ F2 firstDensity ∧ F3 firstDensity (1 / 8) ∧ F4 firstDensity :=
  ⟨F1_first, F2_first, F3_first, F4_first⟩
