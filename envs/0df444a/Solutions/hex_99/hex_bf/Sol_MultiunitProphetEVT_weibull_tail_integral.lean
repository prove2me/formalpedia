-- Prove2me | solution 1 for MultiunitProphetEVT.weibull_tail_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:46.081029+00:00
-- url     : https://prove2.me/submissions/352de8d4-e925-4679-8d7b-ebdb96d377e3

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_84.hex_2b.Thm_MultiunitProphetEVT_weibull_tail_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma tailF_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ} (hxy : x ≤ y) :
    tailF μ y ≤ tailF μ x := by
  unfold tailF; linarith [(cdf μ).mono hxy]

private lemma tailF_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : 0 ≤ tailF μ x := by
  unfold tailF; linarith [cdf_le_one μ x]

private lemma tailF_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : tailF μ x ≤ 1 := by
  unfold tailF; linarith [cdf_nonneg μ x]

private lemma tailF_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (tailF μ) := by
  have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
  unfold tailF; exact measurable_const.sub this

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      Tendsto (fun s : ℝ => (∫ u in Ioi (xs - s), tailF μ u) / (s * tailF μ (xs - s)))
        (nhdsWithin 0 (Ioi 0)) (nhds (-γ / (1 - γ))) := by
  obtain ⟨hpos, hrv⟩ := weibull_tail_regVar μ hμ γ hγ hD xs hxs
  have hzero : ∀ u : ℝ, xs ≤ u → tailF μ u = 0 := by
    intro u hu
    have h1 := (cdf μ).mono hu
    rw [hxs.1] at h1
    unfold tailF; linarith [cdf_le_one μ u]
  -- integrability
  have hintIoc : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioc x xs) := by
    intro x
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
      (tailF_meas μ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tailF_nonneg μ y)]; exact tailF_le_one μ y
  have hIoi_eq : ∀ x : ℝ, x ≤ xs → (∫ u in Ioi x, tailF μ u) = ∫ u in Ioc x xs, tailF μ u := by
    intro x hx
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintIoc x)]
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => hzero u (le_of_lt hu))]
      simp
    · exact (integrableOn_zero).congr_fun (fun u hu => (hzero u (le_of_lt hu)).symm)
        measurableSet_Ioi
  have hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x) := by
    intro x
    have hz : IntegrableOn (tailF μ) (Ioi xs) :=
      (integrableOn_zero).congr_fun (fun u hu => (hzero u (le_of_lt hu)).symm) measurableSet_Ioi
    rcases le_or_gt x xs with hx | hx
    · rw [← Ioc_union_Ioi_eq_Ioi hx]; exact (hintIoc x).union hz
    · exact hz.mono_set (Ioi_subset_Ioi hx.le)
  refine ⟨hint, ?_⟩
  -- the normalized integral as an integral over [0,1]
  have hrep : ∀ s : ℝ, 0 < s → (∫ u in Ioi (xs - s), tailF μ u) / (s * tailF μ (xs - s)) =
      ∫ v in (0 : ℝ)..1, tailF μ (xs - s * v) / tailF μ (xs - s) := by
    intro s hs
    rw [hIoi_eq _ (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
    have h1 : (∫ u in (xs - s)..xs, tailF μ u) = ∫ v in (0 : ℝ)..s, tailF μ (xs - v) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => tailF μ u) xs]
      simp
    have h2 : (∫ v in (0 : ℝ)..s, tailF μ (xs - v)) = s * ∫ v in (0 : ℝ)..1, tailF μ (xs - s * v) := by
      have := intervalIntegral.integral_comp_mul_left (fun v => tailF μ (xs - v)) (c := s) hs.ne'
        (a := 0) (b := 1)
      simp only [mul_zero, mul_one] at this
      rw [this, smul_eq_mul]; field_simp
    rw [h1, h2, intervalIntegral.integral_div]
    have := hpos s hs
    field_simp
  -- limit value
  have hval : (∫ v in (0 : ℝ)..1, v ^ (-1 / γ)) = -γ / (1 - γ) := by
    have hr : (-1 : ℝ) < -1 / γ := by
      have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      linarith
    rw [integral_rpow (Or.inl hr)]
    rw [Real.one_rpow, Real.zero_rpow (by
      have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      linarith)]
    have h1 : -1 / γ + 1 ≠ 0 := by
      have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      linarith
    have h2 : (1 : ℝ) - γ ≠ 0 := by linarith
    rw [sub_zero, div_eq_div_iff h1 h2]
    have e : -γ * (-1 / γ) = 1 := by field_simp; exact div_self hγ.ne
    linear_combination -e
  rw [← hval]
  have hDCT : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..1, tailF μ (xs - s * v) / tailF μ (xs - s))
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ v in (0 : ℝ)..1, v ^ (-1 / γ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (((tailF_meas μ).comp (measurable_const.sub (measurable_const.mul measurable_id))).div_const
        _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      obtain ⟨hv0, hv1⟩ := hv
      have hT := hpos s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (tailF_nonneg μ _) hT.le),
        div_le_one hT]
      apply tailF_anti
      have hs' : (0 : ℝ) < s := hs
      have : s * v ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hv1 hs'.le]
      linarith
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      have := hrv v hv.1
      refine this.congr (fun s => ?_)
      rw [mul_comm v s]
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hrep s hs).symm
