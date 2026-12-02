-- Prove2me | solution 1 for RieszMF.Linear.remark_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:00:57.885003+00:00
-- url     : https://prove2.me/submissions/2cabb7e4-4053-492f-95f6-dadb6a29c44a

import Mathlib
import Definitions.hex_18.hex_4f.Def_RieszMF_Linear_Setting

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open RieszMF.Linear

namespace RMFHelp

lemma radial_ball (d : ℕ) (hd : 1 ≤ d) (b : ℝ) (hb : b < d) (R : ℝ) (hR : 0 < R) :
    Integrable (fun z : E d => (Iio R).indicator (fun y : ℝ => y ^ (-b)) ‖z‖) ∧
    ∫ z : E d, (Iio R).indicator (fun y : ℝ => y ^ (-b)) ‖z‖ =
      d * (volume : Measure (E d)).real (ball 0 1) * (R ^ ((d : ℝ) - b) / ((d : ℝ) - b)) := by
  have : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hdim : Module.finrank ℝ (E d) = d := by simp
  have key : ∀ y ∈ Ioi (0:ℝ), y ^ (Module.finrank ℝ (E d) - 1) • (Iio R).indicator (fun y : ℝ => y ^ (-b)) y
      = (Ioo 0 R).indicator (fun y => y ^ ((d : ℝ) - 1 - b)) y := by
    intro y hy
    simp only [mem_Ioi] at hy
    by_cases hyR : y < R
    · have h1 : y ∈ Iio R := hyR
      have h2 : y ∈ Ioo 0 R := ⟨hy, hyR⟩
      rw [indicator_of_mem h1, indicator_of_mem h2, hdim, smul_eq_mul]
      rw [show (d:ℝ) - 1 - b = ((d - 1 : ℕ) : ℝ) + (-b) by push_cast [Nat.cast_sub hd]; ring]
      rw [Real.rpow_add hy, Real.rpow_natCast]
    · rw [indicator_of_notMem (by simpa using hyR), indicator_of_notMem (by simp [hyR])]
      simp
  have hint : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - b)) (Ioo 0 R) := by
    have : IntervalIntegrable (fun y : ℝ => y ^ ((d : ℝ) - 1 - b)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (this.1).mono_set Ioo_subset_Ioc_self
  refine ⟨?_, ?_⟩
  · rw [integrable_fun_norm_addHaar]
    rw [integrableOn_congr_fun key measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hint).integrableOn
  · rw [integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi key,
      integral_indicator measurableSet_Ioo, hdim, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith))]
    simp only [nsmul_eq_mul, smul_eq_mul]
    rw [show (d:ℝ) - 1 - b + 1 = (d:ℝ) - b by ring, Real.zero_rpow (by linarith)]
    ring

/-- truncated kernel -/
noncomputable def kT (d : ℕ) (a R : ℝ) (z : E d) : ℝ := (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖

lemma kT_nonneg (d : ℕ) (a R : ℝ) (z : E d) : 0 ≤ kT d a R z := by
  unfold kT
  by_cases h : ‖z‖ ∈ Iio R
  · rw [indicator_of_mem h]; exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [indicator_of_notMem h]

lemma kT_measurable (d : ℕ) (a R : ℝ) : Measurable (kT d a R) := by
  unfold kT
  exact (Measurable.indicator (measurable_id.pow_const _) measurableSet_Iio).comp measurable_norm

lemma kT_eLpNorm (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 1 ≤ r)
    (har : a * r < d) (R : ℝ) (hR : 0 < R) :
    eLpNorm (kT d a R) (ENNReal.ofReal r) volume =
      ENNReal.ofReal ((d * (volume : Measure (E d)).real (ball 0 1) *
        (R ^ ((d : ℝ) - a * r) / ((d : ℝ) - a * r))) ^ (1 / r)) := by
  have hr0 : 0 < r := by linarith
  rw [eLpNorm_eq_eLpNorm' (by simpa using hr0) ENNReal.ofReal_ne_top, eLpNorm',
    ENNReal.toReal_ofReal hr0.le]
  have hpt : ∀ z : E d, ‖kT d a R z‖ₑ ^ r =
      ENNReal.ofReal ((Iio R).indicator (fun y : ℝ => y ^ (-(a * r))) ‖z‖) := by
    intro z
    rw [Real.enorm_eq_ofReal (kT_nonneg d a R z), ENNReal.ofReal_rpow_of_nonneg
      (kT_nonneg d a R z) hr0.le]
    congr 1
    unfold kT
    by_cases h : ‖z‖ ∈ Iio R
    · rw [indicator_of_mem h, indicator_of_mem h, ← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    · rw [indicator_of_notMem h, indicator_of_notMem h, Real.zero_rpow hr0.ne']
  simp_rw [hpt]
  obtain ⟨hI, hV⟩ := radial_ball d hd (a * r) har R hR
  rw [← ofReal_integral_eq_lintegral_ofReal hI, hV, ENNReal.ofReal_rpow_of_nonneg]
  · apply mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))
  · positivity
  · refine .of_forall fun z => ?_
    by_cases h : ‖z‖ ∈ Iio R
    · simp only [indicator_of_mem h, Pi.zero_apply]; exact Real.rpow_nonneg (norm_nonneg _) _
    · simp [indicator_of_notMem h]

lemma holder_kT (d : ℕ) (a : ℝ) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (f : E d → ℝ) (hf : AEStronglyMeasurable f volume) (x : E d) (R : ℝ) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (kT d a R (x - y)) ≤
      eLpNorm f p volume * eLpNorm (kT d a R) q volume := by
  have hmeas : Measurable (fun y : E d => kT d a R (x - y)) :=
    (kT_measurable d a R).comp (measurable_const.sub measurable_id)
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (μ := volume) (p := p) (q := q) (r := 1)
    hf hmeas.aestronglyMeasurable (fun u v : ℝ => u * v) 1
    (.of_forall fun y => by simp [norm_mul])
  rw [eLpNorm_one_eq_lintegral_enorm] at hH
  have hcomp : eLpNorm (fun y : E d => kT d a R (x - y)) q volume = eLpNorm (kT d a R) q volume :=
    eLpNorm_comp_measurePreserving (kT_measurable d a R).aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  rw [hcomp] at hH
  simp only [ENNReal.coe_one, one_mul] at hH
  refine le_trans (le_of_eq ?_) hH
  congr 1; ext y
  rw [enorm_mul, Real.enorm_eq_ofReal (kT_nonneg d a R _)]

lemma split_bound (d : ℕ) (a : ℝ) (ha : 0 < a) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (f : E d → ℝ) (hf : AEStronglyMeasurable f volume) (x : E d) (R : ℝ) (hR : 0 < R) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-a)) ≤
      eLpNorm f p volume * eLpNorm (kT d a R) q volume
        + ENNReal.ofReal (R ^ (-a)) * eLpNorm f 1 volume := by
  have hpt : ∀ z : E d, ENNReal.ofReal (‖z‖ ^ (-a)) ≤
      ENNReal.ofReal (kT d a R z) + ENNReal.ofReal (R ^ (-a)) := by
    intro z
    unfold kT
    by_cases h : ‖z‖ ∈ Iio R
    · rw [indicator_of_mem h]; exact le_self_add
    · rw [indicator_of_notMem h, ENNReal.ofReal_zero, zero_add]
      apply ENNReal.ofReal_le_ofReal
      simp only [mem_Iio, not_lt] at h
      exact Real.rpow_le_rpow_of_nonpos hR h (by linarith)
  have hmeas : Measurable (fun y : E d => kT d a R (x - y)) :=
    (kT_measurable d a R).comp (measurable_const.sub measurable_id)
  calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-a))
      ≤ ∫⁻ y, (‖f y‖ₑ * ENNReal.ofReal (kT d a R (x - y)) + ENNReal.ofReal (R ^ (-a)) * ‖f y‖ₑ) := by
        apply lintegral_mono
        intro y
        calc ‖f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-a))
            ≤ ‖f y‖ₑ * (ENNReal.ofReal (kT d a R (x - y)) + ENNReal.ofReal (R ^ (-a))) := by
              gcongr; exact hpt _
          _ = _ := by ring
    _ = (∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (kT d a R (x - y))) + ENNReal.ofReal (R ^ (-a)) * eLpNorm f 1 volume := by
        rw [lintegral_add_right' _ (hf.enorm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_enorm]
    _ ≤ _ := by
        gcongr ?_ + _
        exact holder_kT d a p q f hf x R

lemma rpow_opt (A B κ a r d : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hd : 0 < d) :
    B * (κ * ((A / B) ^ (r / d)) ^ ((d - a * r) / r)) + ((A / B) ^ (r / d)) ^ (-a) * A =
      (κ + 1) * A ^ (1 - a * r / d) * B ^ (a * r / d) := by
  have hAB : 0 < A / B := div_pos hA hB
  rw [← Real.rpow_mul hAB.le, ← Real.rpow_mul hAB.le]
  rw [show r / d * ((d - a * r) / r) = 1 - a * r / d by field_simp,
    show r / d * (-a) = -(a * r / d) by ring]
  rw [Real.div_rpow hA.le hB.le, Real.div_rpow hA.le hB.le]
  set θ := a * r / d
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, Real.rpow_sub hA, Real.rpow_sub hB,
    Real.rpow_one, Real.rpow_one]
  have hAθ : 0 < A ^ θ := Real.rpow_pos_of_pos hA θ
  have hBθ : 0 < B ^ θ := Real.rpow_pos_of_pos hB θ
  field_simp

lemma core_bound (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) (haq : a * q.toReal < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E d → ℝ, MemLp f 1 volume → MemLp f p volume → ∀ x : E d,
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-a)) ≤
        ENNReal.ofReal (C * (eLpNorm f 1 volume).toReal ^ (1 - a * q.toReal / d)
          * (eLpNorm f p volume).toReal ^ (a * q.toReal / d)) := by
  set r := q.toReal with hr_def
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hqt hq1; simpa using this
  have hr0 : 0 < r := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : q = ENNReal.ofReal r := by rw [hr_def, ENNReal.ofReal_toReal hqt]
  set ω := (volume : Measure (E d)).real (ball 0 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hdar : 0 < (d : ℝ) - a * r := by linarith
  set κ := ((d : ℝ) * ω / ((d : ℝ) - a * r)) ^ (1 / r) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (div_nonneg (mul_nonneg hd0.le hω) hdar.le) _
  have hker : ∀ R : ℝ, 0 < R → eLpNorm (kT d a R) q volume =
      ENNReal.ofReal (κ * R ^ (((d : ℝ) - a * r) / r)) := by
    intro R hR
    rw [hqr, kT_eLpNorm d hd a ha r hr1 (by simpa [hr_def] using haq) R hR]
    congr 1
    rw [hκ, ← mul_div_assoc, mul_div_right_comm, Real.mul_rpow, ← Real.rpow_mul hR.le, div_eq_mul_one_div ((d:ℝ) - a * r) r]
    · exact div_nonneg (mul_nonneg hd0.le hω) hdar.le
    · exact Real.rpow_nonneg hR.le _
  refine ⟨κ + 1, by linarith, fun f hf1 hfp x => ?_⟩
  set A := (eLpNorm f 1 volume).toReal
  set B := (eLpNorm f p volume).toReal
  have hA1 : eLpNorm f 1 volume = ENNReal.ofReal A := (ENNReal.ofReal_toReal hf1.2.ne).symm
  have hBp : eLpNorm f p volume = ENNReal.ofReal B := (ENNReal.ofReal_toReal hfp.2.ne).symm
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hp0 : p ≠ 0 := by
    intro h; subst h
    have := hpq.inv_add_inv_eq_one
    simp at this
  rcases hA0.lt_or_eq with hA | hA
  · rcases hB0.lt_or_eq with hB | hB
    · set R := (A / B) ^ (r / d)
      have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hA hB) _
      refine (split_bound d a ha p q f hf1.1 x R hR).trans (le_of_eq ?_)
      rw [hker R hR, hA1, hBp, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ← ENNReal.ofReal_add (mul_nonneg hB0 (mul_nonneg hκ0 (Real.rpow_nonneg hR.le _)))
          (mul_nonneg (Real.rpow_nonneg hR.le _) hA0)]
      congr 1
      exact rpow_opt A B κ a r d hA hB hr0 hd0
    · -- B = 0
      have : f =ᵐ[volume] 0 := by
        rw [← eLpNorm_eq_zero_iff hfp.1 hp0, hBp, ← hB, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae (g := fun _ => 0) (this.mono fun y hy => by simp [hy])]
      simp
  · have : f =ᵐ[volume] 0 := by
      rw [← eLpNorm_eq_zero_iff hf1.1 one_ne_zero, hA1, ← hA, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae (g := fun _ => 0) (this.mono fun y hy => by simp [hy])]
    simp

lemma kernel_integrable (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) (p q : ℝ≥0∞)
    [hpq : p.HolderConjugate q] (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) (haq : a * q.toReal < d)
    (f : E d → ℝ) (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume) (x : E d) :
    Integrable (fun y => f y * ‖x - y‖ ^ (-a)) volume := by
  obtain ⟨C, -, hC⟩ := core_bound d hd a ha p q hq1 hqt haq
  refine ⟨hf1.1.mul (by fun_prop : Measurable fun y : E d => ‖x - y‖ ^ (-a)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (le_of_eq ?_) ((hC f hf1 hfp x).trans_lt ENNReal.ofReal_lt_top)
  congr 1; ext y
  rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

lemma kernel_continuous (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) (p q : ℝ≥0∞)
    [hpq : p.HolderConjugate q] (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) (haq : a * q.toReal < d)
    (f : E d → ℝ) (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume) :
    Continuous (fun x => ∫ y, f y * ‖x - y‖ ^ (-a)) := by
  set r := q.toReal with hr_def
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hqt hq1; simpa using this
  have hr0 : 0 < r := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : q = ENNReal.ofReal r := by rw [hr_def, ENNReal.ofReal_toReal hqt]
  set ω := (volume : Measure (E d)).real (ball 0 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hdar : 0 < (d : ℝ) - a * r := by linarith
  set κ := ((d : ℝ) * ω / ((d : ℝ) - a * r)) ^ (1 / r) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (div_nonneg (mul_nonneg hd0.le hω) hdar.le) _
  have hker : ∀ R : ℝ, 0 < R → eLpNorm (kT d a R) q volume =
      ENNReal.ofReal (κ * R ^ (((d : ℝ) - a * r) / r)) := by
    intro R hR
    rw [hqr, kT_eLpNorm d hd a ha r hr1 (by simpa [hr_def] using haq) R hR]
    congr 1
    rw [hκ, ← mul_div_assoc, mul_div_right_comm, Real.mul_rpow, ← Real.rpow_mul hR.le, div_eq_mul_one_div ((d:ℝ) - a * r) r]
    · exact div_nonneg (mul_nonneg hd0.le hω) hdar.le
    · exact Real.rpow_nonneg hR.le _
  set B := (eLpNorm f p volume).toReal
  have hBp : eLpNorm f p volume = ENNReal.ofReal B := (ENNReal.ofReal_toReal hfp.2.ne).symm
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  -- approximants
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let F : ℕ → E d → ℝ := fun n x => ∫ y, f y * (max ‖x - y‖ (ε n)) ^ (-a)
  have hFc : ∀ n, Continuous (F n) := by
    intro n
    apply continuous_of_dominated (bound := fun y => |f y| * (ε n) ^ (-a))
    · intro x
      exact hf1.1.mul (by fun_prop : Measurable fun y : E d => (max ‖x - y‖ (ε n)) ^ (-a)).aestronglyMeasurable
    · intro x
      refine .of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_right (hε n).le) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hε n) (le_max_right _ _) (by linarith)) (abs_nonneg _)
    · exact (memLp_one_iff_integrable.1 hf1).abs.mul_const _
    · refine .of_forall fun y => ?_
      apply Continuous.mul continuous_const
      exact (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (lt_of_lt_of_le (hε n) (le_max_right _ _)).ne'))
  apply TendstoUniformly.continuous (F := F) (p := Filter.atTop) _ (.of_forall hFc)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hlim : Filter.Tendsto (fun n => B * (κ * (ε n) ^ (((d : ℝ) - a * r) / r))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n => (ε n) ^ (((d : ℝ) - a * r) / r)) Filter.atTop (nhds 0) := by
      have := (Real.continuousAt_rpow_const 0 (((d : ℝ) - a * r) / r) (Or.inr (by positivity))).tendsto.comp h1
      rw [Real.zero_rpow (by positivity : ((d : ℝ) - a * r) / r ≠ 0)] at this
      exact this
    simpa using (h2.const_mul κ).const_mul B
  filter_upwards [(hlim.eventually (gt_mem_nhds hδ))] with n hn x
  rw [dist_eq_norm]
  have hI1 := kernel_integrable d hd a ha p q hq1 hqt haq f hf1 hfp x
  have hI2 : Integrable (fun y => f y * (max ‖x - y‖ (ε n)) ^ (-a)) volume := by
    refine Integrable.mono ((memLp_one_iff_integrable.1 hf1).mul_const ((ε n) ^ (-a)))
      (hf1.1.mul (by fun_prop : Measurable fun y : E d => (max ‖x - y‖ (ε n)) ^ (-a)).aestronglyMeasurable) ?_
    refine .of_forall fun y => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (_ ^ (-a)), Real.norm_eq_abs ((ε n) ^ (-a)),
      abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_right (hε n).le) _),
      abs_of_nonneg (Real.rpow_nonneg (hε n).le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hε n) (le_max_right _ _) (by linarith)) (abs_nonneg _)
  have hsub : (∫ y, f y * ‖x - y‖ ^ (-a)) - F n x = ∫ y, f y * (‖x - y‖ ^ (-a) - (max ‖x - y‖ (ε n)) ^ (-a)) := by
    rw [← integral_sub hI1 hI2]; congr 1; ext y; ring
  rw [hsub]
  refine lt_of_le_of_lt ?_ hn
  refine (norm_integral_le_lintegral_norm _).trans ?_
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hae : ∀ᵐ y ∂(volume : Measure (E d)), ENNReal.ofReal ‖f y * (‖x - y‖ ^ (-a) - (max ‖x - y‖ (ε n)) ^ (-a))‖
      ≤ ‖f y‖ₑ * ENNReal.ofReal (kT d a (ε n) (x - y)) := by
    have : ∀ᵐ y ∂(volume : Measure (E d)), y ≠ x := by
      rw [ae_iff]; simpa using (measure_singleton (μ := (volume : Measure (E d))) x)
    filter_upwards [this] with y hy
    have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
    rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    gcongr
    unfold kT
    by_cases h : ‖x - y‖ < ε n
    · rw [indicator_of_mem (show ‖x - y‖ ∈ Iio (ε n) from h), max_eq_right h.le, Real.norm_eq_abs,
        abs_of_nonneg]
      · have : 0 ≤ (ε n) ^ (-a) := Real.rpow_nonneg (hε n).le _
        linarith
      · rw [sub_nonneg]; exact Real.rpow_le_rpow_of_nonpos hz h.le (by linarith)
    · push Not at h
      rw [indicator_of_notMem (show ‖x - y‖ ∉ Iio (ε n) from not_lt.2 h), max_eq_left h]
      simp
  refine (lintegral_mono_ae hae).trans ((holder_kT d a p q f hf1.1 x (ε n)).trans (le_of_eq ?_))
  rw [hker _ (hε n), hBp, ← ENNReal.ofReal_mul hB0]

end RMFHelp

open RMFHelp in
theorem solution (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < d)
    (g : E d → ℝ) (hg : AssumpIV d s g) (k : ℕ) (hk : 1 ≤ k) (hkd : (k : ℝ) < d - s) :
    ∃ C : ℝ, ∀ f : E d → ℝ, MemLp f 1 volume → MemLp f ⊤ volume → ∀ x : E d,
      Integrable (fun y => f y • iteratedFDeriv ℝ k g (x - y)) volume ∧
      ‖∫ y, f y • iteratedFDeriv ℝ k g (x - y)‖ ≤
        C * RieszMF.Linear.lpNorm f 1 ^ (1 - (s + k) / d) * RieszMF.Linear.lpNorm f ⊤ ^ ((s + k) / d) := by
  have : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  set a : ℝ := s + k with ha_def
  have ha : 0 < a := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨Cg, hCg⟩ := hg.2 k
  set C' := max Cg 0
  obtain ⟨C0, hC0, hC0b⟩ := core_bound d hd a ha ⊤ 1 le_rfl ENNReal.one_ne_top
    (by simp only [ENNReal.toReal_one, mul_one]; linarith)
  refine ⟨C' * C0, fun f hf1 hft x => ?_⟩
  -- measurability of the derivative
  have hcont : ContinuousOn (iteratedFDeriv ℝ k g) {0}ᶜ := by
    have h1 := hg.1.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn
    exact h1.congr (fun z hz => (iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hz).symm)
  have hDm : AEStronglyMeasurable (iteratedFDeriv ℝ k g) volume := by
    have := hcont.aestronglyMeasurable (μ := (volume : Measure (E d)))
      isOpen_compl_singleton.measurableSet
    rwa [restrict_compl_singleton] at this
  have hDmx : AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k g (x - y)) volume :=
    hDm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hFm : AEStronglyMeasurable (fun y => f y • iteratedFDeriv ℝ k g (x - y)) volume :=
    hf1.1.smul hDmx
  have hpt : ∀ᵐ y ∂(volume : Measure (E d)), ‖f y • iteratedFDeriv ℝ k g (x - y)‖ₑ ≤
      ENNReal.ofReal C' * (‖f y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (-a))) := by
    have : ∀ᵐ y ∂(volume : Measure (E d)), y ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [this] with y hy
    have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    rw [enorm_smul, mul_comm (ENNReal.ofReal C'), mul_assoc]
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have h := hCg (x - y) hz
    have hk0 : ¬ (s = 0 ∧ k = 0) := fun h => by omega
    simp only [hk0, if_false, mul_zero, add_zero] at h
    calc ‖iteratedFDeriv ℝ k g (x - y)‖ ≤ Cg * ‖x - y‖ ^ (-(s + k)) := h
      _ ≤ C' * ‖x - y‖ ^ (-(s + k)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖x - y‖ ^ (-a) * C' := by rw [ha_def]; ring
  have hlin : ∫⁻ y, ‖f y • iteratedFDeriv ℝ k g (x - y)‖ₑ ≤
      ENNReal.ofReal (C' * C0 * RieszMF.Linear.lpNorm f 1 ^ (1 - (s + k) / d) * RieszMF.Linear.lpNorm f ⊤ ^ ((s + k) / d)) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (mul_le_mul' le_rfl (hC0b f hf1 hft x)) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    congr 1
    simp only [ENNReal.toReal_one, mul_one, RieszMF.Linear.lpNorm, ha_def]
    ring
  refine ⟨⟨hFm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_enorm]; exact hlin.trans_lt ENNReal.ofReal_lt_top
  · refine (norm_integral_le_lintegral_norm _).trans ?_
    apply ENNReal.toReal_le_of_le_ofReal
    · apply mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hC0)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · refine le_trans (le_of_eq ?_) hlin
      congr 1; ext y; rw [ofReal_norm]
