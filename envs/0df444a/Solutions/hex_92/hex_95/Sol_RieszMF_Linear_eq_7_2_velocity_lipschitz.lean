-- Prove2me | solution 1 for RieszMF.Linear.eq_7_2_velocity_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:14:00.708821+00:00
-- url     : https://prove2.me/submissions/7e9af6db-6b07-404c-9fe5-98ab7a3e09f6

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

lemma contOn_iter (d : ℕ) (g : E d → ℝ) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k g) {0}ᶜ := by
  have h1 := hsm.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
    isOpen_compl_singleton.uniqueDiffOn
  exact h1.congr (fun z hz => (iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hz).symm)

lemma contOn_ffderiv (d : ℕ) (g : E d → ℝ) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) :
    ContinuousOn (fderiv ℝ (fderiv ℝ g)) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) {0}ᶜ :=
    hsm.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  exact h1.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)

lemma fderiv_diff_bound (d : ℕ) (g : E d → ℝ) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ)
    (b v : E d) (hseg : ∀ θ ∈ Icc (0:ℝ) 1, b + θ • v ≠ 0) :
    ‖fderiv ℝ g (b + v) - fderiv ℝ g b‖ ≤
      ∫ θ in (0:ℝ)..1, ‖iteratedFDeriv ℝ 2 g (b + θ • v)‖ * ‖v‖ := by
  let φ' : ℝ → (E d →L[ℝ] ℝ) := fun θ => fderiv ℝ (fderiv ℝ g) (b + θ • v) v
  have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => b + θ • v) v θ := by
    intro θ
    simpa using ((hasDerivAt_id θ).smul_const v).const_add b
  have hderiv : ∀ θ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun θ => fderiv ℝ g (b + θ • v)) (φ' θ) θ := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hw := hseg θ hθ
    have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (b + θ • v) :=
      hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hw)
    have hD : DifferentiableAt ℝ (fderiv ℝ g) (b + θ • v) :=
      (hcd.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt (by norm_num)
    exact hD.hasFDerivAt.comp_hasDerivAt θ (hline θ)
  have hcont : ContinuousOn (fun θ : ℝ => fderiv ℝ (fderiv ℝ g) (b + θ • v)) (Icc 0 1) :=
    (contOn_ffderiv d g hsm).comp (by fun_prop) (fun θ hθ => hseg θ hθ)
  have hcontφ' : ContinuousOn φ' (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hcont.clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcontφ'.intervalIntegrable)
  simp only [one_smul, zero_smul, add_zero] at hFTC
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hcont2 : ContinuousOn (fun θ : ℝ => ‖iteratedFDeriv ℝ 2 g (b + θ • v)‖ * ‖v‖) (Icc 0 1) :=
    (((contOn_iter d g hsm 2).comp (by fun_prop) (fun θ hθ => hseg θ hθ)).norm).mul continuousOn_const
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (hcontφ'.norm).intervalIntegrable
  · exact hcont2.intervalIntegrable_of_Icc zero_le_one
  · intro θ hθ
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

lemma ae_not_on_segment (d : ℕ) (hd : 2 ≤ d) (y v : E d) :
    ∀ᵐ z ∂(volume : Measure (E d)), ∀ θ ∈ Icc (0:ℝ) 1, y - z + θ • v ≠ 0 := by
  set S : AffineSubspace ℝ (E d) := AffineSubspace.mk' y (ℝ ∙ v)
  have hS : S ≠ ⊤ := by
    intro h
    have h1 : S.direction = ⊤ := by rw [h, AffineSubspace.direction_top]
    rw [AffineSubspace.direction_mk'] at h1
    have h2 := finrank_span_le_card (R := ℝ) ({v} : Set (E d))
    rw [h1, finrank_top] at h2
    simp at h2
    omega
  have h0 : (volume : Measure (E d)) S = 0 := Measure.addHaar_affineSubspace _ S hS
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro z hz
  simp only [not_forall, not_not, mem_ofPred_eq] at hz
  obtain ⟨θ, -, hθ⟩ := hz
  show z ∈ S
  rw [AffineSubspace.mem_mk']
  have : z = y + θ • v := by
    have := congrArg (· + z) hθ
    simp only [zero_add] at this
    rw [← this]; abel
  rw [this, vsub_eq_sub, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

lemma grad_norm (d : ℕ) (g : E d → ℝ) (w : E d) : ‖gradient g w‖ = ‖fderiv ℝ g w‖ := by
  show ‖(InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ g w)‖ = _
  rw [LinearIsometryEquiv.norm_map]

lemma grad_sub_norm (d : ℕ) (g : E d → ℝ) (a b : E d) :
    ‖gradient g a - gradient g b‖ = ‖fderiv ℝ g a - fderiv ℝ g b‖ := by
  show ‖(InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ g a) -
    (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ g b)‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma grad_contOn (d : ℕ) (g : E d → ℝ) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) :
    ContinuousOn (gradient g) {0}ᶜ := by
  have h1 : ContinuousOn (fderiv ℝ g) {0}ᶜ :=
    hsm.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp_continuousOn h1

lemma grad_aesm (d : ℕ) (hd : 1 ≤ d) (g : E d → ℝ)
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) (y : E d) :
    AEStronglyMeasurable (fun z => gradient g (y - z)) volume := by
  have : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hDm : AEStronglyMeasurable (gradient g) volume := by
    have := (grad_contOn d g hsm).aestronglyMeasurable (μ := (volume : Measure (E d)))
      isOpen_compl_singleton.measurableSet
    rwa [restrict_compl_singleton] at this
  exact hDm.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)

end RMFHelp

open RMFHelp in
theorem solution (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < d - 2)
    (M : Matrix (Fin d) (Fin d) ℝ) (g : E d → ℝ) (hg : AssumpIV d s g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : E d → ℝ, MemLp μ 1 volume → MemLp μ ⊤ volume →
      (∀ y : E d, Integrable (fun z => μ z • Matrix.toEuclideanLin M (gradient g (y - z))) volume) ∧
      ∀ x y : E d, ‖velocity M g μ x - velocity M g μ y‖ ≤
        C * RieszMF.Linear.lpNorm μ 1 ^ (1 - (s + 2) / d)
          * RieszMF.Linear.lpNorm μ ⊤ ^ ((s + 2) / d) * ‖x - y‖ := by
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (E d) := by
    have : 0 < Module.finrank ℝ (E d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  set Mop : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hMop : ∀ v, Matrix.toEuclideanLin M v = Mop v := fun v => rfl
  obtain ⟨C1, hC1⟩ := hg.2 1
  obtain ⟨C2, hC2⟩ := hg.2 2
  have hC1' : ∀ w : E d, w ≠ 0 → ‖gradient g w‖ ≤ max C1 0 * ‖w‖ ^ (-(s + 1)) := by
    intro w hw
    have h := hC1 w hw
    simp only [show ¬ (s = 0 ∧ (1:ℕ) = 0) by omega, if_false, mul_zero, add_zero, Nat.cast_one] at h
    rw [grad_norm, ← norm_iteratedFDeriv_one]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hC2' : ∀ w : E d, w ≠ 0 → ‖iteratedFDeriv ℝ 2 g w‖ ≤ max C2 0 * ‖w‖ ^ (-(s + 2)) := by
    intro w hw
    have h := hC2 w hw
    simp only [show ¬ (s = 0 ∧ (2:ℕ) = 0) by omega, if_false, mul_zero, add_zero, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hdR : (s + 2) < (d : ℝ) := by linarith
  obtain ⟨K1, hK1, hK1b⟩ := core_bound d hd1 (s + 1) (by linarith) ⊤ 1 le_rfl ENNReal.one_ne_top
    (by simp only [ENNReal.toReal_one, mul_one]; linarith)
  obtain ⟨K2, hK2, hK2b⟩ := core_bound d hd1 (s + 2) (by linarith) ⊤ 1 le_rfl ENNReal.one_ne_top
    (by simp only [ENNReal.toReal_one, mul_one]; linarith)
  refine ⟨‖Mop‖ * max C2 0 * K2, by positivity, fun μ hμ1 hμt => ?_⟩
  have hint : ∀ y : E d, Integrable (fun z => μ z • Matrix.toEuclideanLin M (gradient g (y - z))) volume := by
    intro y
    refine ⟨hμ1.1.smul (Mop.continuous.comp_aestronglyMeasurable (grad_aesm d hd1 g hg.1 y)), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hpt : ∀ᵐ z ∂(volume : Measure (E d)), ‖μ z • Matrix.toEuclideanLin M (gradient g (y - z))‖ₑ ≤
        ENNReal.ofReal (‖Mop‖ * max C1 0) * (‖μ z‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-(s + 1)))) := by
      have : ∀ᵐ z ∂(volume : Measure (E d)), z ≠ y := by rw [ae_iff]; simp
      filter_upwards [this] with z hz
      have hz' : y - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      rw [enorm_smul, mul_comm (ENNReal.ofReal _), mul_assoc]
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      apply ENNReal.ofReal_le_ofReal
      rw [hMop]
      calc ‖Mop (gradient g (y - z))‖ ≤ ‖Mop‖ * ‖gradient g (y - z)‖ := Mop.le_opNorm _
        _ ≤ ‖Mop‖ * (max C1 0 * ‖y - z‖ ^ (-(s + 1))) :=
            mul_le_mul_of_nonneg_left (hC1' _ hz') (norm_nonneg _)
        _ = _ := by ring
    refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hK1b μ hμ1 hμt y).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hint, fun x y => ?_⟩
  set v := x - y
  set A := RieszMF.Linear.lpNorm μ 1
  set B := RieszMF.Linear.lpNorm μ ⊤
  have hdiff : velocity M g μ x - velocity M g μ y =
      ∫ z, μ z • (Mop (gradient g (x - z)) - Mop (gradient g (y - z))) := by
    unfold velocity
    rw [← integral_sub (hint x) (hint y)]
    congr 1; ext z; rw [smul_sub]; rfl
  rw [hdiff]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hKAB : 0 ≤ K2 * A ^ (1 - (s + 2) / d) * B ^ ((s + 2) / d) :=
    mul_nonneg (mul_nonneg hK2 (Real.rpow_nonneg hA0 _)) (Real.rpow_nonneg hB0 _)
  have hC2nn : 0 ≤ ‖Mop‖ * max C2 0 := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  apply ENNReal.toReal_le_of_le_ofReal
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC2nn hK2) (Real.rpow_nonneg hA0 _))
      (Real.rpow_nonneg hB0 _)) (norm_nonneg _)
  -- pointwise bound
  set F : E d → ℝ → ℝ≥0∞ := fun z θ => ‖μ z‖ₑ * ENNReal.ofReal (‖(y + θ • v) - z‖ ^ (-(s + 2)))
  have hpt : ∀ᵐ z ∂(volume : Measure (E d)),
      ENNReal.ofReal ‖μ z • (Mop (gradient g (x - z)) - Mop (gradient g (y - z)))‖ ≤
        ENNReal.ofReal (‖Mop‖ * max C2 0 * ‖v‖) * ∫⁻ θ in Ioc (0:ℝ) 1, F z θ := by
    filter_upwards [ae_not_on_segment d (by omega) y v] with z hz
    have hseg : ∀ θ ∈ Icc (0:ℝ) 1, (y - z) + θ • v ≠ 0 := hz
    have hxz : x - z = (y - z) + v := by simp only [v]; abel
    -- bound on the gradient difference
    have hgd : ‖gradient g (x - z) - gradient g (y - z)‖ ≤
        max C2 0 * ‖v‖ * ∫ θ in (0:ℝ)..1, ‖(y + θ • v) - z‖ ^ (-(s + 2)) := by
      rw [grad_sub_norm, hxz]
      refine (fderiv_diff_bound d g hg.1 (y - z) v hseg).trans ?_
      have hc : ContinuousOn (fun θ : ℝ => ‖(y + θ • v) - z‖ ^ (-(s + 2))) (Icc 0 1) := by
        refine ContinuousOn.rpow_const (by fun_prop) (fun θ hθ => Or.inl ?_)
        rw [norm_ne_zero_iff, show y + θ • v - z = (y - z) + θ • v by abel]
        exact hseg θ hθ
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on zero_le_one
      · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        exact (((contOn_iter d g hg.1 2).comp (by fun_prop) (fun θ hθ => hseg θ hθ)).norm).mul continuousOn_const
      · exact (continuousOn_const.mul hc).intervalIntegrable_of_Icc zero_le_one
      · intro θ hθ
        have := hC2' _ (hseg θ hθ)
        rw [show y + θ • v - z = (y - z) + θ • v by abel]
        calc ‖iteratedFDeriv ℝ 2 g (y - z + θ • v)‖ * ‖v‖
            ≤ max C2 0 * ‖y - z + θ • v‖ ^ (-(s + 2)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = _ := by ring
    have hint01 : 0 ≤ ∫ θ in (0:ℝ)..1, ‖(y + θ • v) - z‖ ^ (-(s + 2)) :=
      intervalIntegral.integral_nonneg zero_le_one (fun θ _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hconv : ENNReal.ofReal (∫ θ in (0:ℝ)..1, ‖(y + θ • v) - z‖ ^ (-(s + 2))) =
        ∫⁻ θ in Ioc (0:ℝ) 1, ENNReal.ofReal (‖(y + θ • v) - z‖ ^ (-(s + 2))) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
      · have hc : ContinuousOn (fun θ : ℝ => ‖(y + θ • v) - z‖ ^ (-(s + 2))) (Icc 0 1) := by
          refine ContinuousOn.rpow_const (by fun_prop) (fun θ hθ => Or.inl ?_)
          rw [norm_ne_zero_iff, show y + θ • v - z = (y - z) + θ • v by abel]
          exact hseg θ hθ
        exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact .of_forall fun θ => Real.rpow_nonneg (norm_nonneg _) _
    simp only [F]
    rw [lintegral_const_mul' _ _ (by simp), ← hconv, norm_smul,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    rw [mul_left_comm]
    gcongr
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖Mop (gradient g (x - z)) - Mop (gradient g (y - z))‖
        = ‖Mop (gradient g (x - z) - gradient g (y - z))‖ := by rw [map_sub]
      _ ≤ ‖Mop‖ * ‖gradient g (x - z) - gradient g (y - z)‖ := Mop.le_opNorm _
      _ ≤ ‖Mop‖ * (max C2 0 * ‖v‖ * ∫ θ in (0:ℝ)..1, ‖(y + θ • v) - z‖ ^ (-(s + 2))) :=
          mul_le_mul_of_nonneg_left hgd (norm_nonneg _)
      _ = _ := by ring
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeasF : AEMeasurable (Function.uncurry F)
      ((volume : Measure (E d)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (hμ1.1.enorm.comp_fst).mul ?_
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Measurable.pow_const (by fun_prop) _)
  rw [lintegral_lintegral_swap hmeasF]
  have hinner : ∀ θ : ℝ, ∫⁻ z, F z θ ≤ ENNReal.ofReal (K2 * A ^ (1 - (s + 2) / d) * B ^ ((s + 2) / d)) := by
    intro θ
    have := hK2b μ hμ1 hμt (y + θ • v)
    simp only [ENNReal.toReal_one, mul_one] at this
    exact this
  refine (mul_le_mul' le_rfl ((setLIntegral_mono' measurableSet_Ioc (fun θ _ => hinner θ)))).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (mul_nonneg hC2nn (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  simp only [v]
  ring_nf; rfl
