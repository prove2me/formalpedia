-- Prove2me | solution 1 for RieszMF.Global.velocity_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:10:01.70732+00:00
-- url     : https://prove2.me/submissions/00a9d61e-f5fd-4963-be64-01c8dc67b05e

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
open MeasureTheory Set Metric
open scoped ENNReal

namespace L23

lemma nontriv {d : ℕ} (hd : 1 ≤ d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

lemma ball_integral {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) (hR : 0 < R) :
    ∫ z : EuclideanSpace ℝ (Fin d), (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖ =
      d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (R ^ ((d:ℝ) - a) / ((d:ℝ) - a)) := by
  have := nontriv hd
  rw [integral_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  rw [mul_assoc]
  congr 2
  have h1 : ∫ y in Ioi (0:ℝ), y ^ (d - 1) * (Iio R).indicator (fun y : ℝ => y ^ (-a)) y
      = ∫ y in Ioi (0:ℝ), (Iio R).indicator (fun y : ℝ => y ^ (d - 1) * y ^ (-a)) y := by
    congr 1; ext y; rw [Set.indicator_mul_right]
  rw [h1, setIntegral_indicator measurableSet_Iio]
  have h2 : Ioi (0:ℝ) ∩ Iio R = Ioo 0 R := by ext; simp
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have h3 : ∫ y in (0:ℝ)..R, y ^ (d - 1) * y ^ (-a) = ∫ y in (0:ℝ)..R, y ^ ((d:ℝ) - 1 - a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    have hy0 : 0 < y := hy.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
    congr 1
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [h3, integral_rpow (Or.inl (by linarith))]
  have h4 : (d:ℝ) - 1 - a + 1 = d - a := by ring
  rw [h4, Real.zero_rpow (by linarith), sub_zero]

lemma ball_integrable {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) := by
  have : (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖)
      = (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z => ‖z‖ ^ (-a)) := by
    ext z; simp [indicator, mem_ball_zero_iff]
  rw [this, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := a) (by rw [finrank_euclideanSpace_fin]; exact hd)
    (by rw [finrank_euclideanSpace_fin]; exact ha) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The constant `d |B(0,1)| / (d - b)`. -/
noncomputable def Iconst (d : ℕ) (b : ℝ) : ℝ :=
  d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d:ℝ) - b)

lemma Iconst_nonneg {d : ℕ} {b : ℝ} (hb : b < d) : 0 ≤ Iconst d b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by linarith)

/-- `L^q` norm of the truncated kernel `|z|^{-a} 1_{|z| < R}`. -/
lemma eLpNorm_ball_kernel {d : ℕ} (hd : 1 ≤ d) {a qr R : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ qr)
    (haq : a * qr < d) (hR : 0 < R) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖)
      (ENNReal.ofReal qr) volume =
      ENNReal.ofReal ((Iconst d (a * qr) * R ^ ((d:ℝ) - a * qr)) ^ (1 / qr)) := by
  have hq0 : 0 < qr := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖(Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖‖ₑ ^ qr =
        ENNReal.ofReal ((Iio R).indicator (fun y : ℝ => y ^ (-(a * qr))) ‖z‖) := by
    intro z
    simp only [indicator, mem_Iio]
    split_ifs with h
    · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    · simp [hq0]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (ball_integrable hd haq)
      (Filter.Eventually.of_forall fun z => by
        simp only [indicator]; split_ifs
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_refl _),
    ball_integral hd haq hR, ENNReal.ofReal_rpow_of_nonneg _ (by positivity)]
  · congr 2; unfold Iconst; ring
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))


/-- Hölder for a convolution against a translated kernel. -/
lemma holder_conv {d : ℕ} {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hφ : AEStronglyMeasurable φ volume) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ‖f y‖ₑ * ‖φ (x - y)‖ₑ ≤ eLpNorm f p volume * eLpNorm φ q volume := by
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hφ' : AEStronglyMeasurable (fun y => φ (x - y)) volume :=
    hφ.comp_measurePreserving hmp
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := 1) hf hφ'
    (fun u v : ℝ => u * v) 1 (Filter.Eventually.of_forall fun y => by simp [norm_mul])
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simp only [enorm_mul, ENNReal.coe_one, one_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  exact eLpNorm_comp_measurePreserving (g := φ) (f := fun y => x - y) hφ hmp


lemma ind_nonneg' {R a t : ℝ} (ht : 0 ≤ t) : 0 ≤ (Iio R).indicator (fun y : ℝ => y ^ (-a)) t := by
  simp only [indicator]; split_ifs
  · exact Real.rpow_nonneg ht _
  · exact le_refl _

lemma ind_meas {d : ℕ} {R a : ℝ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) :=
  (Measurable.indicator (measurable_id.pow_const _) measurableSet_Iio).comp measurable_norm

/-- Near/far splitting of the Riesz-type kernel `|z|^{-a}` at radius `R`. -/
lemma main_lint {d : ℕ} (hd : 1 ≤ d) {a qr R : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    (hR : 0 < R) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      eLpNorm f p volume * ENNReal.ofReal ((Iconst d (a * qr) * R ^ ((d:ℝ) - a * qr)) ^ (1 / qr))
        + eLpNorm f 1 volume * ENNReal.ofReal (R ^ (-a)) := by
  set ind : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖ with hind
  have hpt : ∀ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      ‖f y‖ₑ * ‖ind (x - y)‖ₑ + ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := by
    intro y
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs (ind _),
      abs_of_nonneg (ind_nonneg' (norm_nonneg _)), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (abs_nonneg _) (ind_nonneg' (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hR.le _)), ← mul_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simp only [hind, indicator, mem_Iio]
    split_ifs with h
    · linarith [Real.rpow_nonneg hR.le (-a)]
    · push Not at h
      rw [zero_add]
      exact Real.rpow_le_rpow_of_nonpos hR h (by linarith)
  calc ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a))
      ≤ ∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ + ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := lintegral_mono hpt
    _ = (∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ) + ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := by
        apply lintegral_add_left'
        exact hf.enorm.mul ((ind_meas.comp (measurable_const.sub measurable_id)).enorm.aemeasurable)
    _ ≤ eLpNorm f p volume * eLpNorm ind q volume
          + eLpNorm f 1 volume * ENNReal.ofReal (R ^ (-a)) := by
        gcongr
        · exact holder_conv hf ind_meas.aestronglyMeasurable x
        · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
    _ = _ := by
        rw [hq, hind, eLpNorm_ball_kernel hd ha.le hq1 haq hR]


lemma algebra_id {A B a d : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) :
    B * ((A / B) ^ (1 / d)) ^ (d - a) = A ^ (1 - a / d) * B ^ (a / d) ∧
    A * ((A / B) ^ (1 / d)) ^ (-a) = A ^ (1 - a / d) * B ^ (a / d) := by
  have hAB : 0 < A / B := div_pos hA hB
  rw [← Real.rpow_mul hAB.le, ← Real.rpow_mul hAB.le]
  have eA : A = Real.exp (Real.log A) := (Real.exp_log hA).symm
  have eB : B = Real.exp (Real.log B) := (Real.exp_log hB).symm
  simp only [Real.rpow_def_of_pos hAB, Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB,
    Real.log_div hA.ne' hB.ne']
  constructor
  · rw [show B * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a)))
        = Real.exp (Real.log B) * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a))) by
        rw [← eB]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  · rw [show A * Real.exp ((Real.log A - Real.log B) * (1 / d * -a))
        = Real.exp (Real.log A) * Real.exp ((Real.log A - Real.log B) * (1 / d * -a)) by
        rw [← eA]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring

lemma toReal_eLpNorm_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : MemLp f p volume) (h : (eLpNorm f p volume).toReal = 0) : f =ᵐ[volume] 0 := by
  have : eLpNorm f p volume = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
    · exact h'
    · exact absurd h' hf.eLpNorm_lt_top.ne
  exact (eLpNorm_eq_zero_iff hf.aestronglyMeasurable hp).1 this

/-- The optimized bound: `∫ |f(y)| |x-y|^{-a} dy ≤ C ‖f‖_1^{1-θ} ‖f‖_p^θ`, `θ = a q / d`. -/
lemma riesz_bound {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      ENNReal.ofReal ((Iconst d (a * qr) ^ (1 / qr) + 1) *
        (eLpNorm f 1 volume).toReal ^ (1 - a / (d / qr)) *
        (eLpNorm f p volume).toReal ^ (a / (d / qr))) := by
  set A := (eLpNorm f 1 volume).toReal with hA
  set B := (eLpNorm f p volume).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hq0 : 0 < qr := by linarith
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hI0 := Iconst_nonneg (d := d) haq
  by_cases hdeg : A = 0 ∨ B = 0
  · have hf0 : f =ᵐ[volume] 0 := by
      rcases hdeg with h | h
      · exact toReal_eLpNorm_eq_zero one_ne_zero hf1 h
      · exact toReal_eLpNorm_eq_zero hp0 hfp h
    have : ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) = 0 := by
      rw [lintegral_eq_zero_iff' (by
        exact (ENNReal.measurable_ofReal.comp_aemeasurable
          (hf1.aestronglyMeasurable.aemeasurable.abs.mul
            ((measurable_const.sub measurable_id).norm.pow_const _).aemeasurable)))]
      filter_upwards [hf0] with y hy
      simp [hy]
    rw [this]; exact bot_le
  push Not at hdeg
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hdeg.1)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hdeg.2)
  set D : ℝ := d / qr with hD
  have hDpos : 0 < D := div_pos hdpos hq0
  set R : ℝ := (A / B) ^ (1 / D) with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
  have h := main_lint (p := p) hd ha hq1 haq hRpos hq hf1.aestronglyMeasurable x
  refine h.trans (le_of_eq ?_)
  have hessB : eLpNorm f p volume = ENNReal.ofReal B := by
    rw [hB, ENNReal.ofReal_toReal hfp.eLpNorm_lt_top.ne]
  have hessA : eLpNorm f 1 volume = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hf1.eLpNorm_lt_top.ne]
  rw [hessA, hessB, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hA0,
    ← ENNReal.ofReal_add (mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg hA0 (Real.rpow_nonneg hRpos.le _))]
  congr 1
  obtain ⟨e1, e2⟩ := algebra_id (a := a) hApos hBpos hDpos
  rw [Real.mul_rpow hI0 (Real.rpow_nonneg hRpos.le _), ← Real.rpow_mul hRpos.le]
  have hexp : ((d:ℝ) - a * qr) * (1 / qr) = D - a := by
    rw [hD]; field_simp
  rw [hexp]
  calc B * (Iconst d (a * qr) ^ (1 / qr) * R ^ (D - a)) + A * R ^ (-a)
      = Iconst d (a * qr) ^ (1 / qr) * (B * R ^ (D - a)) + A * R ^ (-a) := by ring
    _ = _ := by rw [hR, e1, e2]; ring


lemma riesz_integrable {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => f y / ‖x - y‖ ^ a) volume := by
  refine ⟨(hf1.aestronglyMeasurable.aemeasurable.div
    ((measurable_const.sub measurable_id).norm.pow_const _).aemeasurable).aestronglyMeasurable, ?_⟩
  have h := riesz_bound (p := p) hd ha hq1 haq hq hp0 hf1 hfp x
  refine lt_of_le_of_lt ?_ (h.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_mono
  intro y
  dsimp only
  rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]

lemma riesz_cont {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume) :
    Continuous (fun x => ∫ y, f y / ‖x - y‖ ^ a) := by
  have hq0 : 0 < qr := by linarith
  set B := (eLpNorm f p volume).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hI0 := Iconst_nonneg (d := d) haq
  set eps : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with heps
  have heps0 : ∀ n, 0 < eps n := fun n => by simp only [heps]; positivity
  set G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x => ∫ y, f y * (max ‖x - y‖ (eps n)) ^ (-a) with hG
  -- each G n is continuous
  have hGc : ∀ n, Continuous (G n) := by
    intro n
    apply continuous_of_dominated (bound := fun y => |f y| * (eps n) ^ (-a))
    · intro x
      exact hf1.aestronglyMeasurable.mul
        (((measurable_const.sub measurable_id).norm.max measurable_const).pow_const _).aestronglyMeasurable
    · intro x
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ((heps0 n).le.trans (le_max_right _ _)) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (heps0 n) (le_max_right _ _)
        (by linarith : -a ≤ 0)) (abs_nonneg _)
    · exact (memLp_one_iff_integrable.1 hf1).abs.mul_const _
    · filter_upwards with y
      apply Continuous.mul continuous_const
      apply Continuous.rpow_const ((continuous_id.sub continuous_const).norm.max continuous_const)
      intro x; left; exact ((heps0 n).trans_le (le_max_right _ _)).ne'
  -- uniform error bound
  have herr : ∀ n x, |(∫ y, f y / ‖x - y‖ ^ a) - G n x| ≤
      B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr) := by
    intro n x
    have hint1 := riesz_integrable (p := p) hd ha hq1 haq hq hp0 hf1 hfp x
    have hint2 : Integrable (fun y => f y * (max ‖x - y‖ (eps n)) ^ (-a)) volume := by
      refine Integrable.mono' ((memLp_one_iff_integrable.1 hf1).abs.mul_const ((eps n) ^ (-a))) ?_ ?_
      · exact hf1.aestronglyMeasurable.mul
          (((measurable_const.sub measurable_id).norm.max measurable_const).pow_const _).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg ((heps0 n).le.trans (le_max_right _ _)) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (heps0 n) (le_max_right _ _)
          (by linarith : -a ≤ 0)) (abs_nonneg _)
    simp only [hG]
    rw [← integral_sub hint1 hint2]
    set ind : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => (Iio (eps n)).indicator (fun t : ℝ => t ^ (-a)) ‖z‖ with hind
    have hnull : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ≠ x := by
      have := nontriv hd
      rw [ae_iff]; simp
    have hpt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖ ≤ ‖f y‖ * ‖ind (x - y)‖ := by
      filter_upwards [hnull] with y hy
      have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ← mul_sub, norm_mul]
      gcongr
      simp only [hind, indicator, mem_Iio]
      split_ifs with h
      · rw [max_eq_right h.le, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have h1 : 0 ≤ (eps n) ^ (-a) := Real.rpow_nonneg (heps0 n).le _
        have h2 : (eps n) ^ (-a) ≤ ‖x - y‖ ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hz h.le (by linarith)
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        simp [max_eq_left h]
    calc |∫ y, (f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a))|
        = ‖∫ y, (f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a))‖ := (Real.norm_eq_abs _).symm
      _ ≤ (∫⁻ y, ENNReal.ofReal ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ (eLpNorm f p volume * eLpNorm ind q volume).toReal := by
          apply ENNReal.toReal_mono
          · exact ENNReal.mul_ne_top hfp.eLpNorm_lt_top.ne (by
              rw [hq, eLpNorm_ball_kernel hd ha.le hq1 haq (heps0 n)]; exact ENNReal.ofReal_ne_top)
          calc ∫⁻ y, ENNReal.ofReal ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖
              ≤ ∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ := by
                apply lintegral_mono_ae
                filter_upwards [hpt] with y hy
                rw [← enorm_mul, ← ofReal_norm_eq_enorm]
                exact ENNReal.ofReal_le_ofReal (by rw [norm_mul]; exact hy)
            _ ≤ _ := holder_conv hf1.aestronglyMeasurable ind_meas.aestronglyMeasurable x
      _ = B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr) := by
          rw [hq, hind, eLpNorm_ball_kernel hd ha.le hq1 haq (heps0 n), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg hI0
              (Real.rpow_nonneg (heps0 n).le _)) _)]
  -- the error tends to zero
  have hlim : Filter.Tendsto (fun n => B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto eps Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n => (eps n) ^ ((d:ℝ) - a * qr)) Filter.atTop (nhds 0) := by
      have := h1.rpow_const (p := (d:ℝ) - a * qr) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have h3 := (h2.const_mul (Iconst d (a * qr))).rpow_const (p := 1 / qr) (Or.inr (by positivity))
    rw [mul_zero, Real.zero_rpow (by positivity)] at h3
    have h4 := h3.const_mul B
    rwa [mul_zero] at h4
  have hU : TendstoUniformly G (fun x => ∫ y, f y / ‖x - y‖ ^ a) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x
    rw [Real.dist_eq]
    exact (herr n x).trans_lt hn
  exact hU.continuous (Filter.Frequently.of_forall hGc)

end L23
namespace VL

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma hasFDerivAt_fderiv_of_smooth {g : E → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z :=
    hg.contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ g) z := h1.fderiv_right (by norm_cast)
  exact (h2.differentiableAt one_ne_zero).hasFDerivAt

lemma continuousOn_fderiv_fderiv {g : E → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) :
    ContinuousOn (fderiv ℝ (fderiv ℝ g)) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) {0}ᶜ :=
    hg.fderiv_of_isOpen isOpen_compl_singleton (by norm_cast)
  exact h1.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by norm_cast)

lemma fderiv_diff_bound {g : E → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ) {C2 a : ℝ}
    (hb : ∀ z : E, z ≠ 0 → ‖iteratedFDeriv ℝ 2 g z‖ ≤ C2 * ‖z‖ ^ (-a))
    (b v : E) (hseg : ∀ t ∈ Icc (0:ℝ) 1, b + t • v ≠ 0) :
    ‖fderiv ℝ g (b + v) - fderiv ℝ g b‖ₑ ≤
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (C2 * ‖b + t • v‖ ^ (-a)) * ‖v‖ₑ := by
  set φ : ℝ → (E →L[ℝ] ℝ) := fun t => fderiv ℝ g (b + t • v) with hφ
  set φ' : ℝ → (E →L[ℝ] ℝ) := fun t => fderiv ℝ (fderiv ℝ g) (b + t • v) v with hφ'
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add b
  have hderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hasFDerivAt_fderiv_of_smooth hg (hseg t ht)).comp_hasDerivAt t (hpath t)
  have hcont : ContinuousOn φ' (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hc : ContinuousOn (fun t : ℝ => fderiv ℝ (fderiv ℝ g) (b + t • v)) (Icc 0 1) := by
      refine (continuousOn_fderiv_fderiv hg).comp (by fun_prop) ?_
      intro t ht; exact hseg t ht
    exact hc.clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simp only [hφ, one_smul, zero_smul, add_zero] at hFTC
  rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set Ioc_subset_Icc_self).trans ?_
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hz := hseg t ht
  calc ‖φ' t‖ₑ ≤ ‖fderiv ℝ (fderiv ℝ g) (b + t • v)‖ₑ * ‖v‖ₑ := by
        rw [hφ']; simp only; exact (fderiv ℝ (fderiv ℝ g) (b + t • v)).le_opENorm v
    _ ≤ ENNReal.ofReal (C2 * ‖b + t • v‖ ^ (-a)) * ‖v‖ₑ := by
        gcongr
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hb _ hz


lemma segment_null (hd : 2 ≤ d) (x x' : E) : volume (segment ℝ x' x) = 0 := by
  have hsub : segment ℝ x' x ⊆ (affineSpan ℝ {x', x} : Set E) :=
    (affineSpan ℝ {x', x}).convex.segment_subset (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp))
  apply measure_mono_null hsub
  apply Measure.addHaar_affineSubspace
  intro htop
  have h1 := congrArg AffineSubspace.direction htop
  rw [AffineSubspace.direction_top, direction_affineSpan, vectorSpan_pair] at h1
  have h2 : Module.finrank ℝ (Submodule.span ℝ {x' -ᵥ x}) = d := by
    rw [h1, finrank_top, finrank_euclideanSpace_fin]
  have h3 : Module.finrank ℝ (Submodule.span ℝ {x' -ᵥ x}) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({x' -ᵥ x} : Set E)
    simpa using this
  omega

lemma measurable_gradient' (g : E → ℝ) : Measurable (gradient g) := by
  have : gradient g = fun z => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g z) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ g)

lemma norm_gradient_sub (g : E → ℝ) (a b : E) :
    ‖gradient g a - gradient g b‖ = ‖fderiv ℝ g a - fderiv ℝ g b‖ := by
  have : gradient g a - gradient g b = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g a - fderiv ℝ g b) := by
    simp [gradient, map_sub]
  rw [this, LinearIsometryEquiv.norm_map]

lemma norm_gradient (g : E → ℝ) (a : E) : ‖gradient g a‖ = ‖fderiv ℝ g a‖ := by
  simp [gradient]


/-- Operator-norm bound for the matrix `𝕄`. -/
noncomputable def mnorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

lemma mnorm_le (M : Matrix (Fin d) (Fin d) ℝ) (v : E) :
    ‖Matrix.toEuclideanLin M v‖ ≤ mnorm M * ‖v‖ := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm v
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

lemma mnorm_nonneg (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ mnorm M := norm_nonneg _

lemma ae_ne (hd : 1 ≤ d) (x : E) : ∀ᵐ y ∂(volume : Measure E), y ≠ x := by
  have := L23.nontriv hd
  rw [ae_iff]; simp

lemma vel_integrable (hd : 1 ≤ d) {g : E → ℝ} {C1 a1 : ℝ} (hC1 : 0 ≤ C1) (ha1 : 0 < a1) (ha1d : a1 < d)
    (hb1 : ∀ z : E, z ≠ 0 → ‖iteratedFDeriv ℝ 1 g z‖ ≤ C1 * ‖z‖ ^ (-a1))
    (M : Matrix (Fin d) (Fin d) ℝ) {μ : E → ℝ} (hμ1 : MemLp μ 1 volume) (hμi : MemLp μ ⊤ volume)
    (x : E) : Integrable (fun y => μ y • RieszMF.Global.mGrad M g (x - y)) volume := by
  have hmeas : Measurable (fun y : E => RieszMF.Global.mGrad M g (x - y)) := by
    unfold RieszMF.Global.mGrad
    exact (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin M)).measurable.comp
      ((measurable_gradient' g).comp (measurable_const.sub measurable_id))
  refine ⟨hμ1.aestronglyMeasurable.smul hmeas.aestronglyMeasurable, ?_⟩
  have hq : ENNReal.HolderConjugate ⊤ (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]; infer_instance
  have hRB := L23.riesz_bound (p := ⊤) (q := ENNReal.ofReal 1) hd ha1 le_rfl (by simpa using ha1d)
    rfl (by simp) hμ1 hμi x
  show ∫⁻ y, ‖μ y • RieszMF.Global.mGrad M g (x - y)‖ₑ < ⊤
  calc ∫⁻ y, ‖μ y • RieszMF.Global.mGrad M g (x - y)‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal (mnorm M * C1) * ENNReal.ofReal (|μ y| * ‖x - y‖ ^ (-a1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_ne hd x] with y hy
        rw [← ENNReal.ofReal_mul (mul_nonneg (mnorm_nonneg M) hC1), ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [norm_smul, Real.norm_eq_abs]
        have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        have h1 : ‖RieszMF.Global.mGrad M g (x - y)‖ ≤ mnorm M * (C1 * ‖x - y‖ ^ (-a1)) := by
          unfold RieszMF.Global.mGrad
          refine (mnorm_le M _).trans (mul_le_mul_of_nonneg_left ?_ (mnorm_nonneg M))
          rw [norm_gradient, ← norm_iteratedFDeriv_one]; exact hb1 _ hz
        calc |μ y| * ‖RieszMF.Global.mGrad M g (x - y)‖
            ≤ |μ y| * (mnorm M * (C1 * ‖x - y‖ ^ (-a1))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = _ := by ring
    _ = ENNReal.ofReal (mnorm M * C1) * ∫⁻ y, ENNReal.ofReal (|μ y| * ‖x - y‖ ^ (-a1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hRB.trans_lt ENNReal.ofReal_lt_top)


lemma vel_lip (hd : 2 ≤ d) {g : E → ℝ} (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g {0}ᶜ)
    {C1 C2 a1 a2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (ha1 : 0 < a1) (ha1d : a1 < d)
    (ha2 : 0 < a2) (ha2d : a2 < d)
    (hb1 : ∀ z : E, z ≠ 0 → ‖iteratedFDeriv ℝ 1 g z‖ ≤ C1 * ‖z‖ ^ (-a1))
    (hb2 : ∀ z : E, z ≠ 0 → ‖iteratedFDeriv ℝ 2 g z‖ ≤ C2 * ‖z‖ ^ (-a2))
    (M : Matrix (Fin d) (Fin d) ℝ) {μ : E → ℝ} (hμ1 : MemLp μ 1 volume) (hμi : MemLp μ ⊤ volume)
    (x x' : E) :
    ‖RieszMF.Global.velocity M g μ x - RieszMF.Global.velocity M g μ x'‖ ≤
      mnorm M * C2 * ((L23.Iconst d (a2 * 1) ^ (1 / (1:ℝ)) + 1) *
        (eLpNorm μ 1 volume).toReal ^ (1 - a2 / (d / (1:ℝ))) *
        (eLpNorm μ ⊤ volume).toReal ^ (a2 / (d / (1:ℝ)))) * ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  set K := (L23.Iconst d (a2 * 1) ^ (1 / (1:ℝ)) + 1) *
        (eLpNorm μ 1 volume).toReal ^ (1 - a2 / (d / (1:ℝ))) *
        (eLpNorm μ ⊤ volume).toReal ^ (a2 / (d / (1:ℝ))) with hK
  have hK0 : 0 ≤ K := by
    have := L23.Iconst_nonneg (d := d) (b := a2 * 1) (by simpa using ha2d)
    positivity
  have hq : ENNReal.HolderConjugate ⊤ (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]; infer_instance
  set v : E := x - x' with hv
  -- difference of velocities as one integral
  have hdiff : RieszMF.Global.velocity M g μ x - RieszMF.Global.velocity M g μ x' =
      ∫ y, μ y • (RieszMF.Global.mGrad M g (x - y) - RieszMF.Global.mGrad M g (x' - y)) := by
    unfold RieszMF.Global.velocity
    rw [← integral_sub (vel_integrable hd1 hC1 ha1 ha1d hb1 M hμ1 hμi x)
      (vel_integrable hd1 hC1 ha1 ha1d hb1 M hμ1 hμi x')]
    congr 1; ext y; rw [smul_sub]
  -- pointwise bound off the segment
  set k : ℝ → E → ℝ≥0∞ := fun t y => ENNReal.ofReal (C2 * ‖x' + t • v - y‖ ^ (-a2)) with hk
  have hpt : ∀ᵐ y ∂(volume : Measure E),
      ‖μ y • (RieszMF.Global.mGrad M g (x - y) - RieszMF.Global.mGrad M g (x' - y))‖ₑ ≤
        ENNReal.ofReal (mnorm M) * ‖v‖ₑ * (‖μ y‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y) := by
    have hnull : ∀ᵐ y ∂(volume : Measure E), y ∉ segment ℝ x' x := by
      rw [ae_iff]; simpa using segment_null hd x x'
    filter_upwards [hnull] with y hy
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, (x' - y) + t • v ≠ 0 := by
      intro t ht h0
      apply hy
      have : y = x' + t • (x - x') := by
        rw [hv] at h0
        have h0' : x' - y + t • (x - x') = 0 := h0
        have h' : y - (x' + t • (x - x')) = -(x' - y + t • (x - x')) := by abel
        rw [← sub_eq_zero, h', h0', neg_zero]
      rw [this, segment_eq_image']
      exact ⟨t, ht, rfl⟩
    have hFD := fderiv_diff_bound hg hb2 (x' - y) v hseg
    have hxv : x' - y + v = x - y := by rw [hv]; abel
    rw [hxv] at hFD
    have hdb : ‖RieszMF.Global.mGrad M g (x - y) - RieszMF.Global.mGrad M g (x' - y)‖ₑ ≤
        ENNReal.ofReal (mnorm M) * (‖v‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y) := by
       calc ‖RieszMF.Global.mGrad M g (x - y) - RieszMF.Global.mGrad M g (x' - y)‖ₑ
              ≤ ENNReal.ofReal (mnorm M) * ‖fderiv ℝ g (x - y) - fderiv ℝ g (x' - y)‖ₑ := by
                unfold RieszMF.Global.mGrad
                rw [← map_sub, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mnorm_nonneg M)]
                apply ENNReal.ofReal_le_ofReal
                refine (mnorm_le M _).trans (le_of_eq ?_)
                rw [norm_gradient_sub]
            _ ≤ ENNReal.ofReal (mnorm M) * ∫⁻ t in Icc (0:ℝ) 1,
                  ENNReal.ofReal (C2 * ‖x' - y + t • v‖ ^ (-a2)) * ‖v‖ₑ := by gcongr
            _ = ENNReal.ofReal (mnorm M) * (‖v‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y) := by
                congr 1
                rw [← lintegral_const_mul' _ _ enorm_ne_top]
                apply lintegral_congr; intro t
                rw [hk, mul_comm]; congr 4; abel
    rw [enorm_smul]
    calc ‖μ y‖ₑ * ‖RieszMF.Global.mGrad M g (x - y) - RieszMF.Global.mGrad M g (x' - y)‖ₑ
        ≤ ‖μ y‖ₑ * (ENNReal.ofReal (mnorm M) * (‖v‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y)) := by gcongr
      _ = _ := by ring
  -- integrate
  have hmeas_k : Measurable (Function.uncurry k) := by
    rw [hk]
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.const_mul
    apply Measurable.pow_const
    apply Measurable.norm
    exact ((measurable_const.add (measurable_fst.smul measurable_const)).sub measurable_snd)
  have hint : ∫⁻ y, ‖μ y‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y ≤ ENNReal.ofReal (C2 * K) := by
    calc ∫⁻ y, ‖μ y‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y
        = ∫⁻ y, ∫⁻ t in Icc (0:ℝ) 1, ‖μ y‖ₑ * k t y := by
          apply lintegral_congr; intro y
          rw [lintegral_const_mul' _ _ enorm_ne_top]
      _ = ∫⁻ t in Icc (0:ℝ) 1, ∫⁻ y, ‖μ y‖ₑ * k t y := by
          apply lintegral_lintegral_swap
          show AEMeasurable (fun q : E × ℝ => ‖μ q.1‖ₑ * k q.2 q.1) _
          exact (hμ1.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).mul (hmeas_k.comp measurable_swap).aemeasurable
      _ ≤ ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (C2 * K) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro t _
          have hRB := L23.riesz_bound (p := ⊤) (q := ENNReal.ofReal 1) hd1 ha2 le_rfl
            (by simpa using ha2d) rfl (by simp) hμ1 hμi (x' + t • v)
          calc ∫⁻ y, ‖μ y‖ₑ * k t y
              = ENNReal.ofReal C2 * ∫⁻ y, ENNReal.ofReal (|μ y| * ‖x' + t • v - y‖ ^ (-a2)) := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                apply lintegral_congr; intro y
                rw [hk, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
                  ← ENNReal.ofReal_mul hC2]
                congr 1; ring
            _ ≤ ENNReal.ofReal C2 * ENNReal.ofReal K := by gcongr
            _ = ENNReal.ofReal (C2 * K) := (ENNReal.ofReal_mul hC2).symm
      _ = ENNReal.ofReal (C2 * K) := by simp
  have hfinal : ‖RieszMF.Global.velocity M g μ x - RieszMF.Global.velocity M g μ x'‖ₑ ≤
      ENNReal.ofReal (mnorm M * C2 * K * ‖v‖) := by
    rw [hdiff]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)]
    calc ENNReal.ofReal (mnorm M) * ‖v‖ₑ * ∫⁻ y, ‖μ y‖ₑ * ∫⁻ t in Icc (0:ℝ) 1, k t y
        ≤ ENNReal.ofReal (mnorm M) * ‖v‖ₑ * ENNReal.ofReal (C2 * K) := by gcongr
      _ = _ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (mnorm_nonneg M),
          ← ENNReal.ofReal_mul (mul_nonneg (mnorm_nonneg M) (norm_nonneg _))]
        congr 1; ring
  rw [← ofReal_norm] at hfinal
  have := (ENNReal.ofReal_le_ofReal_iff (by
    have := mnorm_nonneg M; positivity)).1 hfinal
  rw [hv] at this
  calc _ ≤ mnorm M * C2 * K * ‖x - x'‖ := this
    _ = _ := by rw [hK]

end VL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

theorem solution :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 ≤ s → s < (d : ℝ) - 2 →
    ∀ (M : Matrix (Fin d) (Fin d) ℝ) (g : RieszMF.Linear.E d → ℝ), RieszMF.Linear.AssumpIV d s g →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : RieszMF.Linear.E d → ℝ, RieszMF.Global.IsProbDensity μ →
      LipschitzWith (Real.toNNReal (C * RieszMF.Global.supNorm μ ^ ((s + 2) / d)))
        (RieszMF.Global.velocity M g μ) := by
  intro d s hd hs0 hs M g hIV
  have hd2 : 2 ≤ d := by omega
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C1, hC1⟩ := hIV.2 1
  obtain ⟨C2, hC2⟩ := hIV.2 2
  have hb1 : ∀ z : RieszMF.Linear.E d, z ≠ 0 →
      ‖iteratedFDeriv ℝ 1 g z‖ ≤ max C1 0 * ‖z‖ ^ (-(s + 1)) := by
    intro z hz
    have h := hC1 z hz
    rw [if_neg (by intro h'; exact one_ne_zero h'.2), mul_zero, add_zero] at h
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hb2 : ∀ z : RieszMF.Linear.E d, z ≠ 0 →
      ‖iteratedFDeriv ℝ 2 g z‖ ≤ max C2 0 * ‖z‖ ^ (-(s + 2)) := by
    intro z hz
    have h := hC2 z hz
    rw [if_neg (by intro h'; exact two_ne_zero h'.2), mul_zero, add_zero] at h
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  set Cst := VL.mnorm M * max C2 0 * (L23.Iconst d ((s + 2) * 1) ^ (1 / (1:ℝ)) + 1) with hCst
  have hI0 := L23.Iconst_nonneg (d := d) (b := (s + 2) * 1) (by linarith)
  have hCst0 : 0 ≤ Cst := by
    have := VL.mnorm_nonneg M
    have : 0 ≤ max C2 0 := le_max_right _ _
    positivity
  refine ⟨Cst, hCst0, ?_⟩
  intro μ hμ
  have hμ1 : MemLp μ 1 volume := memLp_one_iff_integrable.2 hμ.2.1
  have hone : (eLpNorm μ 1 volume).toReal = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hμ.2.1]
    have : ∫ x, ‖μ x‖ = ∫ x, μ x := by
      apply integral_congr_ae
      filter_upwards [hμ.2.2.1] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
    rw [this, hμ.2.2.2]; simp
  rw [lipschitzWith_iff_norm_sub_le]
  intro x x'
  have h := VL.vel_lip hd2 hIV.1 (le_max_right C1 0) (le_max_right C2 0) (by linarith)
    (by linarith) (by linarith) (by linarith) hb1 hb2 M hμ1 hμ.1 x x'
  rw [hone, Real.one_rpow, mul_one, div_one] at h
  refine h.trans (le_of_eq ?_)
  have hsn : 0 ≤ RieszMF.Global.supNorm μ := ENNReal.toReal_nonneg
  rw [Real.coe_toNNReal _ (mul_nonneg hCst0 (Real.rpow_nonneg hsn _))]
  simp only [hCst, RieszMF.Global.supNorm, div_one, Real.rpow_one, mul_one]
  ring
