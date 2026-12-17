-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.hp_bounded_factor_product
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T23:50:30.037425+00:00
-- url     : https://prove2.me/submissions/69bc4974-7531-4439-a9ae-bbf9dacc5fda

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_b2.hex_02.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_strong_integral
import Theorems.hex_17.hex_09.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_extension

-- Portions adapted from bhiaibogf, Prove2Me submission 4c381f37-09c6-494e-ae87-6eddc8e53e4c (Apache-2.0).
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06
open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain GraphCore restrictGraph)
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage)

namespace KernelLaw

set_option linter.unusedSectionVars false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

-- Bounds and Bochner integrability for the orbit of a bounded semigroup.
private theorem time_zero {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) : T 0 x = x := by
  rw [hT.1.1, ContinuousLinearMap.id_apply]

private theorem time_add {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) : T (s + t) x = T s (T t x) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [time_zero hT]
  rcases ht.eq_or_lt with rfl | ht
  · simp [time_zero hT]
  rw [hT.1.2.1 s t hs ht, ContinuousLinearMap.comp_apply]

private theorem semigroup_norm {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 ≤ t) :
    ‖T t‖ ≤ semigroupBound T := by
  obtain ⟨M, _, hM⟩ := hT.1.2.2.1
  exact le_csSup (⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩ :
    BddAbove {r | ∃ s : ℝ, 0 ≤ s ∧ r = ‖T s‖}) ⟨t, ht, rfl⟩

private theorem semigroup_nonneg {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    0 ≤ semigroupBound T := (norm_nonneg (T 0)).trans (semigroup_norm hT le_rfl)

private theorem orbit_norm {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖T t x‖ ≤ semigroupBound T * ‖x‖ :=
  ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (semigroup_norm hT ht) (norm_nonneg x))

private theorem orbit_continuous {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Continuous (fun s : ℝ≥0 => T (s : ℝ) x) :=
  (hT.2 x).comp_continuous NNReal.continuous_coe fun s => s.2

-- The real Laplace transform determines a finite positive measure.
private def exponential (z : ℝ) (s : ℝ≥0) : ℝ := Real.exp (-(s : ℝ) * z)

private theorem exp_bound {z : ℝ} (hz : 0 ≤ z) (s : ℝ≥0) : ‖exponential z s‖ ≤ 1 := by
  rw [exponential, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.2) hz)

private theorem exp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℝ} (hz : 0 ≤ z) :
    Integrable (exponential z) μ :=
  Integrable.of_bound ((by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable)
    1 (Eventually.of_forall (exp_bound hz))

private theorem pos_laplace_unique (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z > (0 : ℝ), ∫ s, exponential z s ∂μ = ∫ s, exponential z s ∂ν) : μ = ν := by
  let f : ℝ≥0 → ℝ := (↑)
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply hf.map_injective
  apply Kyprianou.Ch08.StageB.p2m81_finite_measure_eq_of_positive_laplace_eq_public
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · intro z hz
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-z * x))) := by fun_prop
    rw [lintegral_map hm hf.measurable, lintegral_map hm hf.measurable]
    have he : (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-z * f s))) =
        fun s => ENNReal.ofReal (exponential z s) := by ext s; simp [exponential, f, mul_comm]
    simp only [he, ← ofReal_integral_eq_lintegral_ofReal (exp_int _ hz.le)
      (Eventually.of_forall fun s => (Real.exp_pos (-(s:ℝ)*z)).le), h z hz]

private def measureEval (μ : Measure ℝ≥0) (T : ℝ → X →L[ℂ] X) (x : X) : X :=
  ∫ s : ℝ≥0, T (s : ℝ) x ∂μ

private theorem orbit_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : Integrable (fun s : ℝ≥0 => T (s : ℝ) x) μ :=
  Integrable.of_bound (orbit_continuous hT x).aestronglyMeasurable _
    (Eventually.of_forall fun s => orbit_norm hT s.2 x)

private theorem measureEval_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    ‖measureEval μ T x‖ ≤ μ.real univ * (semigroupBound T * ‖x‖) := by
  calc _ ≤ ∫ s : ℝ≥0, ‖T (s : ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
       _ ≤ ∫ _ : ℝ≥0, semigroupBound T * ‖x‖ ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
            (Eventually.of_forall fun s => orbit_norm hT s.2 x)
       _ = _ := by rw [integral_const, smul_eq_mul]

-- Represent a signed measure by the difference of two finite positive measures.
private structure RealKernel where
  pos : Measure ℝ≥0
  neg : Measure ℝ≥0
  finite_pos : IsFiniteMeasure pos := by infer_instance
  finite_neg : IsFiniteMeasure neg := by infer_instance

attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg

private def RealKernel.value (k : RealKernel) (z : ℝ) : ℝ :=
  (∫ s, exponential z s ∂k.pos) - ∫ s, exponential z s ∂k.neg

private def RealKernel.eval (k : RealKernel) (T : ℝ → X →L[ℂ] X) (x : X) : X :=
  measureEval k.pos T x - measureEval k.neg T x

private def RealKernel.ofMeasure (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : RealKernel := ⟨μ, 0, inferInstance, inferInstance⟩

private theorem RealKernel.eval_eq_of_value_eq (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (h : ∀ z > (0 : ℝ), k.value z = l.value z) (x : X) :
    k.eval T x = l.eval T x := by
  have he : k.pos + l.neg = l.pos + k.neg := by
    apply pos_laplace_unique
    intro z hz
    rw [integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le),
      integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le)]
    have hh := h z hz
    unfold RealKernel.value at hh
    linarith
  have he' := congrArg (fun μ => measureEval μ T x) he
  unfold measureEval at he'
  rw [integral_add_measure (orbit_int _ hT x) (orbit_int _ hT x),
    integral_add_measure (orbit_int _ hT x) (orbit_int _ hT x)] at he'
  unfold RealKernel.eval measureEval
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he')

private def conv (μ ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  (μ.prod ν).map (fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2)

private instance (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (conv μ ν) := Measure.isFiniteMeasure_map _ _

private theorem positive_conv_value (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℝ} (_hz : 0 ≤ z) : ∫ s, exponential z s ∂conv μ ν =
      (∫ s, exponential z s ∂μ) * (∫ s, exponential z s ∂ν) := by
  rw [conv, integral_map (by fun_prop) (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable]
  simp_rw [show ∀ p : ℝ≥0 × ℝ≥0, exponential z (p.1 + p.2) = exponential z p.1 * exponential z p.2 from
    fun p => by simp only [exponential, NNReal.coe_add]; rw [← Real.exp_add]; congr 1; ring]
  exact integral_prod_mul _ _

private theorem positive_conv_eval (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval (conv μ ν) T x = measureEval μ T (measureEval ν T x) := by
  unfold measureEval conv
  rw [integral_map (by fun_prop) (orbit_continuous hT x).aestronglyMeasurable]
  have hc : Continuous (fun p : ℝ≥0 × ℝ≥0 => T ↑(p.1 + p.2) x) :=
    (orbit_continuous hT x).comp (continuous_fst.add continuous_snd)
  rw [integral_prod _ (Integrable.of_bound hc.aestronglyMeasurable _
    (Eventually.of_forall fun p : ℝ≥0 × ℝ≥0 => orbit_norm hT (p.1+p.2).2 x))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← (T (s : ℝ)).integral_comp_comm (orbit_int ν hT x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change T ((s : ℝ) + (t : ℝ)) x = T (s : ℝ) (T (t : ℝ) x)
  exact time_add hT s.2 t.2 x

private theorem measureEval_add_measure (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval (μ + ν) T x = measureEval μ T x + measureEval ν T x :=
  integral_add_measure (orbit_int μ hT x) (orbit_int ν hT x)

private theorem measureEval_add (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    measureEval μ T (x + y) = measureEval μ T x + measureEval μ T y := by
  simp only [measureEval, map_add, integral_add (orbit_int μ hT x) (orbit_int μ hT y)]

private theorem measureEval_sub (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    measureEval μ T (x - y) = measureEval μ T x - measureEval μ T y := by
  simp only [measureEval, map_sub, integral_sub (orbit_int μ hT x) (orbit_int μ hT y)]

private theorem measureEval_smul (μ : Measure ℝ≥0) (T : ℝ → X →L[ℂ] X) (c : ℂ) (x : X) :
    measureEval μ T (c • x) = c • measureEval μ T x := by
  simp only [measureEval, map_smul, integral_smul]

private def RealKernel.mul (k l : RealKernel) : RealKernel :=
  ⟨conv k.pos l.pos + conv k.neg l.neg, conv k.pos l.neg + conv k.neg l.pos, inferInstance, inferInstance⟩

private theorem RealKernel.value_mul (k l : RealKernel) {z : ℝ} (hz : 0 ≤ z) :
    (k.mul l).value z = k.value z * l.value z := by
  simp only [RealKernel.mul, RealKernel.value, integral_add_measure (exp_int _ hz) (exp_int _ hz),
    positive_conv_value _ _ hz]
  ring

private theorem RealKernel.eval_mul (k l : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (k.mul l).eval T x = k.eval T (l.eval T x) := by
  simp only [RealKernel.mul, RealKernel.eval, measureEval_add_measure _ _ hT,
    positive_conv_eval _ _ hT x, measureEval_sub _ hT]
  abel

private theorem RealKernel.eval_comm (k l : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    k.eval T (l.eval T x) = l.eval T (k.eval T x) := by
  rw [← k.eval_mul l hT, ← l.eval_mul k hT]
  exact (k.mul l).eval_eq_of_value_eq (l.mul k) hT
    (fun z hz => by rw [k.value_mul l hz.le, l.value_mul k hz.le, mul_comm]) x
private theorem RealKernel.eval_sub (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    k.eval T (x-y) = k.eval T x - k.eval T y := by
  simp only [RealKernel.eval, measureEval_sub _ hT]
  abel

private theorem RealKernel.eval_smul (k : RealKernel) (T : ℝ → X →L[ℂ] X) (c : ℂ) (x : X) :
    k.eval T (c • x) = c • k.eval T x := by
  simp only [RealKernel.eval, measureEval_smul, smul_sub]

private theorem RealKernel.eval_add (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    k.eval T (x+y) = k.eval T x + k.eval T y := by
  simp only [RealKernel.eval, measureEval_add _ hT]
  abel

private theorem RealKernel.eval_bound (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    ‖k.eval T x‖ ≤ (k.pos.real univ + k.neg.real univ) * (semigroupBound T * ‖x‖) := by
  calc _ ≤ ‖measureEval k.pos T x‖ + ‖measureEval k.neg T x‖ := norm_sub_le _ _
       _ ≤ _ := by rw [add_mul]; exact add_le_add (measureEval_bound _ hT _) (measureEval_bound _ hT _)

-- Split the chosen complex density into real and imaginary signed kernels.
private theorem density_orbit_int (μ : Measure ℝ≥0) {c : ℝ≥0 → ℂ} (hc : Integrable c μ)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Integrable (fun s : ℝ≥0 => c s • T (s : ℝ) x) μ := by
  refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
    (hc.aestronglyMeasurable.smul (orbit_continuous hT x).aestronglyMeasurable) ?_
  exact .of_forall fun s => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (orbit_norm hT s.2 x) (norm_nonneg _)

private def densityKernel (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ) : RealKernel :=
  ⟨μ.withDensity (fun s => ENNReal.ofReal (c s)), μ.withDensity (fun s => ENNReal.ofReal (-c s)),
    isFiniteMeasure_withDensity_ofReal hc.2, isFiniteMeasure_withDensity_ofReal hc.neg.2⟩

private theorem densityKernel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ≥0} {c : ℝ≥0 → ℝ} (hc : Integrable c μ) {f : ℝ≥0 → E}
    (hp : Integrable (fun s => max (c s) 0 • f s) μ)
    (hn : Integrable (fun s => max (-c s) 0 • f s) μ) :
    (∫ s, f s ∂(densityKernel μ c hc).pos) - (∫ s, f s ∂(densityKernel μ c hc).neg) =
      ∫ s, c s • f s ∂μ := by
  simp only [densityKernel]
  have hp' : AEMeasurable (fun s => ENNReal.ofReal (c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.aemeasurable
  have hn' : AEMeasurable (fun s => ENNReal.ofReal (-c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.neg.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp' (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hn' (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  rw [← integral_sub hp hn]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← sub_smul, max_zero_sub_eq_self]

private theorem densityKernel_value (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {z : ℝ} (hz : 0 ≤ z) : (densityKernel μ c hc).value z = ∫ s, c s * exponential z s ∂μ := by
  apply densityKernel_integral hc
  · refine hc.norm.mono' ((hc.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (le_abs_self _) (abs_nonneg _))
  · refine hc.norm.mono' ((hc.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (-c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (neg_le_abs _) (abs_nonneg _))

private theorem densityKernel_eval (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (densityKernel μ c hc).eval T x = ∫ s, c s • T (s : ℝ) x ∂μ := by
  apply densityKernel_integral hc
  · refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
      ((hc.aemeasurable.max aemeasurable_const).aestronglyMeasurable.smul
        (orbit_continuous hT x).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _)) (orbit_norm hT s.2 x)
      (norm_nonneg _) (abs_nonneg _)
  · refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
      ((hc.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable.smul
        (orbit_continuous hT x).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _)) (orbit_norm hT s.2 x)
      (norm_nonneg _) (abs_nonneg _)

private theorem kernelOfRep {f : ℂ → ℂ} {d} (hd : FiniteRep f d)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) : ∃ kr ki : RealKernel,
    (∀ z > (0 : ℝ), kr.value z = (f (z : ℂ)).re ∧ ki.value z = (f (z : ℂ)).im) ∧
    ∀ x : X, (∫ s, d.2 s • T (s : ℝ) x ∂d.1) = kr.eval T x + Complex.I • ki.eval T x := by
  classical
  have : IsFiniteMeasure d.1 := hd.1
  have hRe : Integrable (fun s => (d.2 s).re) d.1 := Complex.reCLM.integrable_comp hd.2.1
  have hIm : Integrable (fun s => (d.2 s).im) d.1 := Complex.imCLM.integrable_comp hd.2.1
  let kr := densityKernel d.1 (fun s => (d.2 s).re) hRe
  let ki := densityKernel d.1 (fun s => (d.2 s).im) hIm
  refine ⟨kr, ki, ?_, ?_⟩
  · intro z hz
    have he := (hd.2.2 (z : ℂ) (by simpa using hz)).2
    have hi := (hd.2.2 (z : ℂ) (by simpa using hz)).1
    have hexp (s : ℝ≥0) : Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) = (exponential z s : ℂ) := by
      unfold exponential
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    constructor
    · rw [show kr.value z = ∫ s, (d.2 s).re * exponential z s ∂d.1 from densityKernel_value _ _ hRe hz.le]
      have hr := congrArg Complex.reCLM he
      rw [← Complex.reCLM.integral_comp_comm hi] at hr
      calc _ = ∫ s, Complex.reCLM (Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) * d.2 s) ∂d.1 := by
                  refine integral_congr_ae (.of_forall fun s => ?_)
                  dsimp only
                  rw [hexp]
                  simp [mul_comm]
           _ = _ := hr.symm
    · rw [show ki.value z = ∫ s, (d.2 s).im * exponential z s ∂d.1 from densityKernel_value _ _ hIm hz.le]
      have hr := congrArg Complex.imCLM he
      rw [← Complex.imCLM.integral_comp_comm hi] at hr
      calc _ = ∫ s, Complex.imCLM (Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) * d.2 s) ∂d.1 := by
                  refine integral_congr_ae (.of_forall fun s => ?_)
                  dsimp only
                  rw [hexp]
                  simp [mul_comm]
           _ = _ := hr.symm
  · intro x
    change (∫ s, d.2 s • T (s : ℝ) x ∂d.1) = _
    have hsplit : ∀ s : ℝ≥0, d.2 s • T (s : ℝ) x =
        ((d.2 s).re : ℂ) • T (s : ℝ) x + Complex.I • (((d.2 s).im : ℂ) • T (s : ℝ) x) := by
      intro s
      rw [← mul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]
    simp_rw [hsplit]
    have hire : Integrable (fun s => ((d.2 s).re : ℂ) • T (s : ℝ) x) d.1 :=
      density_orbit_int _ (Complex.ofRealCLM.integrable_comp hRe) hT x
    have hiim : Integrable (fun s => ((d.2 s).im : ℂ) • T (s : ℝ) x) d.1 :=
      density_orbit_int _ (Complex.ofRealCLM.integrable_comp hIm) hT x
    have hiim' : Integrable (fun s => Complex.I • (((d.2 s).im : ℂ) • T (s : ℝ) x)) d.1 :=
      Integrable.smul Complex.I hiim
    rw [integral_add hire hiim', integral_smul]
    change (∫ s, (d.2 s).re • T (s : ℝ) x ∂d.1) + Complex.I • (∫ s, (d.2 s).im • T (s : ℝ) x ∂d.1) = _
    rw [← densityKernel_eval _ _ hRe hT x, ← densityKernel_eval _ _ hIm hT x]

private def complexExponential (z : ℂ) (s : ℝ≥0) : ℂ := Complex.exp (-((s : ℝ) : ℂ) * z)

private theorem complexExp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (complexExponential z) μ := by
  refine Integrable.of_bound (by fun_prop [complexExponential]) 1 (.of_forall fun s => ?_)
  rw [complexExponential, Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg s.2 hz

private def RealKernel.symbol (k : RealKernel) (z : ℂ) : ℂ :=
  (∫ s, complexExponential z s ∂k.pos) - ∫ s, complexExponential z s ∂k.neg

private theorem RealKernel.symbol_ofReal (k : RealKernel) (z : ℝ) :
    k.symbol (z : ℂ) = (k.value z : ℂ) := by
  have h (s : ℝ≥0) : complexExponential (z : ℂ) s = (exponential z s : ℂ) := by
    rw [complexExponential, exponential, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [RealKernel.symbol, RealKernel.value, h, Complex.ofReal_sub, integral_complex_ofReal]

private theorem RealKernel.symbol_mul (k l : RealKernel) {z : ℂ} (hz : 0 ≤ z.re) :
    (k.mul l).symbol z = k.symbol z * l.symbol z := by
  have hp (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      ∫ s, complexExponential z s ∂conv μ ν =
        (∫ s, complexExponential z s ∂μ) * (∫ s, complexExponential z s ∂ν) := by
    rw [conv, integral_map (by fun_prop)
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable]
    simp_rw [show ∀ p : ℝ≥0 × ℝ≥0, complexExponential z (p.1 + p.2) =
      complexExponential z p.1 * complexExponential z p.2 from fun p => by
        simp only [complexExponential, NNReal.coe_add, Complex.ofReal_add]
        rw [← Complex.exp_add]; congr 1; ring]
    exact integral_prod_mul _ _
  simp only [RealKernel.mul, RealKernel.symbol, integral_add_measure (complexExp_int _ hz)
    (complexExp_int _ hz), hp]
  ring

private theorem norm_complexExp {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg hs hz
private theorem laplaceImage_finiteRep {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩
private def RealKernel.plus (k l : RealKernel) : RealKernel :=
  ⟨k.pos + l.pos, k.neg + l.neg, inferInstance, inferInstance⟩

private theorem RealKernel.plus_symbol (k l : RealKernel) {z : ℂ} (hz : 0 ≤ z.re) :
    (k.plus l).symbol z = k.symbol z + l.symbol z := by
  simp only [RealKernel.plus, RealKernel.symbol,
    integral_add_measure (complexExp_int _ hz) (complexExp_int _ hz)]
  abel

private theorem RealKernel.plus_eval (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : (k.plus l).eval T x = k.eval T x + l.eval T x := by
  simp only [RealKernel.plus, RealKernel.eval, measureEval_add_measure _ _ hT]
  abel

private theorem RealKernel.laplaceImage (k : RealKernel) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → f z = k.symbol z) : LaplaceImage f := by
  let μ := k.pos + k.neg
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (k.pos + k.neg))
  have hp : k.pos ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : k.neg ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p : ℝ≥0 → ℂ := fun s => ((k.pos.rnDeriv μ s).toReal : ℂ)
  let n : ℝ≥0 → ℂ := fun s => ((k.neg.rnDeriv μ s).toReal : ℂ)
  have hip : Integrable p μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  have hin : Integrable n μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  refine ⟨μ, fun s => p s - n s, inferInstance, hip.sub hin, fun z hz => ?_⟩
  have hbound : ∀ s, ‖complexExponential z s‖ ≤ 1 := fun s => norm_complexExp hz.le s.2
  have hm : Continuous (complexExponential z) := by fun_prop [complexExponential]
  have hint (d : ℝ≥0 → ℂ) (hd : Integrable d μ) :
      Integrable (fun s => complexExponential z s * d s) μ := by
    refine hd.norm.mono' (hm.aestronglyMeasurable.mul hd.aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound s)
  refine ⟨hint _ (hip.sub hin), ?_⟩
  rw [hf z hz, RealKernel.symbol]
  change _ = ∫ s, complexExponential z s * (p s - n s) ∂μ
  simp only [mul_sub]
  rw [integral_sub (hint p hip) (hint n hin)]
  rw [← Measure.withDensity_rnDeriv_eq _ _ hp, ← Measure.withDensity_rnDeriv_eq _ _ hn,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
  simp only [p, n, Complex.real_smul, mul_comm]

private theorem changeRep {f : ℂ → ℂ} {μ : Measure ℝ≥0} {c : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hm : μ ≪ ν) :
    FiniteRep f (ν, fun s => (μ.rnDeriv ν s).toReal • c s) := by
  haveI : IsFiniteMeasure μ := h.1
  refine ⟨inferInstanceAs (IsFiniteMeasure ν), (integrable_rnDeriv_smul_iff hm).mpr h.2.1, ?_⟩
  intro z hz
  simp only [mul_smul_comm]
  exact ⟨(integrable_rnDeriv_smul_iff hm).mpr (h.2.2 z hz).1,
    (h.2.2 z hz).2.trans (integral_rnDeriv_smul hm).symm⟩

private theorem repSum {f g : ℂ → ℂ} {μ : Measure ℝ≥0} {c d : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (k : FiniteRep g (μ,d)) :
    FiniteRep (f+g) (μ,fun s => c s + d s) := by
  refine ⟨h.1,h.2.1.add k.2.1, fun z hz => ?_⟩
  obtain ⟨hi,he⟩ := h.2.2 z hz
  obtain ⟨ki,ke⟩ := k.2.2 z hz
  simp only [Pi.add_apply, mul_add]
  exact ⟨hi.add ki, (congrArg₂ (· + ·) he ke).trans (integral_add hi ki).symm⟩

private theorem commonRep {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    ∃ (μ : Measure ℝ≥0) (c d : ℝ≥0 → ℂ), FiniteRep f (μ,c) ∧ FiniteRep g (μ,d) := by
  obtain ⟨μ,c,hμ,hc,hr⟩ := hf
  obtain ⟨ν,d,hν,hd,hs⟩ := hg
  exact ⟨μ+ν,_,_,changeRep (μ := μ) (c := c) ⟨hμ,hc,hr⟩ _
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    changeRep (μ := ν) (c := d) ⟨hν,hd,hs⟩ _
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩

private theorem repImage {f : ℂ → ℂ} {d} (h : FiniteRep f d) : LaplaceImage f :=
  ⟨d.1,d.2,h⟩

private theorem imAdd {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    LaplaceImage (f+g) := by
  obtain ⟨μ,c,d,h,k⟩ := commonRep hf hg
  exact repImage (repSum h k)

private theorem repScalar {f : ℂ → ℂ} {μ : Measure ℝ≥0} {c : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (a : ℂ) :
    FiniteRep (a • f) (μ, fun s => a * c s) := by
  refine ⟨h.1, h.2.1.const_mul a, fun z hz => ?_⟩
  obtain ⟨hi,he⟩ := h.2.2 z hz
  simp only [Pi.smul_apply, smul_eq_mul, he, mul_left_comm _ a, integral_const_mul]
  exact ⟨hi.const_mul _,trivial⟩

private theorem imScalar {f : ℂ → ℂ} (hf : LaplaceImage f) (a : ℂ) :
    LaplaceImage (a • f) := by
  obtain ⟨⟨μ,c⟩,h⟩ := laplaceImage_finiteRep hf
  exact repImage (repScalar h a)

private theorem repOne : FiniteRep 1 (Measure.dirac 0, fun _ => 1) := by
  refine ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac (0:ℝ≥0))),integrable_const _,fun z _ => ?_⟩
  simp [integrable_dirac]

private theorem imCongr {f g : ℂ → ℂ} (hf : LaplaceImage f)
    (he : ∀ z : ℂ, 0 < z.re → g z = f z) : LaplaceImage g := by
  obtain ⟨μ,c,hμ,hc,hr⟩ := hf
  exact ⟨μ,c,hμ,hc,fun z hz => ⟨(hr z hz).1, (he z hz).trans (hr z hz).2⟩⟩

private theorem densitySymbol (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    (densityKernel μ c hc).symbol z = ∫ s, (c s : ℂ) * complexExponential z s ∂μ := by
  change _ = ∫ s, c s • complexExponential z s ∂μ
  have hi (d : ℝ≥0 → ℝ) (h : Integrable d μ) :
      Integrable (fun s => max (d s) 0 • complexExponential z s) μ := by
    have h' : Integrable (fun s => max (d s) 0) μ := by
      refine h.norm.mono' (h.aemeasurable.max aemeasurable_const).aestronglyMeasurable (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine h'.norm.mono' (h'.aestronglyMeasurable.smul
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable) ?_
    exact .of_forall fun s => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexExp hz s.2)
  exact densityKernel_integral hc (hi _ hc) (hi _ hc.neg)

private def paired (k l : RealKernel) : ℂ → ℂ := k.symbol + Complex.I • l.symbol

private theorem pairedImage (k l : RealKernel) : LaplaceImage (paired k l) :=
  imAdd (k.laplaceImage fun _ _ => rfl) (imScalar (l.laplaceImage fun _ _ => rfl) _)

private theorem splitImage {f : ℂ → ℂ} (hf : LaplaceImage f) :
    ∃ k l : RealKernel, ∀ z : ℂ, 0 < z.re → f z = paired k l z := by
  obtain ⟨μ,c,hμ,hc,h⟩ := hf
  have hr : Integrable (fun s => (c s).re) μ := Complex.reCLM.integrable_comp hc
  have hi : Integrable (fun s => (c s).im) μ := Complex.imCLM.integrable_comp hc
  refine ⟨densityKernel μ _ hr,densityKernel μ _ hi,fun z hz => ?_⟩
  have hi' (d : ℝ≥0 → ℝ) (hd : Integrable d μ) :
      Integrable (fun s => (d s : ℂ) * complexExponential z s) μ := by
    have hh : Integrable (fun s => (d s : ℂ)) μ := Complex.ofRealCLM.integrable_comp hd
    refine hh.norm.mono' (hh.aestronglyMeasurable.mul
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable) ?_
    exact .of_forall fun s => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexExp hz.le s.2)
  rw [(h z hz).2, paired, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    densitySymbol _ _ _ hz.le, densitySymbol _ _ _ hz.le, ← integral_const_mul,
    ← integral_add (hi' _ hr) ((hi' _ hi).const_mul _)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [complexExponential]
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im, mul_comm]

private def flipK (k : RealKernel) : RealKernel := ⟨k.neg,k.pos,inferInstance,inferInstance⟩

private theorem imMul {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    LaplaceImage (f*g) := by
  obtain ⟨k,l,h⟩ := splitImage hf
  obtain ⟨p,q,j⟩ := splitImage hg
  apply imCongr (pairedImage ((k.mul p).plus (flipK (l.mul q))) ((k.mul q).plus (l.mul p)))
  intro z hz
  have hn (w : RealKernel) : (flipK w).symbol z = - w.symbol z := by
    simp [flipK, RealKernel.symbol]
  simp only [Pi.mul_apply,h z hz,j z hz,paired,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    RealKernel.plus_symbol _ _ hz.le,hn,RealKernel.symbol_mul _ _ hz.le]
  linear_combination (l.symbol z * q.symbol z) * Complex.I_sq

private theorem oneReg {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f : ℂ → ℂ}
    (hf : LaplaceImage f) : HPRegularizer T f 1 := by
  refine ⟨repImage repOne,by rwa [one_mul],?_⟩
  intro x y h
  simpa only [(hp_strong_integral T hT).2.1] using h

private theorem mulEval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f g : ℂ → ℂ}
    (hf : LaplaceImage f) (hg : LaplaceImage g) (x : X) :
    hpEval T (f*g) x = hpEval T f (hpEval T g x) :=
  ((hp_strong_integral T hT).2.2.1 f g hf hg x).2.1

private theorem mulInj {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f g : ℂ → ℂ}
    (hf : LaplaceImage f) (hg : LaplaceImage g)
    (hi : Function.Injective (hpEval T f)) (hj : Function.Injective (hpEval T g)) :
    Function.Injective (hpEval T (f*g)) := by
  intro x y h
  rw [mulEval hT hf hg, mulEval hT hf hg] at h
  exact hj (hi h)

private theorem regEquation {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f a b : ℂ → ℂ}
    (ha : HPRegularizer T f a) (hb : HPRegularizer T f b) {x y : X}
    (he : hpEval T (a*f) x = hpEval T a y) : hpEval T (b*f) x = hpEval T b y := by
  apply ha.2.2
  rw [← mulEval hT ha.1 hb.2.1, ← mulEval hT ha.1 hb.1, mul_left_comm,
    mul_comm a b, mulEval hT hb.1 ha.2.1, mulEval hT hb.1 ha.1, he]

private theorem regGraph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f a : ℂ → ℂ}
    (hf : HPRegularizable T f) (ha : HPRegularizer T f a) :
    hpGraph T f = {p | hpEval T (a*f) p.1 = hpEval T a p.2} := by
  rw [hpGraph, dif_pos hf]
  exact Set.ext fun p => ⟨regEquation hT (Classical.choose_spec hf.2) ha,
    regEquation hT ha (Classical.choose_spec hf.2)⟩
attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg
private def complexLaplace (μ : Measure ℝ≥0) (z : ℂ) : ℂ := ∫ s, complexExponential z s ∂μ
private theorem laplace_differentiable (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (complexLaplace μ) {z | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  let r := z.re / 2
  have hr : 0 < r := half_pos hz
  have hs : {w : ℂ | r < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  let F' (w : ℂ) (s : ℝ≥0) := complexExponential w s * (-((s : ℝ) : ℂ))
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := complexExponential)
    (F' := F') (μ := μ) (bound := fun _ => r⁻¹) hs
    (Eventually.of_forall fun w => (by fun_prop [complexExponential] : Continuous (complexExponential w)).aestronglyMeasurable)
    (complexExp_int μ hz.le)
    ((by change Continuous (fun s : ℝ≥0 => complexExponential z s * (-((s : ℝ) : ℂ)))
         fun_prop [complexExponential] : Continuous (F' z)).aestronglyMeasurable)
    (.of_forall fun s w (hw : r < w.re) => by
      dsimp only [F', complexExponential]
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
        norm_neg]
      have hn : ‖((s : ℝ) : ℂ)‖ = (s : ℝ) := by simp
      rw [hn, inv_eq_one_div, le_div_iff₀ hr]
      calc Real.exp (-(s : ℝ) * w.re) * (s : ℝ) * r ≤ Real.exp (-(s : ℝ) * r) * (s : ℝ) * r := by
             refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ s.2) hr.le
             apply Real.exp_le_exp.mpr
             exact mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr s.2)
           _ = ((s : ℝ) * r) * Real.exp (-((s : ℝ) * r)) := by ring_nf
           _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
           _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num))
    (integrable_const _)
    (.of_forall fun s w _ => by
      simpa only [F', complexExponential, mul_one, id] using ((hasDerivAt_id w).const_mul (-((s : ℝ) : ℂ))).cexp)
  exact H.2.differentiableAt.differentiableWithinAt


private theorem imDiff {f : ℂ → ℂ} (hf : LaplaceImage f) :
    DifferentiableOn ℂ f {z | 0 < z.re} := by
  obtain ⟨k,l,h⟩ := splitImage hf
  have hh (a : RealKernel) : DifferentiableOn ℂ a.symbol {z | 0 < z.re} :=
    (laplace_differentiable a.pos).sub (laplace_differentiable a.neg)
  exact ((hh k).add ((hh l).const_smul Complex.I)).congr (fun z hz => h z hz)

private theorem boundedGraphEq {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {g : ℂ → ℂ}
    (hg : LaplaceImage g) : hpGraph T g = {p | hpEval T g p.1 = p.2} := by
  have h := oneReg hT hg
  rw [regGraph hT ⟨imDiff hg,1,h⟩ h,one_mul]
  simp only [(hp_strong_integral T hT).2.1]

private theorem fullGraph {G : Graph X} (hg : BanachClosedOperator G)
    (hd : ∀ x, ∃ y, (x,y) ∈ G) : Bounded G := by
  choose F hF using hd
  obtain ⟨hc,_,ha,hs,hu⟩ := hg
  let L : X →ₗ[ℂ] X := {
    toFun := F
    map_add' := fun x y => hu _ _ _ (hF _) (ha _ _ _ _ (hF x) (hF y))
    map_smul' := fun c x => hu _ _ _ (hF _) (hs c _ _ (hF x)) }
  have h : G = (L.graph : Set (X × X)) := by
    ext ⟨x,y⟩
    change (x,y) ∈ G ↔ y = F x
    exact ⟨fun h => hu _ _ _ h (hF x), fun e => e.symm ▸ hF x⟩
  have hcl := h ▸ hc
  refine ⟨⟨L,L.continuous_of_isClosed_graph hcl⟩,?_⟩
  rw [h]
  ext ⟨x,y⟩
  rfl

end KernelLaw
open KernelLaw
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
theorem solution (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T)
    (f g : ℂ → ℂ) (hf : HPRegularizable T f) (hg : LaplaceImage g) :
    HPRegularizable T (f * g) ∧
    graphMul (hpGraph T g) (hpGraph T f) ⊆ graphMul (hpGraph T f) (hpGraph T g) ∧
    graphMul (hpGraph T f) (hpGraph T g) = hpGraph T (f * g) ∧
    (Bounded (hpGraph T (f * g)) ↔ graphRange (hpGraph T g) ⊆ graphDomain (hpGraph T f)) := by
  obtain ⟨a,ha⟩ := hf.2
  have hr : HPRegularizer T (f*g) a :=
    ⟨ha.1,by rw [← mul_assoc]; exact imMul ha.2.1 hg,ha.2.2⟩
  have hfg : HPRegularizable T (f*g) := ⟨hf.1.mul (imDiff hg),a,hr⟩
  have hm : graphMul (hpGraph T f) (hpGraph T g) = hpGraph T (f*g) := by
    rw [regGraph hT hf ha,boundedGraphEq hT hg,regGraph hT hfg hr,← mul_assoc]
    ext ⟨x,y⟩
    simp only [graphMul,mem_setOf_eq,exists_eq_left',mulEval hT ha.2.1 hg]
  refine ⟨hfg,?_,hm,?_⟩
  · rw [hm,boundedGraphEq hT hg,regGraph hT hf ha,regGraph hT hfg hr]
    rintro ⟨x,z⟩ ⟨y,h,e⟩
    change hpEval T (a*f) x = hpEval T a y at h
    change hpEval T g y = z at e
    change hpEval T (a*(f*g)) x = hpEval T a z
    rw [← e,← mul_assoc,mul_comm (a*f),mulEval hT hg ha.2.1,h,
      ← mulEval hT hg ha.1,mul_comm,mulEval hT ha.1 hg]
  · constructor
    · rintro ⟨B,hB⟩ y ⟨x,hxy⟩
      have hx : (x,B x) ∈ graphMul (hpGraph T f) (hpGraph T g) := by rw [hm,hB]; rfl
      obtain ⟨w,hw,h⟩ := hx
      rw [boundedGraphEq hT hg] at hw hxy
      have he : w = y := Eq.trans (Eq.symm hw) hxy
      exact ⟨B x,he ▸ h⟩
    · intro h
      apply fullGraph ((hp_extension T hT).2 _ hfg).1
      intro x
      have hx : (x,hpEval T g x) ∈ hpGraph T g := by rw [boundedGraphEq hT hg]; rfl
      obtain ⟨y,hy⟩ := h ⟨x,hx⟩
      rw [← hm]
      exact ⟨y,_,hx,hy⟩
end
