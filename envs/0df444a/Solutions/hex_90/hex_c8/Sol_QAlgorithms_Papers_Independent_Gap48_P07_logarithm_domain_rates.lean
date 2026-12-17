-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.logarithm_domain_rates
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-17T00:39:45.197264+00:00
-- url     : https://prove2.me/submissions/f24746cb-2f65-4b9e-8eaa-87c0284008d1

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_b2.hex_02.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_strong_integral
import Theorems.hex_17.hex_09.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_extension
import Theorems.hex_52.hex_37.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_hp
import Theorems.hex_4c.hex_ed.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_rate_bounds
import Theorems.hex_4d.hex_06.Thm_QAlgorithms_Papers_Independent_Gap48_P07_rate_laplace_transform
import Theorems.hex_eb.hex_13.Thm_QAlgorithms_Papers_Independent_Gap48_P07_complete_rate_characterization
import Theorems.hex_9c.hex_06.Thm_QAlgorithms_Papers_Independent_Gap48_P07_general_rate
import Theorems.hex_70.hex_20.Thm_QAlgorithms_Papers_Independent_Gap48_P07_logarithmic_range_rate
import Theorems.hex_22.hex_a3.Thm_QAlgorithms_Papers_Independent_Gap48_P07_logarithm_regularizer

-- Portions adapted from bhiaibogf, Prove2Me submission 4c381f37-09c6-494e-ae87-6eddc8e53e4c (Apache-2.0).
-- Portions adapted from bhiaibogf, Prove2Me submission 52170e66-9100-4434-aafb-56c2f091950e (Apache-2.0).
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06

namespace PrescribedRate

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

private theorem RealKernel.eval_fixed (k : RealKernel) {T : ℝ → X →L[ℂ] X} {x : X}
    (hx : ∀ s : ℝ, 0 ≤ s → T s x = x) :
    k.eval T x = (k.pos.real univ - k.neg.real univ) • x := by
  simp [RealKernel.eval, measureEval, hx, sub_smul]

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

private theorem hpEval_kernels (f : ℂ → ℂ) (hex : ∃ d, FiniteRep f d)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) : ∃ kr ki : RealKernel,
    (∀ z > (0 : ℝ), kr.value z = (f (z : ℂ)).re ∧ ki.value z = (f (z : ℂ)).im) ∧
    ∀ x : X, hpEval T f x = kr.eval T x + Complex.I • ki.eval T x := by
  classical
  let d := Classical.choose hex
  have hd : FiniteRep f d := Classical.choose_spec hex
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
    rw [hpEval, dif_pos hex]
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

private def nonnegativeMap (μ : Measure ℝ) : Measure ℝ≥0 := μ.map Real.toNNReal

private instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (nonnegativeMap μ) :=
  Measure.isFiniteMeasure_map _ _

private theorem nonnegativeMap_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂nonnegativeMap μ = ∫ s : ℝ, f s ∂μ := by
  have h : Continuous (fun s : ℝ≥0 => f (s : ℝ)) := hf.comp_continuous NNReal.continuous_coe fun s => s.2
  rw [nonnegativeMap, integral_map measurable_real_toNNReal.aemeasurable h.aestronglyMeasurable]
  exact integral_congr_ae (hμ.mono fun s hs => by simp [Real.coe_toNNReal s hs])

private def complexLaplace (μ : Measure ℝ≥0) (z : ℂ) : ℂ := ∫ s, complexExponential z s ∂μ

private def atom (c : ℝ) (s : ℝ≥0) : Measure ℝ≥0 := ENNReal.ofReal c • Measure.dirac s
private instance (c : ℝ) (s : ℝ≥0) : IsFiniteMeasure (atom c s) :=
  ⟨by simp [atom]⟩

private theorem atom_laplace {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (z : ℂ) :
    complexLaplace (atom c s) z = (c : ℂ) * complexExponential z s := by
  rw [atom, complexLaplace, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, Complex.real_smul]

private theorem atom_eval {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (T : ℝ → X →L[ℂ] X) (x : X) :
    measureEval (atom c s) T x = c • T (s : ℝ) x := by
  rw [atom, measureEval, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc]

private theorem atom_mass {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) : (atom c s).real univ = c := by
  simp [atom, measureReal_def, ENNReal.toReal_ofReal hc]

private theorem smul_mass (μ : Measure ℝ≥0) (c : ℝ) (hc : 0 ≤ c) :
    (ENNReal.ofReal c • μ).real univ = c * μ.real univ := by
  simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

private theorem add_mass (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).real univ = μ.real univ + ν.real univ := by
  simp only [measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem nonnegativeMap_mass (μ : Measure ℝ) : (nonnegativeMap μ).real univ = μ.real univ := by
  rw [measureReal_def, measureReal_def, nonnegativeMap,
    Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ]

private def window (a b : ℝ) : Measure ℝ≥0 := nonnegativeMap (volume.restrict (Ioc a b))

private instance (a b : ℝ) : IsFiniteMeasure (window a b) := inferInstanceAs
  (IsFiniteMeasure (nonnegativeMap (volume.restrict (Ioc a b))))

private theorem window_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂window a b = ∫ u in a..b, f u := by
  rw [window, nonnegativeMap_integral _ hf, intervalIntegral.integral_of_le hab]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ha.trans hs.1.le

private theorem window_mass {a b : ℝ} (hab : a ≤ b) : (window a b).real univ = b - a := by
  rw [window, nonnegativeMap_mass, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private def averageMeasure (t : ℝ) : Measure ℝ≥0 := ENNReal.ofReal t⁻¹ • window 0 t

private instance (t : ℝ) : IsFiniteMeasure (averageMeasure t) :=
  ⟨by
    simp only [averageMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem average_mass {t : ℝ} (ht : 0 < t) : (averageMeasure t).real univ = 1 := by
  rw [averageMeasure, smul_mass _ _ (inv_nonneg.mpr ht.le), window_mass ht.le, sub_zero,
    inv_mul_cancel₀ ht.ne']

private theorem average_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 < t) (x : X) :
    measureEval (averageMeasure t) T x = continuousCesaro T t x := by
  rw [measureEval, averageMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    window_integral (hT.2 x) le_rfl ht.le, continuousCesaro, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le, ← Complex.ofReal_inv, Complex.coe_smul]

private theorem exp_interval (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    (∫ u in a..b, Complex.exp (-(u : ℂ) * z)) =
      (Complex.exp (-(a : ℂ) * z) - Complex.exp (-(b : ℂ) * z)) / z := by
  let F : ℝ → ℂ := fun u => -(Complex.exp (-(u : ℂ) * z)) / z
  have hF (u : ℝ) : HasDerivAt F (Complex.exp (-(u : ℂ) * z)) u := by
    have hg : HasDerivAt (fun v : ℝ => -(v : ℂ) * z) (-z) u := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.neg.mul_const z :
        HasDerivAt (fun v : ℝ => -(Complex.ofRealCLM v) * z) (-1 * z) u)
    have he : -(Complex.exp (-(u : ℂ) * z) * -z) / z = Complex.exp (-(u : ℂ) * z) := by
      field_simp
    rw [← he]
    exact hg.cexp.neg.div_const z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * z)).intervalIntegrable _ _)]
  unfold F
  ring

private theorem exp_on_positive (z : ℂ) : ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (Ici 0) :=
  (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z))).continuousOn

private theorem average_laplace {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    complexLaplace (averageMeasure t) z = cesaroSymbol t z := by
  rw [complexLaplace, averageMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  change t⁻¹ • (∫ s : ℝ≥0, Complex.exp (-((s : ℝ) : ℂ) * z) ∂window 0 t) = _
  rw [window_integral (exp_on_positive z) le_rfl ht.le, exp_interval z hz, cesaroSymbol, if_neg hz,
    Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  ring

private def endpointDifference (t : ℝ≥0) : RealKernel := ⟨Measure.dirac 0, Measure.dirac t, inferInstance, inferInstance⟩

private theorem endpoint_symbol (t : ℝ≥0) (z : ℂ) :
    (endpointDifference t).symbol z = 1 - Complex.exp (-((t : ℝ) : ℂ) * z) := by
  simp [endpointDifference, RealKernel.symbol, complexExponential]

private theorem endpoint_eval (t : ℝ≥0) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (endpointDifference t).eval T x = x - T (t : ℝ) x := by
  simp [endpointDifference, RealKernel.eval, measureEval, time_zero hT]

private theorem ofMeasure_symbol (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (z : ℂ) :
    (RealKernel.ofMeasure μ).symbol z = complexLaplace μ z := by
  simp [RealKernel.ofMeasure, RealKernel.symbol, complexLaplace]

private theorem ofMeasure_eval (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (T : ℝ → X →L[ℂ] X) (x : X) :
    (RealKernel.ofMeasure μ).eval T x = measureEval μ T x := by
  simp [RealKernel.ofMeasure, RealKernel.eval, measureEval]

private def weightedVolume := volume.withDensity (fun u : ℝ => ENNReal.ofReal (Real.exp (-u)))
private def resolventMeasure := nonnegativeMap (weightedVolume.restrict (Ioi 0))

private instance : IsFiniteMeasure resolventMeasure := by
  have H : IsFiniteMeasure (weightedVolume.restrict (Ioi 0)) := by
    constructor
    rw [Measure.restrict_apply_univ, weightedVolume, withDensity_apply _ measurableSet_Ioi]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  exact inferInstanceAs (IsFiniteMeasure (nonnegativeMap (weightedVolume.restrict (Ioi 0))))

private theorem resolvent_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂resolventMeasure = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • f s := by
  unfold resolventMeasure
  rw [nonnegativeMap_integral _ hf ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => hs.le)]
  rw [weightedVolume, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem resolvent_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval resolventMeasure T x = semigroupResolventOne T x := by
  rw [measureEval, resolvent_integral (hT.2 x), semigroupResolventOne]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← Complex.coe_smul, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem resolvent_laplace {z : ℂ} (hz : 0 < z.re) :
    complexLaplace resolventMeasure z = (1 + z)⁻¹ := by
  rw [complexLaplace, show (complexExponential z) = fun s : ℝ≥0 => Complex.exp (-((s : ℝ) : ℂ) * z) from rfl,
    resolvent_integral (exp_on_positive z)]
  have he (s : ℝ) : Real.exp (-s) • Complex.exp (-(s : ℂ) * z) = Complex.exp (-(1 + z) * (s : ℂ)) := by
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]; congr 1; ring
  simp_rw [he]
  have hZ : (1 + z).re > 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi (a := -(1 + z)) (c := 0) (by simp; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private theorem levy_pos (g : BernsteinData) : ∀ᵐ s ∂g.mu, 0 < s := by
  rw [ae_iff]
  simpa only [not_lt, Iic] using g.support_positive

private theorem levy_min (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => min s t) g.mu := by
  refine (g.levy_integrable.const_mul (2 * (1 + t))).mono'
    ((by fun_prop : Continuous fun s => min s t).aestronglyMeasurable) ?_
  filter_upwards [levy_pos g] with s hs
  rw [Real.norm_of_nonneg (le_min hs.le ht.le), mul_div_assoc', le_div_iff₀ (by linarith)]
  rcases le_or_gt s t with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

private theorem rate_formula (g : BernsteinData) {t : ℝ} (ht : 0 < t) :
    t * bernsteinRate g t = g.a / 2 * t + g.b + ∫ s, min s t ∂g.mu := by
  rw [bernsteinRate, mul_add, mul_add, ← integral_const_mul]
  have h : ∀ s : ℝ, t * min (s / t) 1 = min s t := by
    intro s; rw [mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne']
  simp_rw [h, mul_div_cancel₀ _ ht.ne']
  ring

private theorem levy_sfinite (g : BernsteinData) : SFinite g.mu := by
  have : IsFiniteMeasure (g.mu.withDensity fun s => ENNReal.ofReal (min s 1)) :=
    isFiniteMeasure_withDensity_ofReal (levy_min g 1 one_pos).2
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (min s 1) := by fun_prop
  have hac : g.mu ≪ g.mu.withDensity (fun s => ENNReal.ofReal (min s 1)) := by
    refine withDensity_absolutelyContinuous' hm.aemeasurable ?_
    filter_upwards [levy_pos g] with s hs
    exact (ENNReal.ofReal_pos.mpr (lt_min hs one_pos)).ne'
  exact sFinite_of_absolutelyContinuous hac

private theorem norm_complexExp {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg hs hz

/-- A mixture, over jump sizes `s`, of Lebesgue measures on intervals `(a s,b s]`. -/
private def windowMix (μ : Measure ℝ) (a b : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.prod μ).restrict {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}).map
    (fun p => Real.toNNReal p.1)

private theorem windowMix_set_measurable {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)} :=
  (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (hb.comp measurable_snd))

private theorem windowMix_univ (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    windowMix μ a b univ = ∫⁻ s, ENNReal.ofReal (b s - a s) ∂μ := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.toNNReal p.1) := measurable_real_toNNReal.comp measurable_fst
  rw [windowMix, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply_symm (windowMix_set_measurable ha hb)]
  apply lintegral_congr
  intro s
  change volume (Ioc (a s) (b s)) = _
  exact Real.volume_Ioc

private theorem windowMix_finite (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ) :
    IsFiniteMeasure (windowMix μ a b) := by
  constructor
  rw [windowMix_univ μ a b ha hb]
  have H := (isFiniteMeasure_withDensity_ofReal hi.2).measure_univ_lt_top
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at H
  exact H

private theorem windowMix_mass (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ)
    (h : ∀ᵐ s ∂μ, a s ≤ b s) : (windowMix μ a b).real univ = ∫ s, (b s - a s) ∂μ := by
  rw [measureReal_def, windowMix_univ μ a b ha hb,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.mono fun s hs => sub_nonneg.mpr hs),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (h.mono fun s hs => sub_nonneg.mpr hs))]

private theorem windowMix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) μ)
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : ∀ s ≥ (0 : ℝ), ‖f s‖ ≤ C) :
    (∫ s : ℝ≥0, f (s : ℝ) ∂windowMix μ a b) = ∫ s, (∫ u in a s..b s, f u) ∂μ := by
  let J := {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}
  let φ : ℝ × ℝ → ℝ≥0 := fun p => Real.toNNReal p.1
  have hJ : MeasurableSet J := windowMix_set_measurable ha hb
  have hc : Continuous (fun s : ℝ≥0 => f (s : ℝ)) :=
    hf.comp_continuous NNReal.continuous_coe fun s => s.2
  have hφ : Continuous φ := continuous_real_toNNReal.comp continuous_fst
  have hfin : IsFiniteMeasure ((volume.prod μ).restrict J) := by
    have := windowMix_finite μ a b ha hb hi
    constructor
    have hw : windowMix μ a b univ = ((volume.prod μ).restrict J) univ := by
      rw [windowMix, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ]
    rw [← hw]
    exact measure_lt_top _ _
  have hI : Integrable (fun p => f (φ p : ℝ)) ((volume.prod μ).restrict J) :=
    Integrable.of_bound (hc.comp hφ).aestronglyMeasurable C (.of_forall fun p => hC _ (φ p).2)
  rw [windowMix, integral_map hφ.measurable.aemeasurable hc.aestronglyMeasurable, ← integral_indicator hJ,
    integral_prod_symm _ ((integrable_indicator_iff hJ).mpr hI)]
  refine integral_congr_ae (h.mono fun s hs => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc (a s) (b s)
  · have hmem : (u,s) ∈ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_mem hmem, indicator_of_mem hu]
    simp only [φ, Real.coe_toNNReal _ (hs.1.trans hu.1.le)]
  · have hmem : (u,s) ∉ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_notMem hmem, indicator_of_notMem hu]

private theorem windowMix_laplace (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s)
    (hi : Integrable (fun s => b s - a s) μ) {z : ℂ} (hz : 0 ≤ z.re) :
    complexLaplace (windowMix μ a b) z = ∫ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) ∂μ :=
  windowMix_integral μ a b ha hb h hi (exp_on_positive z) 1 (fun _ hs => norm_complexExp hz hs)

private theorem neg_window_length (g : BernsteinData) (t : ℝ) (_ht : 0 < t) :
    (fun s => s + t - max s t) =ᵐ[g.mu] (fun s => min s t) :=
  (levy_pos g).mono fun s _ => by linarith [min_add_max s t]

private def avgBernstein (g : BernsteinData) (t : ℝ) (ht : 0 < t) : RealKernel := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  let c := ENNReal.ofReal t⁻¹
  refine ⟨c • (atom g.b 0 + (ENNReal.ofReal g.a • window 0 t) + P),
    c • (atom g.b t.toNNReal + N), ⟨?_⟩, ⟨?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, measure_lt_top P _⟩)
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem avgBernstein_mass (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    (avgBernstein g t ht).pos.real univ + (avgBernstein g t ht).neg.real univ = 2 * bernsteinRate g t := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ min s t) := (levy_pos g).mono fun s hs => le_min hs.le ht.le
  have hn : (∀ᵐ s ∂g.mu, max s t ≤ s + t) := (levy_pos g).mono fun s hs => max_le (by linarith) (by linarith)
  have hP := windowMix_mass g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) (by simpa using levy_min g t ht) hp
  have hN := windowMix_mass g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) ((levy_min g t ht).congr (neg_window_length g t ht).symm) hn
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  simp only [avgBernstein, smul_mass _ _ (inv_nonneg.mpr ht.le)]
  change t⁻¹ * (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P).real univ +
    t⁻¹ * (atom g.b t.toNNReal + N).real univ = _
  rw [add_mass, add_mass, add_mass, atom_mass g.b_nonneg, atom_mass g.b_nonneg,
    smul_mass _ _ g.a_nonneg, window_mass ht.le, hP, hN, integral_congr_ae (neg_window_length g t ht)]
  simp only [sub_zero]
  apply (mul_left_cancel₀ ht.ne')
  rw [show t * (2 * bernsteinRate g t) = 2 * (t * bernsteinRate g t) by ring, rate_formula g ht]
  field_simp
  ring

private theorem windowMix_inner_integrable (g : BernsteinData) {z : ℂ} (hz : 0 ≤ z.re)
    (a b : ℝ → ℝ) (hm : Measurable a) (hn : Measurable b)
    (h : ∀ᵐ s ∂g.mu, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) g.mu) :
    Integrable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) g.mu := by
  have hcont : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) := by fun_prop
  have hmeas : Measurable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) := by
    have H : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, Complex.exp (-(u : ℂ) * z)) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun x y => hcont.intervalIntegrable x y) 0
    have he : ∀ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) =
        (∫ u in (0 : ℝ)..b s, Complex.exp (-(u : ℂ) * z)) -
        (∫ u in (0 : ℝ)..a s, Complex.exp (-(u : ℂ) * z)) := fun s =>
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _))
    simp_rw [he]
    exact (H.measurable.comp hn).sub (H.measurable.comp hm)
  refine hi.mono' hmeas.aestronglyMeasurable (h.mono fun s hs => ?_)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (a := a s) (b := b s) (C := 1)
    (fun u hu => norm_complexExp hz (by rw [uIoc_of_le hs.2] at hu; exact hs.1.trans hu.1.le))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2), one_mul] using hb

-- Compute the transform of the two window mixtures and the drift atoms.
private theorem avgBernstein_symbol (g : BernsteinData) (t : ℝ) (ht : 0 < t)
    (z : ℂ) (hz : 0 < z.re) : (avgBernstein g t ht).symbol z = cesaroSymbol t z * bernsteinValue g z := by
  have : SFinite g.mu := levy_sfinite g
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ min s t) := (levy_pos g).mono fun s hs =>
    ⟨le_rfl, le_min hs.le ht.le⟩
  have hn : (∀ᵐ s ∂g.mu, 0 ≤ max s t ∧ max s t ≤ s + t) := (levy_pos g).mono fun s hs =>
    ⟨le_max_of_le_right ht.le, max_le (by linarith) (by linarith)⟩
  have hiP : Integrable (fun s => min s t - 0) g.mu := by simpa using levy_min g t ht
  have hiN := (levy_min g t ht).congr (neg_window_length g t ht).symm
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop) hiP
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop) hiN
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hsA : (∫ s, complexExponential z s ∂(ENNReal.ofReal g.a • window 0 t)) =
      (g.a : ℂ) * (∫ u in (0 : ℝ)..t, Complex.exp (-(u : ℂ) * z)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal g.a_nonneg, Complex.real_smul]
    congr 1
    exact window_integral (exp_on_positive z) le_rfl ht.le
  have hP := windowMix_laplace g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) hp hiP hz.le
  have hN := windowMix_laplace g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) hn hiN hz.le
  have hDiff : (∫ s, ∫ u in (0 : ℝ)..min s t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) -
      (∫ s, ∫ u in max s t..s + t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) =
      ((1 - Complex.exp (-(t : ℂ) * z)) / z) * ∫ s, (1 - Complex.exp (-(s : ℂ) * z)) ∂g.mu := by
    rw [← integral_sub (windowMix_inner_integrable g hz.le _ _ measurable_const (by fun_prop) hp hiP)
      (windowMix_inner_integrable g hz.le _ _ (by fun_prop) (by fun_prop) hn hiN), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [exp_interval z hz0, exp_interval z hz0, Complex.ofReal_add]
    have hh : Complex.exp (-(↑s + ↑t) * z) = Complex.exp (-(s : ℂ) * z) * Complex.exp (-(t : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hh]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  change (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P))) -
    (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b t.toNNReal + N))) = _
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le), hsA]
  change t⁻¹ • (complexLaplace (atom g.b 0) z + _ + complexLaplace P z) -
    t⁻¹ • (complexLaplace (atom g.b t.toNNReal) z + complexLaplace N z) = _
  rw [atom_laplace g.b_nonneg, atom_laplace g.b_nonneg, hP, hN,
    exp_interval z hz0, cesaroSymbol, if_neg hz0, bernsteinValue]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, Real.coe_toNNReal _ ht.le, Complex.real_smul, Complex.ofReal_inv]
  have E (a b p n c : ℂ) : c * (a + p) - c * (b + n) = c * (a - b + (p - n)) := by ring
  rw [E, hDiff]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

private def resolventKernel : RealKernel := RealKernel.ofMeasure resolventMeasure

private theorem resolventKernel_symbol (z : ℂ) (hz : 0 < z.re) :
    resolventKernel.symbol z = (1 + z)⁻¹ := (ofMeasure_symbol _ _).trans (resolvent_laplace hz)

private theorem resolventKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    resolventKernel.eval T x = semigroupResolventOne T x := (ofMeasure_eval _ _ _).trans (resolvent_eval hT x)

private theorem generator_cesaro {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) {t : ℝ} (ht : 0 < t) :
    continuousCesaro T t y = t⁻¹ • (x - T t x) := by
  let C := RealKernel.ofMeasure (averageMeasure t)
  let E := endpointDifference t.toNNReal
  let R := resolventKernel
  have hC (z : ℂ) (hz : 0 < z.re) : C.symbol z = cesaroSymbol t z := by
    exact (ofMeasure_symbol _ _).trans (average_laplace ht (by rintro rfl; simp at hz))
  have hE (z : ℂ) : E.symbol z = 1 - Complex.exp (-(t : ℂ) * z) := by
    rw [endpoint_symbol, Real.coe_toNNReal _ ht.le]
  let F : RealKernel := ⟨ENNReal.ofReal t⁻¹ • E.pos, ENNReal.ofReal t⁻¹ • E.neg,
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩
  have hF (z : ℂ) : F.symbol z = (t:ℂ)⁻¹ * E.symbol z := by
    simp only [F, RealKernel.symbol, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
      Complex.real_smul, Complex.ofReal_inv, mul_sub]
  have hFe (w : X) : F.eval T w = t⁻¹ • (w - T t w) := by
    simp only [F, RealKernel.eval, measureEval, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
    rw [← smul_sub]
    congr 1
    change E.eval T w = _
    rw [endpoint_eval _ hT, Real.coe_toNNReal _ ht.le]
  have := C.finite_pos
  have := C.finite_neg
  have := F.finite_pos
  have := F.finite_neg
  let S : RealKernel := ⟨C.pos + F.pos, C.neg + F.neg, inferInstance, inferInstance⟩
  have hS (z : ℂ) (hz : 0 < z.re) : S.symbol z = C.symbol z + F.symbol z := by
    simp only [S, RealKernel.symbol, integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le)]
    ring
  have hSe (w : X) : S.eval T w = C.eval T w + F.eval T w := by
    simp only [S, RealKernel.eval, measureEval_add_measure _ _ hT]
    abel
  have hSC : ∀ z > (0 : ℝ), (S.mul R).value z = C.value z := by
    intro z hz
    have hz' : 0 < (z : ℂ).re := by simpa using hz
    apply Complex.ofReal_injective
    rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal, RealKernel.symbol_mul _ _ hz'.le,
      hS _ hz', hF, hC _ hz', hE, resolventKernel_symbol _ hz', cesaroSymbol]
    have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h1 : (1 + (z : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + z ≠ 0)
    rw [if_neg hz0]
    field_simp
  have h := (S.mul R).eval_eq_of_value_eq C hT hSC (x + y)
  rw [RealKernel.eval_mul _ _ hT, resolventKernel_eval hT, show semigroupResolventOne T (x + y) = x from hxy,
    hSe, hFe, RealKernel.eval_add C hT] at h
  have hxy' := (add_left_cancel h).symm
  change (RealKernel.ofMeasure (averageMeasure t)).eval T y = _ at hxy'
  rwa [ofMeasure_eval, average_eval hT ht] at hxy'

private theorem laplaceImage_finiteRep {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩

-- Multiply the graph equation by the bounded factor and cancel the chosen regularizer.
private theorem hpGraph_eval_eq {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (f : ℂ → ℂ) (B C : RealKernel) {x y : X} (hxy : (x,y) ∈ hpGraph T f)
    (hBC : ∀ z > (0 : ℝ), (B.value z : ℂ) = f (z : ℂ) * (C.value z : ℂ)) :
    B.eval T x = C.eval T y := by
  classical
  by_cases h : HPRegularizable T f
  · let e := Classical.choose h.2
    have he : HPRegularizer T f e := Classical.choose_spec h.2
    have hxy' : hpEval T (e * f) x = hpEval T e y := by
      rw [hpGraph, dif_pos h] at hxy
      exact hxy
    obtain ⟨er, ei, hev, hee⟩ := hpEval_kernels e (laplaceImage_finiteRep he.1) hT
    obtain ⟨fr, fi, hfv, hfe⟩ := hpEval_kernels (e*f) (laplaceImage_finiteRep he.2.1) hT
    apply he.2.2
    rw [hee, hee]
    have hr (z : ℝ) (hz : 0 < z) : (er.mul B).value z = (fr.mul C).value z := by
      rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).1, (hfv z hz).1]
      have H := congrArg Complex.re (congrArg (fun w => e (z:ℂ) * w) (hBC z hz))
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Pi.mul_apply] using
        (show (e (z:ℂ) * (B.value z : ℂ)).re = (((e*f) (z:ℂ)) * (C.value z : ℂ)).re by
          dsimp only [Pi.mul_apply] at H ⊢
          rwa [mul_assoc])
    have hi (z : ℝ) (hz : 0 < z) : (ei.mul B).value z = (fi.mul C).value z := by
      rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).2, (hfv z hz).2]
      have H : (e (z:ℂ) * (B.value z : ℂ)).im = (((e*f) (z:ℂ)) * (C.value z : ℂ)).im := by
        rw [Pi.mul_apply, mul_assoc, ← hBC z hz]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, add_zero] using H
    have h1 := (er.mul B).eval_eq_of_value_eq (fr.mul C) hT hr x
    have h2 := (ei.mul B).eval_eq_of_value_eq (fi.mul C) hT hi x
    simp_rw [RealKernel.eval_mul _ _ hT] at h1 h2
    rw [h1, h2, ← C.eval_comm fr hT, ← C.eval_comm fi hT, ← C.eval_smul, ← C.eval_add hT,
      ← hfe, hxy', hee, C.eval_add hT, C.eval_smul, C.eval_comm er hT, C.eval_comm ei hT]
  · rw [hpGraph, dif_neg h] at hxy
    exact (notMem_empty _ hxy).elim

private theorem avg_graph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ hpGraph T (bernsteinValue g)) {t : ℝ} (ht : 0 < t) :
    continuousCesaro T t y = (avgBernstein g t ht).eval T x := by
  have h := hpGraph_eval_eq hT (bernsteinValue g) (avgBernstein g t ht)
    (RealKernel.ofMeasure (averageMeasure t)) hxy (fun z hz => by
      have hz' : 0 < (z : ℂ).re := by simpa using hz
      rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal, avgBernstein_symbol _ _ _ _ hz',
        ofMeasure_symbol, average_laplace ht (by exact_mod_cast hz.ne'), mul_comm])
  rwa [ofMeasure_eval, average_eval hT ht, eq_comm] at h

private theorem avg_kernel_bound {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ‖(avgBernstein g t ht).eval T x‖ ≤ 2 * semigroupBound T * bernsteinRate g t * ‖x‖ := by
  have h := (avgBernstein g t ht).eval_bound hT x
  rw [avgBernstein_mass] at h
  convert h using 1
  ring

private def RealKernel.operator (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous ⟨⟨k.eval T, k.eval_add hT⟩, k.eval_smul T⟩
    ((k.pos.real univ + k.neg.real univ) * semigroupBound T)
    (fun x => by
      change ‖k.eval T x‖ ≤ _
      simpa only [mul_assoc] using k.eval_bound hT x)

private theorem RealKernel.operator_apply (k : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : k.operator hT x = k.eval T x := rfl

open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain)
set_option maxHeartbeats 900000

private def shift {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (z : ℂ) : X →L[ℂ] X :=
  (1 + z) • resolventKernel.operator hT - ContinuousLinearMap.id ℂ X

private theorem shiftEq {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (z : ℂ) (x : X) :
    shift hT z x = (1+z) • semigroupResolventOne T x - x := by
  simp [shift,RealKernel.operator_apply,resolventKernel_eval hT]

private theorem shiftComm {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    T t (shift hT z x) = shift hT z (T t x) := by
  rw [shiftEq,shiftEq,map_sub,map_smul]
  congr 2
  rw [← resolvent_eval hT,← resolvent_eval hT,measureEval,measureEval,
    ← (T t).integral_comp_comm (orbit_int _ hT x)]
  exact integral_congr_ae (.of_forall fun s =>
    (time_add hT ht s.2 x).symm.trans ((congrArg (fun r => T r x) (add_comm t (s:ℝ))).trans
      (time_add hT s.2 ht x)))

private theorem shiftBad {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {z : ℂ}
    (hz : z ∉ banachResolventSet (negativeGenerator T)) : ¬Function.Bijective (shift hT z) := by
  rintro ⟨hi,hs⟩
  let e := ContinuousLinearEquiv.ofBijective (shift hT z)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  apply hz
  refine ⟨(resolventKernel.operator hT).comp e.symm.toContinuousLinearMap,?_⟩
  ext ⟨x,y⟩
  change (y,x) ∈ banachResolventShift (negativeGenerator T) z ↔
    y = resolventKernel.operator hT (e.symm x)
  rw [RealKernel.operator_apply,resolventKernel_eval hT]
  constructor
  · rintro ⟨a,b,⟨p,hp,ha⟩,⟨q,hq,hb⟩,hc⟩
    change p = y at hp
    change a = z • p at ha
    change b = (-1:ℂ) • q at hb
    change x = a + b at hc
    change semigroupResolventOne T (y+q) = y at hq
    have hx : e (y+q) = x := by
      change shift hT z _ = _
      rw [shiftEq,hq,hc,ha,hb,hp,add_smul,one_smul,neg_one_smul]
      abel
    rw [← hx,e.symm_apply_apply,hq]
  · intro hy
    let w := e.symm x
    have hw : shift hT z w = x := e.apply_symm_apply _
    rw [shiftEq,← hy] at hw
    refine ⟨z • y,(-1:ℂ) • (w-y),⟨y,rfl,rfl⟩,⟨w-y,?_,rfl⟩,?_⟩
    · change semigroupResolventOne T (y+(w-y)) = y
      rw [add_sub_cancel,hy]
    · change x = z • y + (-1:ℂ) • (w-y)
      rw [← hw,add_smul,one_smul,neg_one_smul]
      abel

private theorem tests {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {z : ℂ}
    (hz : z ∉ banachResolventSet (negativeGenerator T)) (n : ℕ) :
    ∃ (x : X) (l : X →L[ℂ] ℂ), l x = 1 ∧ ‖l‖ * ‖x‖ ≤ 2 ∧
      ∀ s : ℝ, 0 ≤ s → ‖l (T s (shift hT z x))‖ ≤ semigroupBound T / (n+1:ℝ) := by
  let L := shift hT z
  let N : ℝ := n+1
  have hn : 0 < N := by unfold N; positivity
  have hm := semigroup_nonneg hT
  by_cases h : ∀ x, ‖x‖ ≤ N * ‖L x‖
  · have hl := L.antilipschitz_of_bound (K := ⟨N, hn.le⟩) h
    have hc := hl.isClosed_range L.uniformContinuous
    have hns : ¬Function.Surjective L := fun he => shiftBad hT hz ⟨hl.injective,he⟩
    unfold Function.Surjective at hns
    push Not at hns
    obtain ⟨v,hv⟩ := hns
    let U := LinearMap.range L.toLinearMap
    haveI : IsClosed (U : Set X) := hc
    have hv' : U.mkQL v ≠ 0 := fun H => by
      obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero U).mp H
      exact hv x hx
    obtain ⟨g,hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv'
    let f := g.comp U.mkQL
    have hf : 0 < ‖f‖ := norm_pos_iff.mpr (fun he => by
      have : f v = 1 := hg
      simp [he] at this)
    have hex : ∃ x, ‖f‖ * ‖x‖ < 2 * ‖f x‖ := by
      by_contra! H
      have := f.opNorm_le_bound (show 0 ≤ ‖f‖/2 by positivity) (fun x => by linarith [H x])
      linarith
    obtain ⟨x,hx⟩ := hex
    have hp : 0 < ‖f x‖ := by nlinarith [mul_nonneg hf.le (norm_nonneg x)]
    refine ⟨x,(f x)⁻¹ • f,by simp [norm_pos_iff.mp hp],?_,?_⟩
    · rw [norm_smul,norm_inv,mul_assoc,inv_mul_le_iff₀ hp]
      linarith
    · intro s hs
      have he : U.mkQL (L (T s x)) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ⟨_,rfl⟩
      rw [shiftComm hT z hs]
      change ‖(f x)⁻¹ • g (U.mkQL (L (T s x)))‖ ≤ _
      rw [he,map_zero,smul_zero,norm_zero]
      positivity
  · push Not at h
    obtain ⟨x,hx⟩ := h
    have hp : 0 < ‖x‖ := (mul_nonneg hn.le (norm_nonneg _)).trans_lt hx
    obtain ⟨g,hg,he⟩ := exists_dual_vector ℂ x hp.ne'
    refine ⟨x,(‖x‖:ℂ)⁻¹ • g,?_,?_,?_⟩
    · simp [he,hp.ne']
    · rw [norm_smul,norm_inv,Complex.norm_of_nonneg hp.le,hg,mul_one,inv_mul_cancel₀ hp.ne']
      norm_num
    · intro s hs
      rw [ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_of_nonneg hp.le]
      apply (mul_le_mul_of_nonneg_left (g.le_opNorm _) (inv_nonneg.mpr hp.le)).trans
      rw [hg,one_mul]
      apply (mul_le_mul_of_nonneg_left (orbit_norm hT hs _) (inv_nonneg.mpr hp.le)).trans
      rw [inv_mul_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hn]
      change semigroupBound T * ‖L x‖ * N ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hx.le hm]

private theorem genPair {T : ℝ → X →L[ℂ] X} (x : X) :
    (semigroupResolventOne T x,x - semigroupResolventOne T x) ∈ negativeGenerator T := by
  change semigroupResolventOne T (_ + _) = _
  simp

private theorem derivOrbit {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X)
    (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => T t (semigroupResolventOne T x))
      (-(T s (x - semigroupResolventOne T x))) s := by
  let v := semigroupResolventOne T x
  have hc : ContinuousOn (fun t => T t (x-v)) (Ici 0) := hT.2 _
  have hcs := hc.continuousAt (Ici_mem_nhds hs)
  have hmm : StronglyMeasurableAtFilter (fun t => T t (x-v)) (𝓝 s) volume :=
    ⟨Ici 0,Ici_mem_nhds hs,hc.aestronglyMeasurable measurableSet_Ici⟩
  have H := intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hs.le (hc.mono Icc_subset_Ici_self)) hmm hcs
  apply (H.const_sub v).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have h := generator_cesaro hT (genPair (T := T) x) ht
  rw [continuousCesaro,← Complex.ofReal_inv,Complex.coe_smul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt ht)] at h
  have e := smul_right_injective X (inv_ne_zero (show t ≠ 0 from ne_of_gt ht)) h
  change T t v = v - ∫ u in (0:ℝ)..t, T u (x-v)
  rw [show (∫ u in (0:ℝ)..t, T u (x-v)) = v - T t v from e,sub_sub_cancel]

private theorem scalarEvolution {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (z : ℂ)
    (x : X) (l : X →L[ℂ] ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..s, Complex.exp (z*u) * l (T u (shift hT z x))) =
      Complex.exp (z*s) * l (T s (semigroupResolventOne T x)) - l (semigroupResolventOne T x) := by
  have hc (v : X) : ContinuousOn (fun u : ℝ => Complex.exp (z*u) * l (T u v)) (Icc 0 s) :=
    (by fun_prop : Continuous (fun u : ℝ => Complex.exp (z*u))).continuousOn.mul
      (l.continuous.comp_continuousOn ((hT.2 v).mono Icc_subset_Ici_self))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs (hc (semigroupResolventOne T x))
    (f' := fun u => Complex.exp (z*u) * l (T u (shift hT z x))) (fun u hu => by
      have h₁ := ((Complex.ofRealCLM.hasDerivAt.const_mul z).cexp (x := u))
      have h₂ := (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (derivOrbit hT x u hu.1)
      apply (h₁.mul h₂).congr_deriv
      simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,
        show ∀ v, l.restrictScalars ℝ v = l v from fun _ => rfl,
        Function.comp_apply,shiftEq,map_sub,map_neg,map_smul,smul_eq_mul]
      ring) (ContinuousOn.intervalIntegrable_of_Icc hs (hc _))
  simpa [time_zero hT] using h

private theorem spectralTests {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {z : ℂ}
    (hz : z ∉ banachResolventSet (negativeGenerator T)) :
    ∃ (x : ℕ → X) (l : ℕ → X →L[ℂ] ℂ), (∀ n, ‖l n‖ * ‖x n‖ ≤ 2) ∧
    ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => l n (T s (x n))) atTop (𝓝 (Complex.exp (-(s:ℂ)*z))) := by
  choose x l h hnorm hb using tests hT hz
  refine ⟨x,l,hnorm,?_⟩
  intro s hs
  let r (t : ℝ) (n : ℕ) := l n (T t (shift hT z (x n)))
  have hzero : Tendsto (fun n : ℕ => semigroupBound T / (n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hr (u : ℝ) (hu : 0 ≤ u) : Tendsto (r u) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n u hu) hzero)
  let J (n : ℕ) := ∫ u in (0:ℝ)..s, Complex.exp (z*u) * r u n
  have hj : Tendsto J atTop (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => ‖Complex.exp (z*u)‖) := by fun_prop
    obtain ⟨M,hM⟩ := (show IsCompact (Icc (0:ℝ) s) from isCompact_Icc).bddAbove_image hc.continuousOn
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n : ℕ => M * (semigroupBound T / (n+1:ℝ)) * |s-0|)
    · intro n
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le hs] at hu
      rw [norm_mul]
      exact mul_le_mul (hM ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩) (hb n u hu.1.le)
        (norm_nonneg _) ((norm_nonneg _).trans (hM ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩))
    · simpa using (hzero.const_mul M).mul_const |s-0|
  have H := (((hj.const_mul (1+z)).add (hr 0 le_rfl)).add
    (tendsto_const_nhds (x := (1:ℂ)))).sub ((hr s hs).const_mul (Complex.exp (z*s)))
  have H' := H.const_mul (Complex.exp (-(s:ℂ)*z))
  simp only [mul_zero,add_zero,zero_add,sub_zero,mul_one] at H'
  apply H'.congr'
  refine Eventually.of_forall fun n => ?_
  have hh : J n = _ := scalarEvolution hT z (x n) (l n) s hs
  dsimp only
  rw [hh]
  simp only [r,time_zero hT,shiftEq,map_sub,map_smul,smul_eq_mul,h]
  have hc : Complex.exp (-(s:ℂ)*z) * Complex.exp (z*s) = 1 := by
    rw [← Complex.exp_add,show -(s:ℂ)*z + z*s = 0 by ring,Complex.exp_zero]
  linear_combination (l n (T s (x n))) * hc
private theorem closedRes {z : ℂ} (hz : 0 ≤ z.re) :
    complexLaplace resolventMeasure z = (1 + z)⁻¹ := by
  rw [complexLaplace, show (complexExponential z) = fun s : ℝ≥0 => Complex.exp (-((s : ℝ) : ℂ) * z) from rfl,
    resolvent_integral (exp_on_positive z)]
  have he (s : ℝ) : Real.exp (-s) • Complex.exp (-(s : ℂ) * z) = Complex.exp (-(1 + z) * (s : ℂ)) := by
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]; congr 1; ring
  simp_rw [he]
  have hZ : (1 + z).re > 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi (a := -(1 + z)) (c := 0) (by simp; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private theorem closedAvg (g : BernsteinData) (t : ℝ) (ht : 0 < t)
    (z : ℂ) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) : (avgBernstein g t ht).symbol z = cesaroSymbol t z * bernsteinValue g z := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ min s t) := (levy_pos g).mono fun s hs =>
    ⟨le_rfl, le_min hs.le ht.le⟩
  have hn : (∀ᵐ s ∂g.mu, 0 ≤ max s t ∧ max s t ≤ s + t) := (levy_pos g).mono fun s hs =>
    ⟨le_max_of_le_right ht.le, max_le (by linarith) (by linarith)⟩
  have hiP : Integrable (fun s => min s t - 0) g.mu := by simpa using levy_min g t ht
  have hiN := (levy_min g t ht).congr (neg_window_length g t ht).symm
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop) hiP
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop) hiN
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hsA : (∫ s, complexExponential z s ∂(ENNReal.ofReal g.a • window 0 t)) =
      (g.a : ℂ) * (∫ u in (0 : ℝ)..t, Complex.exp (-(u : ℂ) * z)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal g.a_nonneg, Complex.real_smul]
    congr 1
    exact window_integral (exp_on_positive z) le_rfl ht.le
  have hP := windowMix_laplace g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) hp hiP hz
  have hN := windowMix_laplace g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) hn hiN hz
  have hDiff : (∫ s, ∫ u in (0 : ℝ)..min s t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) -
      (∫ s, ∫ u in max s t..s + t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) =
      ((1 - Complex.exp (-(t : ℂ) * z)) / z) * ∫ s, (1 - Complex.exp (-(s : ℂ) * z)) ∂g.mu := by
    rw [← integral_sub (windowMix_inner_integrable g hz _ _ measurable_const (by fun_prop) hp hiP)
      (windowMix_inner_integrable g hz _ _ (by fun_prop) (by fun_prop) hn hiN), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [exp_interval z hz0, exp_interval z hz0, Complex.ofReal_add]
    have hh : Complex.exp (-(↑s + ↑t) * z) = Complex.exp (-(s : ℂ) * z) * Complex.exp (-(t : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hh]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  change (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P))) -
    (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b t.toNNReal + N))) = _
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    integral_add_measure (complexExp_int _ hz) (complexExp_int _ hz),
    integral_add_measure (complexExp_int _ hz) (complexExp_int _ hz),
    integral_add_measure (complexExp_int _ hz) (complexExp_int _ hz), hsA]
  change t⁻¹ • (complexLaplace (atom g.b 0) z + _ + complexLaplace P z) -
    t⁻¹ • (complexLaplace (atom g.b t.toNNReal) z + complexLaplace N z) = _
  rw [atom_laplace g.b_nonneg, atom_laplace g.b_nonneg, hP, hN,
    exp_interval z hz0, cesaroSymbol, if_neg hz0, bernsteinValue]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, Real.coe_toNNReal _ ht.le, Complex.real_smul, Complex.ofReal_inv]
  have E (a b p n c : ℂ) : c * (a + p) - c * (b + n) = c * (a - b + (p - n)) := by ring
  rw [E, hDiff]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring


private def Tested (T : ℝ → X →L[ℂ] X) (z : ℂ) : Prop :=
  ∃ (x : ℕ → X) (l : ℕ → X →L[ℂ] ℂ), (∀ n, ‖l n‖ * ‖x n‖ ≤ 2) ∧
    ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => l n (T s (x n))) atTop (𝓝 (Complex.exp (-(s:ℂ)*z)))

private theorem testRe {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {z : ℂ}
    (hz : Tested T z) : 0 ≤ z.re := by
  obtain ⟨x,l,h,hlim⟩ := hz
  by_contra! he
  have hm := semigroup_nonneg hT
  let s := (2*semigroupBound T + 1) / (-z.re)
  have hneg : 0 < -z.re := neg_pos.mpr he
  have hs : 0 < s := by unfold s; positivity
  have H : ‖Complex.exp (-(s:ℂ)*z)‖ ≤ 2*semigroupBound T := by
    apply le_of_tendsto (hlim s hs.le).norm
    refine Eventually.of_forall fun n => ((l n).le_opNorm _).trans ?_
    apply (mul_le_mul_of_nonneg_left (orbit_norm hT hs.le _) (norm_nonneg (l n))).trans
    rw [mul_left_comm, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (h n) hm
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,neg_mul,← mul_neg] at H
  have he' : s * -z.re = 2*semigroupBound T + 1 := div_mul_cancel₀ _ (by positivity)
  rw [he'] at H
  linarith [Real.add_one_le_exp (2*semigroupBound T+1)]

private theorem kernelTest {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {z : ℂ}
    (hz : Tested T z) (k : RealKernel) :
    ‖k.symbol z‖ ≤ 2 * ‖k.operator hT‖ := by
  obtain ⟨x,l,h,hlim⟩ := hz
  have hs (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
      Tendsto (fun n => l n (measureEval μ T (x n))) atTop (𝓝 (complexLaplace μ z)) := by
    simp only [measureEval,← ContinuousLinearMap.integral_comp_comm _ (orbit_int _ hT _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * semigroupBound T) ?_ ?_
      (integrable_const _) (.of_forall fun s => hlim s s.2)
    · exact Eventually.of_forall fun n => ((l n).continuous.comp
        (orbit_continuous hT (x n))).aestronglyMeasurable
    · refine Eventually.of_forall fun n => .of_forall fun s => ((l n).le_opNorm _).trans ?_
      apply (mul_le_mul_of_nonneg_left (orbit_norm hT s.2 _) (norm_nonneg (l n))).trans
      rw [mul_left_comm,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (h n) (semigroup_nonneg hT)
  apply le_of_tendsto ((hs k.pos).sub (hs k.neg)).norm
  refine Eventually.of_forall fun n => ?_
  rw [← map_sub]
  change ‖l n (k.operator hT (x n))‖ ≤ _
  apply ((l n).le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left ((k.operator hT).le_opNorm _) (norm_nonneg _)).trans
  rw [mul_left_comm,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

private theorem cesaroLower {t : ℝ} (ht : 0 < t) {z : ℂ} (he : t * ‖z‖ = 1/2) :
    1/2 ≤ ‖cesaroSymbol t z‖ := by
  have hz : z ≠ 0 := fun h => by simp [h] at he
  have hw : ‖-(t:ℂ)*z‖ = 1/2 := by rw [norm_mul,norm_neg,Complex.norm_of_nonneg ht.le,he]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -(t:ℂ)*z) (by linarith)
  have ha := norm_le_norm_sub_add (-(t:ℂ)*z) (Complex.exp (-(t:ℂ)*z)-1)
  rw [norm_sub_rev (-(t:ℂ)*z),hw] at ha
  rw [hw] at h
  rw [cesaroSymbol,if_neg hz,norm_div,norm_mul,Complex.norm_of_nonneg ht.le,he,
    norm_sub_rev,le_div_iff₀ (by norm_num : (0:ℝ)<1/2)]
  linarith

private theorem uniformBound {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (hn : ¬SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g)) :
    ∃ e C, VanishingFactor e ∧ 0 < C ∧ ∀ t : ℝ, ∀ ht : 0 < t, 1 ≤ t →
      0 < bernsteinRate g t →
      ‖((avgBernstein g t ht).mul resolventKernel).operator hT‖ ≤ C * (e t * bernsteinRate g t) := by
  unfold SharpRate at hn
  push Not at hn
  obtain ⟨e,he,h⟩ := hn
  let I := {t : ℝ // 1 ≤ t ∧ 0 < bernsteinRate g t}
  have hp (i : I) : 0 < i.val := zero_lt_one.trans_le i.2.1
  let B (i : I) := ((avgBernstein g i.val (hp i)).mul resolventKernel).operator hT
  let a (i : I) := e i.val * bernsteinRate g i.val
  have ha (i : I) : 0 < a i := mul_pos (he.1 _ (hp i)) i.2.2
  let F (i : I) := ((a i:ℂ)⁻¹) • B i
  have H : ∀ x : X, ∃ C, ∀ i : I, ‖F i x‖ ≤ C := by
    intro x
    obtain ⟨y,hy⟩ := (bernstein_hp T hT g).2.1 (show semigroupResolventOne T x ∈
      graphDomain (negativeGenerator T) from ⟨_,genPair x⟩)
    obtain ⟨C,hC⟩ := h y ⟨_,hy⟩
    refine ⟨C,fun i => ?_⟩
    have hb : B i x = continuousCesaro T i.val y := by
      unfold B
      rw [RealKernel.operator_apply,RealKernel.eval_mul _ _ hT,resolventKernel_eval hT,avg_graph hT g hy (hp i)]
    simp only [F,smul_apply,norm_smul,norm_inv,Complex.norm_of_nonneg (ha i).le,hb]
    rw [inv_mul_eq_div]
    exact hC i.val i.2.1
  obtain ⟨C,hC⟩ := banach_steinhaus H
  refine ⟨e,max 1 C,he,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro t ht h1 h2
  let i : I := ⟨t,h1,h2⟩
  have H' := (hC i).trans (le_max_right 1 C)
  unfold F at H'
  rw [norm_smul,norm_inv,Complex.norm_of_nonneg (ha i).le,
    inv_mul_le_iff₀ (ha i),mul_comm] at H'
  exact H'

private theorem forceSharp {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (hr : Tendsto (fun t => t * bernsteinRate g t) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < δ ∧ Tested T z ∧
      ∀ t : ℝ, 0 < t → t * ‖z‖ = 1/2 → c * bernsteinRate g t ≤ ‖bernsteinValue g z‖) :
    SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g) := by
  by_contra hn
  obtain ⟨e,C,he,hC,hB⟩ := uniformBound hT g hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((hr.eventually_gt_atTop 0).and (he.2.2.eventually (gt_mem_nhds
      (show 0 < c/(8*C) by positivity)))))
  have hp : 0 < max 1 N := by positivity
  obtain ⟨z,hz,hd,htest,hg⟩ := h (1/2 / max 1 N) (by positivity)
  have hre := testRe hT htest
  let t := 1/2 / ‖z‖
  have hx := norm_pos_iff.mpr hz
  have ht : 0 < t := by unfold t; positivity
  have heq : t * ‖z‖ = 1/2 := div_mul_cancel₀ _ hx.ne'
  have ht' : max 1 N ≤ t := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact ((lt_div_iff₀ hp).mp hd).le)
  obtain ⟨h1,h2,h3⟩ := hN t ((le_max_right _ _).trans ht')
  have hrt : 0 < bernsteinRate g t := pos_of_mul_pos_right h2 ht.le
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 8*C)).mp h3
  have hk := (kernelTest hT htest ((avgBernstein g t ht).mul resolventKernel)).trans
    (mul_le_mul_of_nonneg_left (hB t ht h1 hrt) zero_le_two)
  have hb : ‖1 + z‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; nlinarith)
  have ho : 1 + z ≠ 0 := by intro e; have := congrArg Complex.re e; simp at this; linarith
  have hR : resolventKernel.symbol z = (1+z)⁻¹ :=
    (ofMeasure_symbol _ _).trans (closedRes hre)
  rw [RealKernel.symbol_mul _ _ hre, closedAvg _ _ _ z hre hz,hR,norm_mul,norm_inv,
    ← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr ho),norm_mul] at hk
  have hl := mul_le_mul (cesaroLower ht heq) (hg t ht heq)
    (mul_nonneg hc.le hrt.le) (norm_nonneg _)
  have he0 := he.1 t ht
  have hu := hk.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  linarith [hl.trans hu,mul_lt_mul_of_pos_right hsmall hrt]
private theorem minRate (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => min (s/t) 1) g.mu := by
  convert (levy_min g t ht).div_const t using 1
  ext s
  rw [← min_div_div_right ht.le,div_self ht.ne']

private theorem rateLimits (g : BernsteinData) :
    Tendsto (bernsteinRate g) atTop (𝓝 (g.a/2)) ∧
    Tendsto (fun t => t * bernsteinRate g t) (𝓝[>] 0) (𝓝 g.b) := by
  have h1 : Tendsto (fun t => ∫ s, min (s/t) 1 ∂g.mu) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := g.mu)
      (F := fun t s : ℝ => min (s/t) 1) (f := fun _ => 0) (l := atTop)
      (fun s => min s 1) (Eventually.of_forall fun t => by fun_prop) (by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        filter_upwards [levy_pos g] with s hs
        rw [Real.norm_of_nonneg (le_min (div_nonneg hs.le (by linarith)) zero_le_one)]
        exact min_le_min (div_le_self hs.le ht) le_rfl) (levy_min g 1 one_pos)
      (.of_forall fun s => by
        have he : Tendsto (fun t : ℝ => s/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        simpa using he.min (tendsto_const_nhds (x := (1:ℝ))))
    simpa using h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => ∫ s, min s t ∂g.mu) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := g.mu)
      (F := fun t s : ℝ => min s t) (f := fun _ => 0) (l := 𝓝[>] 0)
      (fun s => min s 1) (Eventually.of_forall fun t => by fun_prop) (by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht'
        filter_upwards [levy_pos g] with s hs
        rw [Real.norm_of_nonneg (le_min hs.le ht'.1.le)]
        exact min_le_min le_rfl ht'.2.le) (levy_min g 1 one_pos) (by
          filter_upwards [levy_pos g] with s hs
          simpa [min_eq_right hs.le] using (tendsto_const_nhds (x := s)).min ht)
    simpa using h
  constructor
  · simpa [bernsteinRate] using! ((tendsto_const_nhds (x := g.a/2)).add
      ((tendsto_const_nhds (x := g.b)).div_atTop tendsto_id)).add h1
  · have H := (((tendsto_const_nhds (x := g.a/2)).mul ht).add (tendsto_const_nhds (x := g.b))).add h2
    simp only [mul_zero,zero_add,add_zero] at H
    exact H.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht'; exact (rate_formula g ht').symm)

private lemma levyMajorant (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re)
    (M : ℝ) (hM : ‖w‖ ≤ M) :
    ‖1 - Complex.exp (-(s : ℂ) * w)‖ ≤ (2 * M + 2) * (s / (1+s)) := by
  let v := -(s : ℂ) * w
  have hv : v.re ≤ 0 := by simp [v]; exact mul_nonneg hs.le hw
  have h2 : ‖1 - Complex.exp v‖ ≤ 2 := by
    have he : ‖Complex.exp v‖ ≤ 1 := by rwa [Complex.norm_exp, Real.exp_le_one_iff]
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  have hl : ‖1 - Complex.exp v‖ ≤ 2 * ‖v‖ := by
    rcases le_total ‖v‖ 1 with h|h
    · rw [norm_sub_rev]
      exact Complex.norm_exp_sub_one_le h
    · linarith
  have he : ‖v‖ = s * ‖w‖ := by unfold v; rw [ norm_mul, norm_neg, Complex.norm_of_nonneg hs.le]
  rw [he] at hl
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  change ‖1 - Complex.exp v‖ * (1+s) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h2 hs.le,
    mul_le_mul_of_nonneg_left hM hs.le]


private lemma limitValue (g : BernsteinData) (w : ℝ → ℂ) (z : ℂ)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 z)) (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (w t).re) :
    Tendsto (fun t => bernsteinValue g (w t)) (𝓝[>] 0) (𝓝 (bernsteinValue g z)) := by
  unfold bernsteinValue
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul hw)).add ?_
  let M := ‖z‖ + 1
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w t‖ < M :=
    hw.norm.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  have hs : ∀ᵐ s ∂g.mu, 0 < s := by
    rw [ae_iff, show {s : ℝ | ¬ 0 < s} = Iic 0 by ext; simp]
    exact g.support_positive
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => (2*M+2) * (s / (1+s))) ?_ ?_
    (g.levy_integrable.const_mul (2*M+2)) ?_
  · exact Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * w t)).aestronglyMeasurable
  · filter_upwards [hm, hp] with t ht hpt
    filter_upwards [hs] with s h
    exact levyMajorant s h (w t) hpt M ht.le
  · exact Eventually.of_forall fun s =>
      (show Continuous fun a : ℂ => 1 - Complex.exp (-(s : ℂ) * a) by fun_prop).continuousAt.tendsto.comp hw


open QAlgorithms.Papers.Independent.Renew46.P11 (Bernstein LaplaceImage)
open scoped ContDiff
set_option maxHeartbeats 1000000
private def gam (a : ℝ) := Real.Gamma (1+max 0 a)
private theorem gamPos (a : ℝ) : 0 < gam a :=
  Real.Gamma_pos_of_pos (by have := le_max_left (0:ℝ) a; linarith)
private theorem gamCont : Continuous gam := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (Real.differentiableAt_Gamma (s := 1+max 0 a) (fun n => by
    have := le_max_left (0:ℝ) a; have := Nat.cast_nonneg (α := ℝ) n; linarith)).continuousAt.comp (f := fun a : ℝ => 1+max 0 a)
    (show Continuous (fun a : ℝ => 1+max 0 a) by fun_prop).continuousAt

private def ff : ℕ → ℝ → ℝ
  | 0 => fun a => (gam a)⁻¹
  | n+1 => fun a => ff n a * (a - n)
private def powerD (n : ℕ) (t a : ℝ) := ff n a * t ^ (a - n)
private def mixF (μ : Measure ℝ) (t : ℝ) := ∫ a, powerD 0 t a ∂μ
private def mixR (μ : Measure ℝ) (t : ℝ) := mixF μ t / t
private theorem ffCont (n : ℕ) : Continuous (ff n) := by
  induction n with
  | zero => exact gamCont.inv₀ fun x => (gamPos x).ne'
  | succ n ih => exact ih.mul (continuous_id.sub continuous_const)

private theorem powSign (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    0 ≤ (-1:ℝ)^n * ff (n+1) a := by
  induction n with
  | zero => simp [ff]; exact mul_nonneg (inv_nonneg.mpr (gamPos _).le) ha.1.le
  | succ n ih =>
    rw [pow_succ,ff,show (-1:ℝ)^n * -1 * (ff (n+1) a * (a-↑(n+1))) =
      (-1:ℝ)^n * ff (n+1) a * (↑(n+1)-a) by ring]
    exact mul_nonneg ih (by push_cast; linarith [ha.2,Nat.cast_nonneg (α := ℝ) n])

private theorem pCont (n : ℕ) {t : ℝ} (ht : 0 < t) : Continuous (powerD n t) := by
  exact (ffCont n).mul (continuous_const.rpow (continuous_id.sub continuous_const) (fun _ => .inl ht.ne'))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
private theorem pInt (hμ : ∀ᵐ a ∂μ, a ∈ Ioo (0:ℝ) 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (powerD n t) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((pCont n ht).continuousOn (s := Icc 0 1))
  exact Integrable.of_bound (pCont n ht).aestronglyMeasurable C
    (hμ.mono fun a ha => hC a (Ioo_subset_Icc_self ha))

private theorem pDer (hμ : ∀ᵐ a ∂μ, a ∈ Ioo (0:ℝ) 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ∫ a, powerD n t a ∂μ) (∫ a, powerD (n+1) t a ∂μ) t := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => powerD (n+1) p.1 p.2)
      (Icc (t/2) (t+1) ×ˢ Icc (0:ℝ) 1) :=
    ((ffCont _).comp continuous_snd).continuousOn.mul
      (continuous_fst.continuousOn.rpow (continuous_snd.sub continuous_const).continuousOn
        (fun p hp => Or.inl ((half_pos ht).trans_le hp.1.1).ne'))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := powerD n)
    (F' := powerD (n+1)) (μ := μ) (bound := fun _ => C)
    (Icc_mem_nhds (half_lt_self ht) (by linarith : t < t+1))
    ?_ (pInt hμ n ht) (pCont _ ht).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (pCont _ hx).aestronglyMeasurable
  · exact hμ.mono fun a ha x hx => hC (x,a) ⟨hx,Ioo_subset_Icc_self ha⟩
  · refine .of_forall fun a x hx => ?_
    have h := (Real.hasDerivAt_rpow_const (p := a-n) (.inl ((half_pos ht).trans_le hx.1).ne')).const_mul (ff n a)
    simpa only [powerD,ff,Nat.cast_succ,← sub_sub,mul_assoc] using h

private theorem mixB (hμ : ∀ᵐ a ∂μ, a ∈ Ioo (0:ℝ) 1) :
    Bernstein (fun t => t * mixR μ t) := by
  let F := fun t => t * mixR μ t
  have he (t : ℝ) (ht : 0 < t) : F t = mixF μ t := mul_div_cancel₀ _ ht.ne'
  have hh (f : ℝ → ℝ) (m : ℕ) (h : ∀ t, 0 < t → f t = ∫ a, powerD m t a ∂μ) :
      (∀ (n : ℕ) (t : ℝ), 0 < t → iteratedDeriv n f t = ∫ a, powerD (m+n) t a ∂μ) ∧
      ContDiffOn ℝ ∞ f (Ioi 0) := by
    have hi (n : ℕ) (t : ℝ) (ht : 0 < t) : iteratedDeriv n f t = ∫ a, powerD (m+n) t a ∂μ := by
      induction n generalizing t with
      | zero => simpa using h t ht
      | succ n ih =>
        rw [iteratedDeriv_succ,← Nat.add_assoc,← (pDer hμ (m+n) ht).deriv]
        exact Filter.EventuallyEq.deriv_eq (by filter_upwards [Ioi_mem_nhds ht] with y hy; exact ih y hy)
    have hd (n : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin n f (Ioi 0)) (Ioi 0) := by
      apply DifferentiableOn.congr (f := fun x => ∫ a, powerD (m+n) x a ∂μ)
        (fun t ht => (pDer hμ _ ht).differentiableAt.differentiableWithinAt)
      exact fun t ht => (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).trans (hi n t ht)
    exact ⟨hi,(contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun n _ => (hd n).continuousOn,fun n _ => hd n⟩⟩
  have h := hh F 0 he
  have hd := hh (deriv F) 1 (by intro t ht; simpa using h.1 1 t ht)
  refine ⟨h.2,?_,hd.2,?_⟩
  · intro t ht
    change 0 ≤ F t
    rw [he _ ht]
    exact integral_nonneg fun a => mul_nonneg (inv_nonneg.mpr (gamPos a).le) (Real.rpow_nonneg ht.le _)
  · intro n t ht
    rw [hd.1 n t ht,Nat.add_comm,← integral_const_mul]
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with a ha
    rw [powerD,← mul_assoc]
    exact mul_nonneg (powSign n ha) (Real.rpow_nonneg ht.le _)

private theorem mixLap {x : ℝ} (hx : 0 < x) (hμ : ∀ᵐ a ∂μ, a ∈ Ioo (0:ℝ) 1) :
    x^2 * (∫ t in Ioi (0:ℝ), Real.exp (-t*x) * mixF μ t) =
       ∫ a, x ^ (1-a) ∂μ := by
  let K := fun a t : ℝ => Real.exp (-t*x) * powerD 0 t a
  have e (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
      (∫ t in Ioi (0:ℝ), K a t) = (1/x)^(1+a) := by
    have hp : 0 < 1+a := by linarith [ha.1]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hx
    rw [add_sub_cancel_left] at hh
    calc _ = (gam a)⁻¹ * (∫ t in Ioi (0:ℝ), t ^ a * Real.exp (-(x*t))) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with t
            simp only [K,powerD,ff,Nat.cast_zero,sub_zero,show -t*x = -(x*t) by ring]
            ring
         _ = _ := by rw [hh,gam,max_eq_right ha.1.le,mul_comm _ (Real.Gamma _),← mul_assoc,
            inv_mul_cancel₀ (Real.Gamma_pos_of_pos hp).ne',one_mul]
  have hm : Integrable (Function.uncurry K) (μ.prod (volume.restrict (Ioi 0))) := by
    have hgam := gamCont
    have hk : Measurable (Function.uncurry K) := by
      unfold Function.uncurry K powerD
      have hff := ffCont 0
      fun_prop
    rw [integrable_prod_iff hk.aestronglyMeasurable]
    constructor
    · filter_upwards [hμ] with a ha
      apply Integrable.of_integral_ne_zero
      dsimp only [Function.uncurry]
      rw [e a ha]
      positivity
    · have hc : Continuous (fun a : ℝ => (1/x)^(1+a)) :=
        continuous_const.rpow (continuous_const.add continuous_id) (fun _ => .inl (by positivity))
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
      apply (Integrable.of_bound (μ := μ) hc.aestronglyMeasurable C
        (hμ.mono fun a ha => hC a (Ioo_subset_Icc_self ha))).congr
      filter_upwards [hμ] with a ha
      rw [← e a ha]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hga := gamPos a
      exact (Real.norm_of_nonneg (show 0 ≤ K a t by unfold K powerD;rw [ff]; positivity)).symm
  have hkk (t : ℝ) : Real.exp (-t*x) * mixF μ t = ∫ a, K a t ∂μ := by rw [mixF,← integral_const_mul]
  simp_rw [hkk]
  rw [← integral_integral_swap hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hμ] with a ha
  rw [e a ha,one_div,Real.inv_rpow hx.le,← Real.rpow_neg hx.le,← Real.rpow_two,← Real.rpow_add hx]
  ring_nf

private theorem mixExists (hμ : ∀ᵐ a ∂μ, a ∈ Ioo (0:ℝ) 1) (hne : μ ≠ 0) :
    ∃ g : BernsteinData, CompleteBernstein g ∧ g.a = 0 ∧ g.b = 0 ∧
      (∀ t, 0 < t → t * bernsteinRate g t = mixF μ t) ∧
      ∀ x : ℝ, 0 < x → bernsteinValue g x = ((∫ a, x ^ (1-a) ∂μ : ℝ) : ℂ) := by
  have hp (t : ℝ) (ht : 0 < t) : 0 < mixR μ t := by
    apply div_pos _ ht
    apply (integral_pos_iff_support_of_nonneg (fun a => mul_nonneg (inv_nonneg.mpr (gamPos a).le)
      (Real.rpow_nonneg ht.le _)) (pInt hμ 0 ht)).mpr
    change 0 < μ (Function.support (powerD 0 t))
    rw [show Function.support (powerD 0 t) = univ from Set.eq_univ_of_forall (fun a =>
      (mul_pos (inv_pos.mpr (gamPos a)) (Real.rpow_pos_of_pos ht _)).ne')]
    exact (Measure.measure_univ_pos.mpr hne)
  obtain ⟨g,hg,he⟩ := (complete_rate_characterization _ hp).2 (mixB hμ)
  have he' (t : ℝ) (ht : 0 < t) : t * bernsteinRate g t = mixF μ t := by
    rw [← he t ht,mixR,mul_div_cancel₀ _ ht.ne']
  have ha : g.a = 0 := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun t a => powerD 0 t a / t) (f := fun _ => (0:ℝ)) (l := atTop) (powerD 0 1)
      (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; exact ((pCont 0 ht).div_const _).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        filter_upwards [hμ] with a ha
        have ht' : 0 < t := by linarith
        have hga := gamPos a
        simp only [powerD,ff,Nat.cast_zero,sub_zero,Real.one_rpow,mul_one,Real.norm_of_nonneg
          (show 0 ≤ (gam a)⁻¹ * t^a /t by positivity)]
        rw [div_le_iff₀ ht']
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ht ha.2.le) (by positivity))
      (pInt hμ _ one_pos) (by
        filter_upwards [hμ] with a ha
        have hl := (tendsto_rpow_neg_atTop (sub_pos.mpr ha.2)).const_mul (gam a)⁻¹
        rw [mul_zero] at hl
        apply hl.congr'
        filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        simp [powerD,ff,neg_sub,Real.rpow_sub ht,mul_div_assoc])
    simp only [integral_div,integral_zero] at h
    have h' := tendsto_nhds_unique (rateLimits g).1
      (h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht => he t ht))
    linarith
  have hb : g.b = 0 := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := powerD 0) (f := fun _ => (0:ℝ)) (l := 𝓝[>] 0) (powerD 0 1)
      ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono fun t ht => (pCont 0 ht).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        filter_upwards [hμ] with a ha
        have ht' : 0 < t := ht.1
        have hga := gamPos a
        simp only [powerD,ff,Nat.cast_zero,sub_zero,Real.one_rpow,Real.norm_of_nonneg
          (show 0 ≤ (gam a)⁻¹ * t^a by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_one ht'.le ht.2.le ha.1.le) (by positivity))
      (pInt hμ _ one_pos) (by
        filter_upwards [hμ] with a ha
        simpa [powerD,ff,Real.zero_rpow ha.1.ne'] using
          ((((continuousAt_id (x := (0:ℝ))).rpow_const (Or.inr ha.1.le)).tendsto.const_mul (gam a)⁻¹).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))
    rw [integral_zero] at h
    exact tendsto_nhds_unique (rateLimits g).2 (h.congr' ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono fun t ht => (he' t ht).symm))
  refine ⟨g,hg,ha,hb,he',?_⟩
  intro x hx
  have h := (rate_laplace_transform g x hx).2
  rw [ha,Complex.ofReal_zero,zero_div,sub_zero,eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))] at h
  rw [← h,← mixLap hx hμ,Complex.ofReal_mul,Complex.ofReal_pow,← integral_complex_ofReal,mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [he' t ht,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

private theorem realExt {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z | 0 < z.re}) (he : ∀ x : ℝ, 0 < x → f x = g x) :
    EqOn f g {z | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_gt Complex.reLm.isLinear 0
  apply (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho)
    hc.isPreconnected (show (1:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)),by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun h => (ne_of_gt ht) (by exact_mod_cast (show (t:ℂ) = 1 from h))⟩
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he t (zero_lt_one.trans ht)

private theorem commonEval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {f g : ℂ → ℂ} (hf : LaplaceImage f) (he : EqOn f g {z | 0 < z.re}) :
    LaplaceImage g ∧ hpEval T f = hpEval T g := by
  obtain ⟨μ,w,hm,hw,h⟩ := hf
  have hg := fun z (hz : 0 < Complex.re z) => And.intro (h z hz).1 ((he hz).symm.trans (h z hz).2)
  have hg' : LaplaceImage g := ⟨μ,w,hm,hw,hg⟩
  refine ⟨hg',?_⟩
  obtain ⟨A,hA,_,ha⟩ := (hp_strong_integral T hT).1 f ⟨μ,w,hm,hw,h⟩
  obtain ⟨B,hB,_,hb⟩ := (hp_strong_integral T hT).1 g hg'
  funext x
  exact (hA x).trans (((ha (μ,w) ⟨hm,hw,h⟩ x).2.trans (hb (μ,w) ⟨hm,hw,hg⟩ x).2.symm).trans (hB x).symm)

private theorem commonGraph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {f g : ℂ → ℂ} (hf : HPRegularizable T f) (he : EqOn f g {z | 0 < z.re}) :
    hpGraph T f = hpGraph T g := by
  obtain ⟨e,h⟩ := hf.2
  obtain ⟨hl,hv⟩ := commonEval hT h.2.1 (g := e*g) (fun z hz => congrArg (e z * ·) (he hz))
  have hr : HPRegularizer T g e := ⟨h.1,hl,h.2.2⟩
  have hg : HPRegularizable T g := ⟨hf.1.congr he.symm,e,hr⟩
  rw [((hp_extension T hT).2 f hf).2 e h |>.1, ((hp_extension T hT).2 g hg).2 e hr |>.1,hv]

private theorem onEdge {g : BernsteinData} {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun t : ℝ => bernsteinValue g (z+t)) (𝓝[>] 0) (𝓝 (bernsteinValue g z)) := by
  refine limitValue _ _ _ ?_ ?_
  · simpa using ((show Continuous (fun t : ℝ => z+t) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_nonneg hz (le_of_lt ht)

private theorem rateO {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {f : ℝ → ℝ} (h : Asymptotics.IsBigO atTop (bernsteinRate g) f) :
    ∀ x ∈ graphRange (hpGraph T (bernsteinValue g)),
      Asymptotics.IsBigO atTop (fun t => ‖continuousCesaro T t x‖) f := by
  rintro x ⟨y,hy⟩
  refine Asymptotics.IsBigO.trans ?_ h
  apply Asymptotics.IsBigO.of_bound (2 * semigroupBound T * ‖y‖)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _),mul_right_comm]
  exact ((general_rate g T hT).1 y x hy t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by norm_num) (semigroup_nonneg hT))) (norm_nonneg _))
private theorem uniformLog {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (S : Set X) (hS : ∀ x y, (semigroupResolventOne T x,y) ∈ hpGraph T (bernsteinValue g) → y ∈ S)
    (hn : ¬(∀ e : ℝ → ℝ, VanishingFactor e → ∃ y ∈ S, ∀ K : ℝ, ∃ t : ℝ, 2 ≤ t ∧ K < ‖continuousCesaro T t y‖ / (e t * bernsteinRate g t))) :
    ∃ e C, VanishingFactor e ∧ 0 < C ∧ ∀ t : ℝ, ∀ ht : 0 < t, 2 ≤ t →
      0 < bernsteinRate g t →
      ‖((avgBernstein g t ht).mul resolventKernel).operator hT‖ ≤ C * (e t * bernsteinRate g t) := by
  push Not at hn
  obtain ⟨e,he,h⟩ := hn
  let I := {t : ℝ // 2 ≤ t ∧ 0 < bernsteinRate g t}
  have hp (i : I) : 0 < i.val := zero_lt_two.trans_le i.2.1
  let B (i : I) := ((avgBernstein g i.val (hp i)).mul resolventKernel).operator hT
  let a (i : I) := e i.val * bernsteinRate g i.val
  have ha (i : I) : 0 < a i := mul_pos (he.1 _ (hp i)) i.2.2
  let F (i : I) := ((a i:ℂ)⁻¹) • B i
  have H : ∀ x : X, ∃ C, ∀ i : I, ‖F i x‖ ≤ C := by
    intro x
    obtain ⟨y,hy⟩ := (bernstein_hp T hT g).2.1 (show semigroupResolventOne T x ∈
      graphDomain (negativeGenerator T) from ⟨_,genPair x⟩)
    obtain ⟨C,hC⟩ := h y (hS x y hy)
    refine ⟨C,fun i => ?_⟩
    have hb : B i x = continuousCesaro T i.val y := by
      unfold B
      rw [RealKernel.operator_apply,RealKernel.eval_mul _ _ hT,resolventKernel_eval hT,avg_graph hT g hy (hp i)]
    simp only [F,smul_apply,norm_smul,norm_inv,Complex.norm_of_nonneg (ha i).le,hb]
    rw [inv_mul_eq_div]
    exact hC i.val i.2.1
  obtain ⟨C,hC⟩ := banach_steinhaus H
  refine ⟨e,max 1 C,he,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro t ht h1 h2
  let i : I := ⟨t,h1,h2⟩
  have H' := (hC i).trans (le_max_right 1 C)
  unfold F at H'
  rw [norm_smul,norm_inv,Complex.norm_of_nonneg (ha i).le,
    inv_mul_le_iff₀ (ha i),mul_comm] at H'
  exact H'

private theorem forceLog {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (S : Set X) (hS : ∀ x y, (semigroupResolventOne T x,y) ∈ hpGraph T (bernsteinValue g) → y ∈ S)
    (hr : Tendsto (fun t => t * bernsteinRate g t) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < δ ∧ Tested T z ∧
      ∀ t : ℝ, 0 < t → t * ‖z‖ = 1/2 → c * bernsteinRate g t ≤ ‖bernsteinValue g z‖) :
    (∀ e : ℝ → ℝ, VanishingFactor e → ∃ y ∈ S, ∀ K : ℝ, ∃ t : ℝ, 2 ≤ t ∧ K < ‖continuousCesaro T t y‖ / (e t * bernsteinRate g t)) := by
  by_contra hn
  obtain ⟨e,C,he,hC,hB⟩ := uniformLog hT g S hS hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and
    ((hr.eventually_gt_atTop 0).and (he.2.2.eventually (gt_mem_nhds
      (show 0 < c/(8*C) by positivity)))))
  have hp : 0 < max 1 N := by positivity
  obtain ⟨z,hz,hd,htest,hg⟩ := h (1/2 / max 1 N) (by positivity)
  have hre := testRe hT htest
  let t := 1/2 / ‖z‖
  have hx := norm_pos_iff.mpr hz
  have ht : 0 < t := by unfold t; positivity
  have heq : t * ‖z‖ = 1/2 := div_mul_cancel₀ _ hx.ne'
  have ht' : max 1 N ≤ t := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact ((lt_div_iff₀ hp).mp hd).le)
  obtain ⟨h1,h2,h3⟩ := hN t ((le_max_right _ _).trans ht')
  have hrt : 0 < bernsteinRate g t := pos_of_mul_pos_right h2 ht.le
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 8*C)).mp h3
  have hk := (kernelTest hT htest ((avgBernstein g t ht).mul resolventKernel)).trans
    (mul_le_mul_of_nonneg_left (hB t ht h1 hrt) zero_le_two)
  have hb : ‖1 + z‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; nlinarith)
  have ho : 1 + z ≠ 0 := by intro e; have := congrArg Complex.re e; simp at this; linarith
  have hR : resolventKernel.symbol z = (1+z)⁻¹ :=
    (ofMeasure_symbol _ _).trans (closedRes hre)
  rw [RealKernel.symbol_mul _ _ hre, closedAvg _ _ _ z hre hz,hR,norm_mul,norm_inv,
    ← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr ho),norm_mul] at hk
  have hl := mul_le_mul (cesaroLower ht heq) (hg t ht heq)
    (mul_nonneg hc.le hrt.le) (norm_nonneg _)
  have he0 := he.1 t ht
  have hu := hk.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  linarith [hl.trans hu,mul_lt_mul_of_pos_right hsmall hrt]

private theorem logGrow {g : BernsteinData} {c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 2 ≤ t → c / Real.log t ≤ bernsteinRate g t) :
    Tendsto (fun t => t * bernsteinRate g t) atTop atTop := by
  have hl : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact div_pos (Real.log_pos ht) (zero_lt_one.trans ht)
  apply tendsto_atTop_mono' atTop _ ((tendsto_inv_nhdsGT_zero.comp hl).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  simp only [Function.comp_apply,inv_div]
  rw [show c * (t / Real.log t) = t * (c / Real.log t) by ring]
  exact mul_le_mul_of_nonneg_left (h t ht) (by linarith)

private theorem logO {g : BernsteinData} {c : ℝ}
    (h : ∀ t : ℝ, 2 ≤ t → bernsteinRate g t ≤ c / Real.log t) :
    Asymptotics.IsBigO atTop (bernsteinRate g) (fun t : ℝ => 1 / Real.log t) := by
  apply Asymptotics.IsBigO.of_bound c
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have ht' : 0 < t := by linarith
  have hr : 0 ≤ bernsteinRate g t := by
    rw [bernsteinRate]
    exact add_nonneg (add_nonneg (by have := g.a_nonneg; positivity) (div_nonneg g.b_nonneg ht'.le))
      (integral_nonneg_of_ae ((levy_pos g).mono fun s hs => le_min (div_nonneg hs.le ht'.le) zero_le_one))
  rw [Real.norm_of_nonneg hr,Real.norm_of_nonneg (one_div_nonneg.mpr (Real.log_pos (by linarith : 1 < t)).le),
    mul_one_div]
  exact h t ht

private theorem logSharp {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (hv : ∀ z : ℂ, 0 ≤ z.re → bernsteinValue g z = logarithmicRateSymbol z)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ t : ℝ, 2 ≤ t → c / Real.log t ≤ bernsteinRate g t ∧ bernsteinRate g t ≤ d / Real.log t)
    (S : Set X) (hS : ∀ x y, (semigroupResolventOne T x,y) ∈ hpGraph T (bernsteinValue g) → y ∈ S)
    (hacc : SpectralAccumulation T) (e : ℝ → ℝ) (he : VanishingFactor e) :
    ∃ y ∈ S, ∀ K : ℝ, ∃ t : ℝ, 1 ≤ t ∧ K < Real.log t * ‖continuousCesaro T t y‖ / e t := by
  have hs : ∀ e : ℝ → ℝ, VanishingFactor e → ∃ y ∈ S, ∀ K : ℝ, ∃ t : ℝ, 2 ≤ t ∧
      K < ‖continuousCesaro T t y‖ / (e t * bernsteinRate g t) := by
    apply forceLog hT g S hS (logGrow hc fun t ht => (hb t ht).1) (by positivity : 0 < 1/(4*d))
    intro δ hδ
    let M := Real.exp (Real.log 2 + Real.pi)
    have hM : 0 < M := Real.exp_pos _
    let η := min δ (1/(2*(M+2)))
    have hη : 0 < η := by unfold η;positivity
    obtain ⟨u,hu,hlim⟩ := hacc
    obtain ⟨n,hn⟩ := (hlim.norm.eventually (gt_mem_nhds (by simpa using hη : ‖(0:ℂ)‖ < η))).exists
    have he' : Tested T (u n) := spectralTests hT (hu n).2.1
    refine ⟨u n,(hu n).1,hn.trans_le (min_le_left ..),he',fun t ht ht' => ?_⟩
    let z := u n
    have hz : z ≠ 0 := (hu n).1
    have hzp := norm_pos_iff.mpr hz
    have hz' := (lt_div_iff₀ (by positivity : 0 < 2*(M+2))).mp (hn.trans_le (min_le_right ..))
    change ‖z‖ * (2*(M+2)) < 1 at hz'
    change t * ‖z‖ = 1/2 at ht'
    have htM : M+2 < t := lt_of_mul_lt_mul_right (by linarith : (M+2)*‖z‖ < t*‖z‖) hzp.le
    have h2 : 2 ≤ t := by linarith
    have hz2 : ‖z‖ ≤ 1/2 := by nlinarith [mul_pos hM hzp]
    have hz1 : z ≠ 1 := fun h => by rw [h,norm_one] at hz2;linarith
    have hlog := Real.log_pos (by linarith : 1 < t)
    have hL : Real.log 2 + Real.pi < Real.log t := Real.lt_log_iff_exp_lt ht |>.mpr (by exact lt_trans (by linarith : M < M+2) htM)
    have heq : Real.log ‖z‖ = -(Real.log 2 + Real.log t) := by
      have a := Real.log_mul ht.ne' hzp.ne'
      rw [ht',one_div,Real.log_inv] at a
      linarith
    have hup : ‖Complex.log z‖ ≤ 2 * Real.log t := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [Complex.log_re,Complex.log_im,heq,abs_neg,abs_of_pos (by linarith [Real.pi_pos,Real.log_pos (by norm_num : (1:ℝ)<2)] : 0 < Real.log 2+Real.log t)]
      linarith [Complex.abs_arg_le_pi z]
    have hlow := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,norm_sub_rev] at hlow
    have hnz : Complex.log z ≠ 0 := fun h => hz1 (by rw [← Complex.exp_log hz,h,Complex.exp_zero])
    rw [hv _ (testRe hT he'),logarithmicRateSymbol,if_neg hz,if_neg hz1,norm_div]
    apply (mul_le_mul_of_nonneg_left (hb t h2).2 (by positivity : 0 ≤ 1/(4*d))).trans
    rw [div_mul_div_comm,le_div_iff₀ (norm_pos_iff.mpr hnz)]
    apply (mul_le_mul_of_nonneg_left hup (by positivity)).trans
    calc _ = (1:ℝ)/2 := by field_simp;norm_num
         _ ≤ _ := by linarith
  obtain ⟨y,hy,hh⟩ := hs e he
  refine ⟨y,hy,fun K => ?_⟩
  obtain ⟨t,ht,h⟩ := hh (max K 0/c)
  have ht' : 0 < t := by linarith
  have hl := Real.log_pos (by linarith : 1 < t)
  have hr := (hb t ht).1
  have hp := he.1 t ht'
  have hpr := lt_of_lt_of_le (div_pos hc hl) hr
  refine ⟨t,by linarith,?_⟩
  rw [div_lt_div_iff₀ hc (by positivity)] at h
  have hh' := (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ max K 0 * e t))
  rw [← mul_div_assoc,div_le_iff₀ hl] at hh'
  apply lt_of_le_of_lt (le_max_left K 0)
  rw [lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hc.le
  nlinarith [mul_lt_mul_of_pos_right h hl]
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage)
attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg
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
private def res (z : ℂ) := (1 + z)⁻¹
private def logA (z : ℂ) := z * logarithmicStieltjes z / (1 + z)
private def logB (z : ℂ) := (z - 1) / (z + 1)


private theorem resRep : FiniteRep res (resolventMeasure,fun _ => 1) := by
  refine ⟨inferInstanceAs (IsFiniteMeasure resolventMeasure),integrable_const _,fun z hz => ?_⟩
  simp only [mul_one]
  exact ⟨complexExp_int _ hz.le,(resolvent_laplace hz).symm⟩

private theorem resAct {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    hpEval T res x = semigroupResolventOne T x := by
  obtain ⟨B,hB,_,h⟩ := (hp_strong_integral T hT).1 res (repImage resRep)
  rw [hB,(h _ resRep x).2,← resolvent_eval hT]
  simp [measureEval]

private theorem mulEval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f g : ℂ → ℂ}
    (hf : LaplaceImage f) (hg : LaplaceImage g) (x : X) :
    hpEval T (f*g) x = hpEval T f (hpEval T g x) :=
  ((hp_strong_integral T hT).2.2.1 f g hf hg x).2.1

private theorem generator_range_bigO {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {y : X}
    (hy : y ∈ graphRange (negativeGenerator T)) :
    Asymptotics.IsBigO atTop (fun t => ‖continuousCesaro T t y‖) (fun t : ℝ => t⁻¹) := by
  obtain ⟨x, hx⟩ := hy
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨‖x‖ + semigroupBound T * ‖x‖, (eventually_gt_atTop (0:ℝ)).mono fun t ht => ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), generator_cesaro hT hx ht, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le x (T t x)).trans
    (add_le_add le_rfl (orbit_norm hT ht.le x))) (norm_nonneg (t⁻¹ : ℝ))


private theorem logMeanErgodic {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hd : Dense (graphRange (negativeGenerator T))) : MeanErgodic T := by
  intro x
  refine ⟨0,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm := semigroup_nonneg hT
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε/2/(semigroupBound T + 1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hxy
  have h := (generator_range_bigO hT hy).trans_tendsto tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (gt_mem_nhds (half_pos hε))] with t ht ht'
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt (norm_le_norm_sub_add _ (continuousCesaro T t y))
  have he : continuousCesaro T t x - continuousCesaro T t y =
      measureEval (averageMeasure t) T (x-y) := by
    rw [← ofMeasure_eval,RealKernel.eval_sub _ hT,ofMeasure_eval,ofMeasure_eval,average_eval hT ht,average_eval hT ht]
  rw [he]
  have H := measureEval_bound (averageMeasure t) hT (x-y)
  rw [average_mass ht,one_mul] at H
  linarith [norm_nonneg (x-y)]

private def halfB : ℂ → ℂ := ((2:ℂ)⁻¹) • (1 + logB)

private theorem symbol1 (z : ℂ) (hz : 0 < z.re) :
    logarithmicRateSymbol z * logA z = halfB z := by
  have hz0 : z ≠ 0 := by rintro rfl;simp at hz
  have hp : 1+z ≠ 0 := by intro h;have := congrArg Complex.re h; simp at this;linarith
  simp only [logarithmicRateSymbol,if_neg hz0,logA,logarithmicStieltjes,halfB,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.one_apply,logB,add_comm z 1]
  by_cases h : z = 1
  · subst z;norm_num
  have hl : Complex.log z ≠ 0 := fun he => h (by rw [← Complex.exp_log hz0,he,Complex.exp_zero])
  rw [if_neg h,if_neg h]
  field_simp [sub_ne_zero.mpr h]
  ring

private theorem symbol2 (z : ℂ) (hz : 0 < z.re) :
    logarithmicRateSymbol z * res z * Complex.log z = logB z := by
  have hz0 : z ≠ 0 := by rintro rfl;simp at hz
  simp only [logarithmicRateSymbol,if_neg hz0,logB,res,add_comm z 1]
  by_cases h : z = 1
  · subst z;simp
  have hl : Complex.log z ≠ 0 := fun he => h (by rw [← Complex.exp_log hz0,he,Complex.exp_zero])
  rw [if_neg h,div_mul_eq_mul_div,div_mul_cancel₀ _ hl,div_eq_mul_inv]

private theorem commuteEval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {f g : ℂ → ℂ}
    (hf : LaplaceImage f) (hg : LaplaceImage g) (x : X) :
    hpEval T f (hpEval T g x) = hpEval T g (hpEval T f x) := by
  rw [← mulEval hT hf hg,mul_comm,mulEval hT hg hf]

private theorem logBridge {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : InjectiveGraph (negativeGenerator T)) {g : BernsteinData}
    (hv : ∀ z : ℂ, 0 ≤ z.re → bernsteinValue g z = logarithmicRateSymbol z) :
    graphDomain (hpGraph T Complex.log) ⊆ graphRange (hpGraph T (bernsteinValue g)) ∧
    ∀ x y, (semigroupResolventOne T x,y) ∈ hpGraph T (bernsteinValue g) →
      y ∈ graphDomain (hpGraph T Complex.log) := by
  obtain ⟨hA,hB,_,_,hL⟩ := logarithm_regularizer T hT
  change LaplaceImage logA at hA
  change LaplaceImage logB at hB
  obtain ⟨hd,hl⟩ := hL hi
  have hR := repImage resRep
  have hG := (bernstein_hp T hT g).1
  obtain ⟨a,ha⟩ := hG.2
  let E := a * bernsteinValue g
  let d := logRegularizer
  let L := d * Complex.log
  have hE : LaplaceImage E := ha.2.1
  have hD : LaplaceImage d := hd.1
  have hLL : LaplaceImage L := hd.2.1
  have A := hp_strong_integral T hT
  have ho := repImage repOne
  have hhalf : LaplaceImage halfB := imScalar (imAdd ho hB) _
  have h1 (x : X) : hpEval T E (hpEval T logA x) = hpEval T a (hpEval T halfB x) := by
    rw [← mulEval hT hE hA,← mulEval hT ha.1 hhalf]
    apply congrFun
    refine (commonEval hT (imMul hE hA) ?_).2
    intro z hz
    simp only [E,Pi.mul_apply,hv z (le_of_lt hz),mul_assoc,symbol1 z hz]
  have h2 (x : X) :
      hpEval T L (hpEval T E (hpEval T res x)) = hpEval T d (hpEval T a (hpEval T logB x)) := by
    rw [← mulEval hT hE hR,← mulEval hT ha.1 hB,← mulEval hT hLL (imMul hE hR),
      ← mulEval hT hD (imMul ha.1 hB)]
    apply congrFun
    refine (commonEval hT (imMul hLL (imMul hE hR)) ?_).2
    intro z hz
    simp only [L,E,Pi.mul_apply,hv z (le_of_lt hz),← symbol2 z hz]
    ring
  rw [((hp_extension T hT).2 _ hl).2 _ hd |>.1,((hp_extension T hT).2 _ hG).2 _ ha |>.1]
  constructor
  · rintro x ⟨y,hy⟩
    change hpEval T L x = hpEval T d y at hy
    have h3 : hpEval T E (hpEval T res y) = hpEval T a (hpEval T logB x) := by
      apply hd.2.2
      change hpEval T d _ = hpEval T d _
      rw [commuteEval hT hD hE,commuteEval hT hD hR,← hy,← commuteEval hT hLL hR,
        ← commuteEval hT hLL hE,h2]
    refine ⟨(2:ℂ) • hpEval T logA x - hpEval T res y,?_⟩
    change hpEval T E _ = hpEval T a x
    obtain ⟨U,hU,_⟩ := A.1 E hE
    obtain ⟨V,hV,_⟩ := A.1 a ha.1
    rw [hU,map_sub,map_smul,← hU,← hU,h1,h3,halfB,A.2.2.2 _ _ (imAdd ho hB),
      (A.2.2.1 _ _ ho hB _).1,A.2.1,hV,hV,hV,map_smul,map_add,
      smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),add_sub_cancel_right]
  · intro x y hy
    change hpEval T E (semigroupResolventOne T x) = hpEval T a y at hy
    refine ⟨hpEval T logB x,?_⟩
    change hpEval T L y = hpEval T d (hpEval T logB x)
    apply ha.2.2
    rw [commuteEval hT ha.1 hLL,← hy,← resAct hT,h2,commuteEval hT ha.1 hD]
end PrescribedRate
open PrescribedRate
open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain)
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
theorem solution (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T)
    (hinj : InjectiveGraph (negativeGenerator T)) :
    (∀ x ∈ graphDomain (hpGraph T Complex.log),
      Asymptotics.IsBigO atTop (fun t => ‖continuousCesaro T t x‖) (fun t : ℝ => 1 / Real.log t)) ∧
    (Dense (graphRange (negativeGenerator T)) → ∀ x ∈ graphDomain (hpGraph T Complex.log),
      Asymptotics.IsLittleO atTop (fun t => ‖continuousCesaro T t x‖) (fun t : ℝ => 1 / Real.log t)) ∧
    (SpectralAccumulation T → ∀ e : ℝ → ℝ, VanishingFactor e →
      ∃ y ∈ graphDomain (hpGraph T Complex.log), ∀ K : ℝ,
        ∃ t : ℝ, 1 ≤ t ∧ K < Real.log t * ‖continuousCesaro T t y‖ / e t) := by
  obtain ⟨g,_,ha,_,hv,⟨c,d,hc,hd,hb⟩,_⟩ := logarithmic_range_rate.{u}
  obtain ⟨h1,h2⟩ := logBridge hT hinj hv
  have ho := logO fun t ht => (hb t ht).2
  refine ⟨fun x hx => rateO hT g ho x (h1 hx),?_,logSharp hT g hv hc hd hb _ h2⟩
  intro hdense x hx
  have hg := logGrow hc fun t ht => (hb t ht).1
  exact ((general_rate g T hT).2.1 ⟨hg,ha,logMeanErgodic hT hdense⟩ x (h1 hx)).trans_isBigO ho
end
