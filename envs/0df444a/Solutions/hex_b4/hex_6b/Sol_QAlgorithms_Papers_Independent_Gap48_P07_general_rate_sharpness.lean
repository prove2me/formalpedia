-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.general_rate_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-17T00:20:07.922912+00:00
-- url     : https://prove2.me/submissions/0c769f3d-30a8-4d1b-b660-0ab58110a37d

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_52.hex_37.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_hp
import Theorems.hex_13.hex_5a.Thm_QAlgorithms_Papers_Independent_Gap48_P07_interior_rate_comparison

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
    (hz : ¬Function.Bijective (shift hT z)) (n : ℕ) :
    ∃ (x : X) (l : X →L[ℂ] ℂ), l x = 1 ∧ ‖l‖ * ‖x‖ ≤ 2 ∧
      ∀ s : ℝ, 0 ≤ s → ‖l (T s (shift hT z x))‖ ≤ semigroupBound T / (n+1:ℝ) := by
  let L := shift hT z
  let N : ℝ := n+1
  have hn : 0 < N := by unfold N; positivity
  have hm := semigroup_nonneg hT
  by_cases h : ∀ x, ‖x‖ ≤ N * ‖L x‖
  · have hl := L.antilipschitz_of_bound (K := ⟨N, hn.le⟩) h
    have hc := hl.isClosed_range L.uniformContinuous
    have hns : ¬Function.Surjective L := fun he => hz ⟨hl.injective,he⟩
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
    (hz : ¬Function.Bijective (shift hT z)) :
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
private theorem cesaro_zero_limit {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Tendsto (fun t => continuousCesaro T t x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousWithinAt (fun s => T s x) (Ici 0) 0 := hT.2 x 0 (by simp)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht' : 0 < t := ht.1
  have hint : IntervalIntegrable (fun s => T s x) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht'.le]
      exact (hT.2 x).mono Icc_subset_Ici_self)
  rw [dist_eq_norm, continuousCesaro, ← Complex.ofReal_inv, Complex.coe_smul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht'.le]
  have hsub : t⁻¹ • (∫ s in (0 : ℝ)..t, T s x) - x =
      t⁻¹ • ∫ s in (0 : ℝ)..t, (T s x - x) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => T s x - x) (C := ε / 2) (a := 0) (b := t)
  have h (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖T s x - x‖ ≤ ε / 2 := by
    rw [uIoc_of_le ht'.le] at hs
    have htiny : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt ht.2
    exact le_of_lt (by simpa only [time_zero hT, dist_eq_norm] using hsmall hs.1.le htiny)
  have H := mul_le_mul_of_nonneg_left (hb h) (inv_nonneg.mpr ht'.le)
  rw [sub_zero, abs_of_pos ht'] at H
  calc _ ≤ t⁻¹ * (ε / 2 * t) := H
       _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ ht'.ne', mul_one]
       _ < ε := half_lt_self hε

private theorem average_resolvent {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {t : ℝ} (ht : 0 < t) (w : X) :
    continuousCesaro T t (semigroupResolventOne T w) +
      t⁻¹ • (semigroupResolventOne T w - T t (semigroupResolventOne T w)) =
        continuousCesaro T t w := by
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
  have h := (S.mul R).eval_eq_of_value_eq C hT hSC w
  rw [RealKernel.eval_mul _ _ hT, resolventKernel_eval hT, hSe, hFe] at h
  simpa only [C, ofMeasure_eval, average_eval hT ht] using h

private theorem average_in_generator {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {t : ℝ} (ht : 0 < t) (x : X) :
    (continuousCesaro T t x, t⁻¹ • (x - T t x)) ∈ negativeGenerator T := by
  let C := RealKernel.ofMeasure (averageMeasure t)
  let E := endpointDifference t.toNNReal
  have he (w : X) : E.eval T w = w - T t w := by
    rw [endpoint_eval _ hT, Real.coe_toNNReal _ ht.le]
  change semigroupResolventOne T (continuousCesaro T t x + t⁻¹ • (x - T t x)) = _
  rw [← resolventKernel_eval hT, ← average_eval hT ht, ← ofMeasure_eval,
    ← he x, RealKernel.eval_add _ hT, ← Complex.coe_smul, RealKernel.eval_smul,
    resolventKernel.eval_comm C hT, resolventKernel.eval_comm E hT, he, Complex.coe_smul,
    ofMeasure_eval, average_eval hT ht, resolventKernel_eval hT]
  simpa only [ofMeasure_eval, average_eval hT ht] using average_resolvent hT ht x


private theorem genSmall {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {x y : X} (h : (x,y) ∈ negativeGenerator T) {t : ℝ} (ht : 0 < t) :
    T t x = x - t • continuousCesaro T t y := by
  rw [generator_cesaro hT h ht,smul_inv_smul₀ ht.ne',sub_sub_cancel]

private theorem expansive {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ = ‖x‖)
    {x y : X} (h : (x,y) ∈ negativeGenerator T) {b : ℝ} (hb : 0 < b) :
    b * ‖x‖ ≤ ‖b • x - y‖ := by
  have hlim := ((tendsto_const_nhds (x := b • x)).sub (cesaro_zero_limit hT y)).norm
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hb)] with t ht
  have ht' : 0 < t := ht.1
  have hp : 0 ≤ 1-t*b := sub_nonneg.mpr ((lt_div_iff₀ hb).mp (by simpa using ht.2 : t < 1/b)).le
  have he : T t x = (1-t*b) • x + t • (b • x - continuousCesaro T t y) := by
    rw [genSmall hT h ht',sub_smul,one_smul,mul_smul,smul_sub]
    abel
  have H := norm_add_le ((1-t*b) • x) (t • (b • x - continuousCesaro T t y))
  rw [← he,hi t ht'.le,norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg ht'.le] at H
  apply le_of_mul_le_mul_left _ ht'
  linarith

private theorem stepOnto {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ = ‖x‖)
    {b c : ℝ} (hb : 0 < b) (hc : |b-c| < b)
    (ho : Function.Surjective (shift hT b)) : Function.Surjective (shift hT c) := by
  choose u hu using ho
  let V := fun x => semigroupResolventOne T (u x)
  have he (x : X) : b • V x - (u x - V x) = x := by
    simpa only [shiftEq,add_smul,one_smul,Complex.coe_smul,sub_eq_add_neg,neg_add_rev,neg_neg,
      add_comm,add_left_comm,add_assoc] using hu x
  have hv (x y : X) : b * ‖V x-V y‖ ≤ ‖x-y‖ := by
    have h := expansive hT hi (genPair (T := T) (u x-u y)) hb
    rw [← resolventKernel_eval hT,RealKernel.eval_sub _ hT,resolventKernel_eval hT,
      resolventKernel_eval hT] at h
    change _ ≤ ‖b • (V x - V y) - (u x - u y - (V x - V y))‖ at h
    rw [smul_sub,show b • V x-b • V y-(u x-u y-(V x-V y)) =
      (b • V x-(u x-V x))-(b • V y-(u y-V y)) by abel,he,he] at h
    exact h
  intro y
  let F := fun x => y + (b-c) • V x
  have hF : ContractingWith ⟨|b-c|/b,by positivity⟩ F := by
    refine ⟨(div_lt_one hb).mpr hc,LipschitzWith.of_dist_le_mul fun x w => ?_⟩
    change dist (y + (b-c) • V x) (y + (b-c) • V w) ≤ |b-c|/b * dist x w
    rw [dist_add_left,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left (hv x w) (abs_nonneg (b-c))]
  let x := hF.fixedPoint F
  have hx : y + (b-c) • V x = x := hF.fixedPoint_isFixedPt
  refine ⟨u x,?_⟩
  rw [shiftEq,add_smul,one_smul,Complex.coe_smul]
  change V x + c • V x - u x = y
  rw [sub_smul] at hx
  have he' := he x
  calc _ = (b • V x - (u x - V x)) - (b • V x - c • V x) := by abel
       _ = y := by rw [he']; exact sub_eq_of_eq_add hx.symm

private theorem allOnto {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ = ‖x‖)
    {b : ℝ} (hb : 0 < b) (ho : Function.Surjective (shift hT b)) (a : ℝ) (ha : 0 < a) :
    Function.Surjective (shift hT a) := by
  have H (n : ℕ) : Function.Surjective (shift hT (↑(b * (3/2:ℝ)^n))) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      apply stepOnto hT hi (by positivity : 0 < b*(3/2:ℝ)^n) _ ih
      rw [pow_succ]
      have : 0 < b*(3/2:ℝ)^n := by positivity
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a/b) (by norm_num : (1:ℝ)<3/2)
  rw [div_lt_iff₀ hb] at hn
  exact stepOnto hT hi (by positivity) (by rw [abs_lt]; constructor <;> linarith) (H n)

private theorem commutePair {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {s : ℝ} (hs : 0 ≤ s) {x y : X} (h : (x,y) ∈ negativeGenerator T) :
    (T s x,T s y) ∈ negativeGenerator T := by
  have he := shiftComm hT 0 hs (x+y)
  change semigroupResolventOne T (x+y) = x at h
  rw [shiftEq,shiftEq,add_zero,one_smul,one_smul,h,map_sub,sub_left_inj,map_add] at he
  exact he.symm

private theorem approximateBack {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ = ‖x‖)
    (ho : ∀ a : ℝ, 0 < a → Function.Surjective (shift hT a))
    {x y : X} (h : (x,y) ∈ negativeGenerator T) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∃ w, ‖T (n*s) w - x‖ ≤ (n*s) * ‖y - continuousCesaro T s y‖ := by
  induction n with
  | zero => exact ⟨x,by simp [time_zero hT]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := ho s⁻¹ (inv_pos.mpr hs) (s⁻¹ • w)
    let v := semigroupResolventOne T u
    rw [shiftEq,add_smul,one_smul,Complex.coe_smul] at hu
    have e : v - s • (u-v) = w := by
      have k := congrArg (fun a : X => s • a) hu
      simp only [smul_add,smul_sub,smul_inv_smul₀ hs.ne'] at k
      unfold v
      rw [smul_sub,← k]
      abel
    let t := ((n:ℝ)+1)*s
    have ht : 0 < t := by unfold t; positivity
    have g := commutePair hT ht.le (genPair (T := T) u)
    have H : (T t v - x,T t (u-v)-y) ∈ negativeGenerator T := by
      change semigroupResolventOne T (T t v + T t (u-v)) = T t v at g
      change semigroupResolventOne T (x+y) = x at h
      change semigroupResolventOne T (T t v-x+(T t (u-v)-y)) = _
      rw [show T t v-x+(T t (u-v)-y) = (T t v+T t (u-v))-(x+y) by abel,
        ← resolventKernel_eval hT,RealKernel.eval_sub _ hT,resolventKernel_eval hT,
        resolventKernel_eval hT,g,h]
    have h' := expansive hT hi H (inv_pos.mpr hs)
    have k := mul_le_mul_of_nonneg_left h' hs.le
    rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,← Real.norm_of_nonneg hs.le,← norm_smul,Real.norm_of_nonneg hs.le,
      smul_sub,smul_inv_smul₀ hs.ne',smul_sub,← Complex.coe_smul s (T t _),← map_smul,Complex.coe_smul] at k
    rw [show T t v-x-(T t (s • (u-v))-s • y) = T t (v-s • (u-v)) - (x-s • y) by rw [map_sub]; abel,e] at k
    have Ht : T t w = T s (T (n*s) w) := by
      rw [← time_add hT hs.le (by positivity),show t = s+n*s by unfold t; ring]
    rw [Ht] at k
    refine ⟨v,?_⟩
    rw [Nat.cast_succ]
    apply k.trans
    have eq : T s (T (n*s) w) - (x-s • y) =
        T s (T (n*s) w-x) + s • (y-continuousCesaro T s y) := by
      rw [map_sub,genSmall hT h hs,smul_sub]; abel
    rw [eq]
    apply (norm_add_le ..).trans
    rw [hi _ hs.le,norm_smul,Real.norm_of_nonneg hs.le]
    linarith

private theorem isoBad {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖T t x‖ = ‖x‖)
    {t : ℝ} (ht : 0 < t) (hn : ¬Function.Surjective (T t)) {b : ℝ} (hb : 0 < b) :
    ¬Function.Bijective (shift hT b) := by
  intro hh
  have hc : IsClosed (Set.range (T t)) := (show Isometry (T t) from
    isometry_iff_dist_eq.mpr fun x y => by rw [dist_eq_norm,dist_eq_norm,← map_sub,hi t ht.le]).isClosedEmbedding.isClosed_range
  have H (x y : X) (h : (x,y) ∈ negativeGenerator T) : x ∈ Set.range (T t) := by
    rw [← hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun n hn => show 0 < t / (n:ℝ) by positivity⟩
    have he := tendsto_const_nhds (x := t) |>.mul
      ((tendsto_const_nhds (x := y)).sub ((cesaro_zero_limit hT y).comp hlim)).norm
    obtain ⟨n,h1,h2⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (he.eventually (gt_mem_nhds (by simpa using hε : t*‖y-y‖ < ε)))).exists
    obtain ⟨w,hw⟩ := approximateBack hT hi (allOnto hT hi hb hh.2) h (t/n) (by positivity) n
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hw
    exact ⟨T t w,⟨w,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hw.trans_lt h2⟩
  apply hn
  intro x
  exact hc.mem_of_tendsto (cesaro_zero_limit hT x) (eventually_mem_nhdsWithin.mono
    fun s hs => H _ _ (average_in_generator hT hs x))

private theorem subTest {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (Y : Submodule ℂ X) (hc : IsClosed (Y : Set X))
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Y, T t x ∈ Y ∧ ‖T t x‖ = ‖x‖)
    {t : ℝ} (ht : 0 < t) (hn : ∃ y ∈ Y, ∀ x ∈ Y, T t x ≠ y)
    {b : ℝ} (hb : 0 < b) : Tested T b := by
  letI : CompleteSpace Y := hc.completeSpace_coe
  let U : ℝ → Y →L[ℂ] Y := fun s => ((T (max s 0)).comp Y.subtypeL).codRestrict Y
    (fun x => (hi _ (le_max_right ..) x x.property).1)
  have he (s : ℝ) (hs : 0 ≤ s) (x : Y) : (U s x : X) = T s x := by
    change T (max s 0) x = _
    rw [max_eq_left hs]
  have hu (s : ℝ) (hs : 0 ≤ s) (x : Y) : ‖U s x‖ = ‖x‖ := by
    change ‖(U s x : X)‖ = _
    rw [he s hs]; exact (hi s hs x x.property).2
  have hcont (x : Y) : ContinuousOn (fun s => U s x) (Ici (0:ℝ)) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (hT.2 x).congr (fun s hs => he s hs x)
  have hU : BoundedC0 U := by
    refine ⟨⟨?_,?_,⟨1,zero_le_one,?_⟩,fun x => (hcont x).mono Ioi_subset_Ici_self⟩,hcont⟩
    · ext x
      rw [he 0 le_rfl,time_zero hT]; rfl
    · intro s u hs hu'
      ext x
      rw [ContinuousLinearMap.comp_apply,he _ (by positivity),he _ hs.le,he _ hu'.le,time_add hT hs.le hu'.le]
    · intro s hs
      exact (U s).opNorm_le_bound zero_le_one fun x => by rw [hu s hs,one_mul]
  have hn' : ¬Function.Surjective (U t) := by
    intro ho
    obtain ⟨y,hy,h⟩ := hn
    obtain ⟨x,hx⟩ := ho ⟨y,hy⟩
    exact h x x.property (by rw [← he t ht.le,hx])
  obtain ⟨x,l,h,hlim⟩ := spectralTests hU (isoBad hU hu ht hn' hb)
  choose m hm hnrm using fun n => exists_extension_norm_eq Y (l n)
  refine ⟨fun n => x n,m,fun n => by rw [hnrm]; exact h n,?_⟩
  intro s hs
  simp only [← he s hs,hm]
  exact hlim s hs

private theorem isoSharp {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (hr : Tendsto (fun t => t * bernsteinRate g t) atTop atTop)
    (hh : ∀ b : ℝ, 0 < b → Tested T b) :
    SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g) := by
  obtain ⟨c,d,hc,_,h⟩ := interior_rate_comparison (1/2) (1/2) (by norm_num) le_rfl
  apply forceSharp hT g hr hc
  intro δ hδ
  have hb : 0 < δ/2 := half_pos hδ
  refine ⟨↑(δ/2),(Complex.ofReal_ne_zero.mpr hb.ne'),by rw [Complex.norm_real,Real.norm_of_nonneg hb.le];linarith,
    hh _ hb,fun t ht ht' => (h g t _ ht hb ?_ ?_ ht'.le).1⟩ <;>
    simp only [Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hb.le] at * <;> linarith

end PrescribedRate
open PrescribedRate
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
theorem solution (g : BernsteinData)
    (hr : Tendsto (fun t => t * bernsteinRate g t) atTop atTop)
    (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T) :
    ((∃ theta : ℝ, 0 ≤ theta ∧ theta < Real.pi / 2 ∧
      SpectralAccumulation T {z | 0 < z.re ∧ |z.arg| ≤ theta}) →
      SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g)) ∧
    (((∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖T t x‖ = ‖x‖) ∧
      ∃ t : ℝ, 0 < t ∧ ¬ Function.Surjective (T t)) →
      SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g)) ∧
    ((∃ Y : Submodule ℂ X, IsClosed (Y : Set X) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Y, T t x ∈ Y ∧ ‖T t x‖ = ‖x‖) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ y ∈ Y, ∀ x ∈ Y, T t x ≠ y) →
      SharpRate T (hpGraph T (bernsteinValue g)) (bernsteinRate g)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨θ,hθ,hθ',u,hu,hlim⟩
    have hcθ := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hθ'⟩)
    obtain ⟨c,d,hc,_,h⟩ := interior_rate_comparison (1/2 * Real.cos θ) (1/2) (by positivity)
      (by linarith [Real.cos_le_one θ])
    apply forceSharp hT g hr hc
    intro δ hδ
    obtain ⟨n,hn⟩ := (hlim.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
    have ha := (hu n).2.2
    refine ⟨u n,(hu n).1,hn,spectralTests hT (shiftBad hT (hu n).2.1),
      fun t ht ht' => (h g t (u n) ht ha.1 ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.le) ht'.le).1⟩
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos] : θ ≤ Real.pi) ha.2
    rw [Real.cos_abs] at hcos
    rw [← ht',mul_assoc,← Complex.norm_mul_cos_arg (u n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)) ht.le
  · rintro ⟨hi,t,ht,hn⟩
    exact isoSharp hT g hr fun _ hb => spectralTests hT (isoBad hT hi ht hn hb)
  · rintro ⟨Y,hc,hi,t,ht,hn⟩
    exact isoSharp hT g hr fun _ hb => subTest hT Y hc hi ht hn hb
end
