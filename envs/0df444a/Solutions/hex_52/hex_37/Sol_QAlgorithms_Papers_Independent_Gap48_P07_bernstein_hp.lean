-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.bernstein_hp
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:15:53.236386+00:00
-- url     : https://prove2.me/submissions/4c381f37-09c6-494e-ae87-6eddc8e53e4c

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06
open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain GraphCore restrictGraph)
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage)

namespace BernsteinHP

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

private def averageMeasure (t : ℝ) : Measure ℝ≥0 := ENNReal.ofReal t⁻¹ • window 0 t

private instance (t : ℝ) : IsFiniteMeasure (averageMeasure t) :=
  ⟨by
    simp only [averageMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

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

private def resolventKernel : RealKernel := RealKernel.ofMeasure resolventMeasure

private theorem resolventKernel_symbol (z : ℂ) (hz : 0 < z.re) :
    resolventKernel.symbol z = (1 + z)⁻¹ := (ofMeasure_symbol _ _).trans (resolvent_laplace hz)

private theorem resolventKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    resolventKernel.eval T x = semigroupResolventOne T x := (ofMeasure_eval _ _ _).trans (resolvent_eval hT x)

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

private theorem laplaceImage_finiteRep {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩

-- Multiply the graph equation by the bounded factor and cancel the chosen regularizer.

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

private def RealKernel.operator (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous ⟨⟨k.eval T, k.eval_add hT⟩, k.eval_smul T⟩
    ((k.pos.real univ + k.neg.real univ) * semigroupBound T)
    (fun x => by
      change ‖k.eval T x‖ ≤ _
      simpa only [mul_assoc] using k.eval_bound hT x)

private theorem RealKernel.operator_apply (k : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : k.operator hT x = k.eval T x := rfl

private theorem RealKernel.operator_commute (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) : Commute (k.operator hT) (l.operator hT) := by
  ext x
  exact k.eval_comm l hT x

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

private theorem kernel_equation {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {f e : ℂ → ℂ} {B C : RealKernel} (he : HPRegularizer T f e)
    (hBC : ∀ z > (0 : ℝ), (B.value z : ℂ) = f (z : ℂ) * (C.value z : ℂ)) (x : X) :
    hpEval T e (B.eval T x) = C.eval T (hpEval T (e * f) x) := by
  obtain ⟨er, ei, hev, hee⟩ := hpEval_kernels e (laplaceImage_finiteRep he.1) hT
  obtain ⟨fr, fi, hfv, hfe⟩ := hpEval_kernels (e * f) (laplaceImage_finiteRep he.2.1) hT
  have h (z : ℝ) (hz : 0 < z) : e (z:ℂ) * (B.value z : ℂ) = (e*f) (z:ℂ) * (C.value z : ℂ) := by
    rw [hBC z hz, Pi.mul_apply, mul_assoc]
  have hr (z : ℝ) (hz : 0 < z) : (er.mul B).value z = (fr.mul C).value z := by
    rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).1, (hfv z hz).1]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      congrArg Complex.re (h z hz)
  have hi (z : ℝ) (hz : 0 < z) : (ei.mul B).value z = (fi.mul C).value z := by
    rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).2, (hfv z hz).2]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] using
      congrArg Complex.im (h z hz)
  have h1 := (er.mul B).eval_eq_of_value_eq (fr.mul C) hT hr x
  have h2 := (ei.mul B).eval_eq_of_value_eq (fi.mul C) hT hi x
  simp_rw [RealKernel.eval_mul _ _ hT] at h1 h2
  rw [hee, h1, h2, ← C.eval_comm fr hT, ← C.eval_comm fi hT, ← C.eval_smul, ← C.eval_add hT, ← hfe]

private theorem hpGraph_iff {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {f : ℂ → ℂ} (h : HPRegularizable T f) {B C : RealKernel} {x y : X}
    (hinj : Function.Injective (C.eval T))
    (hBC : ∀ z > (0 : ℝ), (B.value z : ℂ) = f (z : ℂ) * (C.value z : ℂ)) :
    (x, y) ∈ hpGraph T f ↔ B.eval T x = C.eval T y := by
  classical
  let e := Classical.choose h.2
  have he : HPRegularizer T f e := Classical.choose_spec h.2
  rw [hpGraph, dif_pos h]
  change hpEval T (e * f) x = hpEval T e y ↔ _
  have hcomm : hpEval T e (C.eval T y) = C.eval T (hpEval T e y) := by
    obtain ⟨er, ei, _, hee⟩ := hpEval_kernels e (laplaceImage_finiteRep he.1) hT
    simp only [hee]
    rw [RealKernel.eval_comm er C hT, RealKernel.eval_comm ei C hT, C.eval_add hT, C.eval_smul]
  have hkey := kernel_equation hT he hBC x
  constructor
  · intro hv
    exact he.2.2 (hkey.trans (hv ▸ hcomm.symm))
  · intro hv
    exact hinj (hkey.symm.trans (hv ▸ hcomm))

private theorem RealKernel.hpEval_eq (k : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → f z = k.symbol z) (x : X) :
    hpEval T f x = k.eval T x := by
  obtain ⟨kr, ki, hk, he⟩ := hpEval_kernels f (laplaceImage_finiteRep (k.laplaceImage hf)) hT
  have hr : kr.eval T x = k.eval T x := kr.eval_eq_of_value_eq k hT (fun z hz => by
    rw [(hk z hz).1, hf _ (by simpa using hz), RealKernel.symbol_ofReal, Complex.ofReal_re]) x
  let K : RealKernel := RealKernel.ofMeasure 0
  have hi : ki.eval T x = K.eval T x := ki.eval_eq_of_value_eq K hT (fun z hz => by
    rw [(hk z hz).2, hf _ (by simpa using hz), RealKernel.symbol_ofReal, Complex.ofReal_im]
    simp [K, RealKernel.ofMeasure, RealKernel.value]) x
  rw [he, hr, hi]
  simp [K, RealKernel.ofMeasure, RealKernel.eval, measureEval]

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

private theorem resolvent_injective {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    Function.Injective (resolventKernel.eval T) := by
  intro x y hxy
  have hz : semigroupResolventOne T (x - y) = 0 := by
    rw [← resolventKernel_eval hT, RealKernel.eval_sub _ hT, hxy, sub_self]
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (cesaro_zero_limit hT (x - y))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  simpa [hz, continuousCesaro] using (average_resolvent hT ht (x-y))

private theorem generator_value_eq {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {x y : X}
    (hxy : (x, y) ∈ negativeGenerator T) : graphValue (negativeGenerator T) x = y := by
  classical
  have hex : ∃ z, (x, z) ∈ negativeGenerator T := ⟨y, hxy⟩
  rw [graphValue, dif_pos hex]
  apply add_left_cancel (a := x)
  apply resolvent_injective hT
  simp only [resolventKernel_eval hT]
  exact (Classical.choose_spec hex).trans hxy.symm

private theorem orbit_gap {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {x y : X} (hxy : (x, y) ∈ negativeGenerator T) {t : ℝ} (ht : 0 ≤ t) :
    x - T t x = ∫ s in (0 : ℝ)..t, T s y := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [time_zero hT]
  have H := average_resolvent hT ht (x+y)
  change semigroupResolventOne T (x+y) = x at hxy
  simp only [hxy, ← average_eval hT ht, measureEval_add _ hT, add_right_inj] at H
  rw [average_eval hT ht] at H
  rw [continuousCesaro, ← Complex.ofReal_inv, Complex.coe_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le] at H
  have he := congrArg (fun z : X => t • z) H
  simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using he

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

private theorem orbit_gap_integrable {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) : Integrable (fun s => x - T s x) g.mu := by
  let C := semigroupBound T * ‖y‖ + (1 + semigroupBound T) * ‖x‖
  have hM := semigroup_nonneg hT
  have hc : Continuous (fun s : ℝ => x - T (s.toNNReal : ℝ) x) := by
    exact continuous_const.sub ((orbit_continuous hT x).comp continuous_real_toNNReal)
  have hmeas : AEStronglyMeasurable (fun s => x - T s x) g.mu :=
    hc.aestronglyMeasurable.congr ((levy_pos g).mono fun s hs => by simp [Real.coe_toNNReal s hs.le])
  refine ((levy_min g 1 one_pos).const_mul C).mono' hmeas ?_
  filter_upwards [levy_pos g] with s hs
  by_cases h : s ≤ 1
  · rw [min_eq_left h, orbit_gap hT hxy hs.le]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => T t y) (C := semigroupBound T * ‖y‖) (a := 0) (b := s)
      (fun t ht => orbit_norm hT (by rw [uIoc_of_le hs.le] at ht; exact ht.1.le) y)
    rw [sub_zero, abs_of_pos hs] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs.le)
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    calc _ ≤ ‖x‖ + ‖T s x‖ := norm_sub_le _ _
         _ ≤ C := by
           have := orbit_norm hT hs.le x
           dsimp [C]
           rw [add_mul, one_mul]
           linarith [mul_nonneg hM (norm_nonneg y)]

private def jumpsAbove (g : BernsteinData) (t : ℝ) : Measure ℝ := g.mu.restrict (Ioi t)

private theorem jumpsAbove_finite (g : BernsteinData) {t : ℝ} (ht : 0 < t) :
    IsFiniteMeasure (jumpsAbove g t) :=
  (integrable_const_iff_isFiniteMeasure ht.ne').mp <|
    ((levy_min g t ht).restrict (s := Ioi t)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => min_eq_right hs.le)

private theorem jumpsAbove_nonneg (g : BernsteinData) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ s ∂jumpsAbove g t, 0 ≤ s :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => ht.trans hs.le

private def smallJumps (g : BernsteinData) := g.mu.restrict (Iic 1)

private theorem small_positive (g : BernsteinData) : ∀ᵐ s ∂smallJumps g, 0 < s ∧ s ≤ 1 :=
  (ae_restrict_of_ae (levy_pos g)).and (ae_restrict_mem measurableSet_Iic)

private theorem small_moment (g : BernsteinData) : Integrable (fun s : ℝ => s) (smallJumps g) :=
  ((levy_min g 1 one_pos).restrict (s := Iic 1)).congr
    ((small_positive g).mono fun _ hs => min_eq_left hs.2)

private def smallWindows (g : BernsteinData) := windowMix (smallJumps g) (fun _ => 0) id

private instance (g : BernsteinData) : IsFiniteMeasure (smallWindows g) := by
  have : SFinite g.mu := levy_sfinite g
  have : SFinite (smallJumps g) := inferInstanceAs (SFinite (g.mu.restrict (Iic (1 : ℝ))))
  exact windowMix_finite _ _ _ measurable_const measurable_id (by simpa using small_moment g)

private def largeTimes (g : BernsteinData) := nonnegativeMap (jumpsAbove g 1)

private instance (g : BernsteinData) : IsFiniteMeasure (largeTimes g) := by
  have := jumpsAbove_finite g one_pos
  exact inferInstanceAs (IsFiniteMeasure (nonnegativeMap (jumpsAbove g 1)))

private def jumpKernel (g : BernsteinData) : RealKernel :=
  ⟨atom (g.a + (largeTimes g).real univ) 0, largeTimes g, inferInstance, inferInstance⟩

private def driftKernel (g : BernsteinData) : RealKernel :=
  RealKernel.ofMeasure (atom g.b 0 + smallWindows g)

private def driftRegularized : RealKernel := ⟨Measure.dirac 0, resolventMeasure, inferInstance, inferInstance⟩

private def bernsteinRegularized (g : BernsteinData) : RealKernel :=
  (resolventKernel.mul (jumpKernel g)).plus (driftKernel g |>.mul driftRegularized)

private theorem driftRegularized_symbol (z : ℂ) (hz : 0 < z.re) :
    driftRegularized.symbol z = z * (1 + z)⁻¹ := by
  change (∫ s, complexExponential z s ∂Measure.dirac 0) - complexLaplace resolventMeasure z = _
  rw [integral_dirac, resolvent_laplace hz]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  have hn : 1 + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  field_simp
  ring

private theorem driftRegularized_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    driftRegularized.eval T x = x - resolventKernel.eval T x := by
  simp [driftRegularized, RealKernel.eval, resolventKernel, RealKernel.ofMeasure, measureEval, time_zero hT]

private theorem scalar_gap_integrable (g : BernsteinData) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) g.mu := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hcont : Continuous (fun s : ℝ => (1 : ℂ) - Complex.exp (-(s : ℂ) * z)) := by fun_prop
  refine ((levy_min g 1 one_pos).const_mul (‖z‖ + 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [levy_pos g] with s hs
  by_cases h : s ≤ 1
  · rw [min_eq_left h]
    have he : 1 - Complex.exp (-(s : ℂ) * z) = z * ∫ u in (0 : ℝ)..s, Complex.exp (-(u : ℂ) * z) := by
      rw [exp_interval z hz0]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
      field_simp
    rw [he, norm_mul]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (f := fun t : ℝ => Complex.exp (-(t : ℂ) * z)) (a := 0) (b := s)
      (fun t ht => norm_complexExp hz.le (by rw [uIoc_of_le hs.le] at ht; exact ht.1.le))
    rw [sub_zero, abs_of_pos hs, one_mul] at hb
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by nlinarith)
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    calc _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(s : ℂ) * z)‖ := norm_sub_le _ _
         _ ≤ ‖z‖ + 2 := by
           simp only [norm_one]
           linarith [norm_complexExp hz.le hs.le, norm_nonneg z]

private theorem split_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : BernsteinData) {f : ℝ → E} (hf : Integrable f g.mu) :
    (∫ s, f s ∂g.mu) = (∫ s, f s ∂smallJumps g) + ∫ s, f s ∂jumpsAbove g 1 := by
  have hμ : smallJumps g + jumpsAbove g 1 = g.mu :=
    by simpa only [smallJumps, jumpsAbove, compl_Iic] using
      (Measure.restrict_add_restrict_compl (μ := g.mu) (s := Iic (1 : ℝ)) measurableSet_Iic)
  rw [← integral_add_measure (show Integrable f (smallJumps g) from hf.restrict)
    (show Integrable f (jumpsAbove g 1) from hf.restrict), hμ]

private theorem bernstein_split_symbol (g : BernsteinData) {z : ℂ} (hz : 0 < z.re) :
    bernsteinValue g z = (jumpKernel g).symbol z + z * (driftKernel g).symbol z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  unfold bernsteinValue
  rw [split_integral g (scalar_gap_integrable g hz), driftKernel, ofMeasure_symbol,
    complexLaplace, integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le)]
  change _ = _ + z * (complexLaplace (atom g.b 0) z + complexLaplace (smallWindows g) z)
  have : SFinite g.mu := levy_sfinite g
  have : SFinite (smallJumps g) := inferInstanceAs (SFinite (g.mu.restrict (Iic (1 : ℝ))))
  rw [atom_laplace g.b_nonneg, smallWindows,
    windowMix_laplace _ _ _ measurable_const measurable_id
      ((small_positive g).mono fun s hs => ⟨le_rfl, hs.1.le⟩) (by simpa using small_moment g) hz.le]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_add, ← integral_const_mul]
  have hsmall : (∫ s, z * (∫ u in (0 : ℝ)..id s, Complex.exp (-(u : ℂ) * z)) ∂smallJumps g) =
      ∫ s, 1 - Complex.exp (-(s : ℂ) * z) ∂smallJumps g := by
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only [id]
    rw [exp_interval z hz0]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    field_simp
  rw [hsmall]
  have := jumpsAbove_finite g one_pos
  have hlarge : (jumpKernel g).symbol z = (g.a : ℂ) +
      ∫ s, 1 - Complex.exp (-(s : ℂ) * z) ∂jumpsAbove g 1 := by
    change complexLaplace (atom (g.a + (largeTimes g).real univ) 0) z -
      complexLaplace (largeTimes g) z = _
    rw [atom_laplace (add_nonneg g.a_nonneg (by positivity)), Complex.ofReal_add,
      complexLaplace, integral_sub (integrable_const _)]
    · simp only [complexExponential, largeTimes]
      rw [nonnegativeMap_integral _ (exp_on_positive z) (jumpsAbove_nonneg g 1 zero_le_one),
        integral_const, nonnegativeMap_mass]
      simp [Complex.real_smul]
      ring
    · exact Integrable.of_bound ((by fun_prop : Continuous
        (fun s : ℝ => Complex.exp (-(s : ℂ) * z))).aestronglyMeasurable) 1
        ((jumpsAbove_nonneg g 1 zero_le_one).mono fun _ hs => norm_complexExp hz.le hs)
  rw [hlarge]
  ring

private theorem bernsteinRegularized_symbol (g : BernsteinData) (z : ℂ) (hz : 0 < z.re) :
    (bernsteinRegularized g).symbol z = (1 + z)⁻¹ * bernsteinValue g z := by
  rw [bernsteinRegularized, RealKernel.plus_symbol _ _ hz.le, RealKernel.symbol_mul _ _ hz.le,
    RealKernel.symbol_mul _ _ hz.le, resolventKernel_symbol _ hz, driftRegularized_symbol _ hz,
    bernstein_split_symbol _ hz]
  ring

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
             nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) s.2]
           _ = ((s : ℝ) * r) * Real.exp (-((s : ℝ) * r)) := by ring_nf
           _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
           _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num))
    (integrable_const _)
    (.of_forall fun s w _ => by
      simpa only [F', complexExponential, mul_one, id] using ((hasDerivAt_id w).const_mul (-((s : ℝ) : ℂ))).cexp)
  exact H.2.differentiableAt.differentiableWithinAt

private theorem bernstein_regularizable {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) :
    HPRegularizable T (bernsteinValue g) := by
  refine ⟨?_, fun z => (1 + z)⁻¹, ?_, ?_, ?_⟩
  · refine ((laplace_differentiable (jumpKernel g).pos).sub
      (laplace_differentiable (jumpKernel g).neg) |>.add (differentiableOn_id.mul
        ((laplace_differentiable (driftKernel g).pos).sub (laplace_differentiable (driftKernel g).neg)))).congr ?_
    exact fun z hz => bernstein_split_symbol g hz
  · exact resolventKernel.laplaceImage (fun z hz => (resolventKernel_symbol z hz).symm)
  · exact (bernsteinRegularized g).laplaceImage (fun z hz => (bernsteinRegularized_symbol g z hz).symm)
  · intro x y hxy
    apply resolvent_injective hT
    simpa only [resolventKernel.hpEval_eq hT (fun z hz => (resolventKernel_symbol z hz).symm)] using hxy

private theorem bernstein_graph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) (x y : X) :
    (x,y) ∈ hpGraph T (bernsteinValue g) ↔
      (bernsteinRegularized g).eval T x = resolventKernel.eval T y := by
  apply hpGraph_iff hT (bernstein_regularizable hT g) (resolvent_injective hT)
  intro t ht
  have h : 0 < (t : ℂ).re := by simpa using ht
  rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal,
    bernsteinRegularized_symbol g _ h, resolventKernel_symbol _ h, mul_comm]

private theorem jumpKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) (x : X) :
    (jumpKernel g).eval T x = (g.a : ℂ) • x + ∫ s, (x - T s x) ∂jumpsAbove g 1 := by
  have : IsFiniteMeasure (jumpsAbove g 1) := jumpsAbove_finite g one_pos
  have h : Integrable (fun s : ℝ => T s x) (jumpsAbove g 1) := by
    have hm : Continuous (fun s : ℝ => T (s.toNNReal : ℝ) x) :=
      (orbit_continuous hT x).comp continuous_real_toNNReal
    refine (Integrable.of_bound hm.aestronglyMeasurable _ (.of_forall fun s => orbit_norm hT s.toNNReal.2 x)).congr ?_
    exact (jumpsAbove_nonneg g 1 zero_le_one).mono fun s hs => by simp [Real.coe_toNNReal s hs]
  change measureEval (atom (g.a + (largeTimes g).real univ) 0) T x -
      measureEval (largeTimes g) T x = _
  rw [atom_eval (add_nonneg g.a_nonneg (by positivity)), NNReal.coe_zero, time_zero hT,
    measureEval, largeTimes, nonnegativeMap_integral _ (hT.2 x) (jumpsAbove_nonneg g 1 zero_le_one),
    integral_sub (integrable_const _) h, integral_const, nonnegativeMap_mass, add_smul, ← Complex.coe_smul]
  abel

private theorem driftKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) :
    (driftKernel g).eval T y = (g.b : ℂ) • y + ∫ s, (x - T s x) ∂smallJumps g := by
  have : SFinite g.mu := levy_sfinite g
  have : SFinite (smallJumps g) := inferInstanceAs (SFinite (g.mu.restrict (Iic (1 : ℝ))))
  rw [driftKernel, ofMeasure_eval, measureEval_add_measure _ _ hT, atom_eval g.b_nonneg, NNReal.coe_zero, time_zero hT,
    Complex.coe_smul, measureEval, smallWindows, windowMix_integral _ _ _ measurable_const measurable_id
      ((small_positive g).mono fun _ hs => ⟨le_rfl, hs.1.le⟩) (by simpa using small_moment g)
      (hT.2 y) _ (fun _ hs => orbit_norm hT hs y)]
  congr 1
  exact integral_congr_ae ((small_positive g).mono fun _ hs => (orbit_gap hT hxy hs.1.le).symm)

private def phillips (g : BernsteinData) (T : ℝ → X →L[ℂ] X) (x y : X) : X :=
  (g.a : ℂ) • x + (g.b : ℂ) • y + ∫ s, (x - T s x) ∂g.mu

private theorem phillips_graph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) :
    (x, phillips g T x y) ∈ hpGraph T (bernsteinValue g) := by
  have ha : resolventKernel.eval T x + resolventKernel.eval T y = x := by
    rw [← RealKernel.eval_add _ hT, resolventKernel_eval hT]
    exact hxy
  rw [bernstein_graph hT, bernsteinRegularized, RealKernel.plus_eval _ _ hT,
    RealKernel.eval_mul _ _ hT, RealKernel.eval_mul _ _ hT, driftRegularized_eval hT,
    show x - resolventKernel.eval T x = resolventKernel.eval T y by rw [sub_eq_iff_eq_add, add_comm]; exact ha.symm,
    RealKernel.eval_comm (driftKernel g) _ hT, ← RealKernel.eval_add _ hT,
    jumpKernel_eval hT, driftKernel_eval hT g hxy, phillips,
    split_integral g (orbit_gap_integrable hT g hxy)]
  congr 1
  abel

private theorem generator_subset {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) :
    graphDomain (negativeGenerator T) ⊆ graphDomain (hpGraph T (bernsteinValue g)) := by
  rintro x ⟨y, hxy⟩
  exact ⟨phillips g T x y, phillips_graph hT g hxy⟩

private theorem bernstein_graph_closed {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) :
    IsClosed (hpGraph T (bernsteinValue g)) := by
  have h : hpGraph T (bernsteinValue g) = {p : X × X |
    ((bernsteinRegularized g).operator hT) p.1 = (resolventKernel.operator hT) p.2} := by
    ext ⟨x,y⟩
    exact bernstein_graph hT g x y
  rw [h]
  exact isClosed_eq ((ContinuousLinearMap.continuous _).comp continuous_fst)
    ((ContinuousLinearMap.continuous _).comp continuous_snd)

private theorem bernstein_core {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData) :
    GraphCore (hpGraph T (bernsteinValue g)) (graphDomain (negativeGenerator T)) := by
  refine ⟨generator_subset hT g, (closure_minimal (fun _ hp => hp.1) (bernstein_graph_closed hT g)).antisymm ?_⟩
  rintro ⟨x,y⟩ hxy
  refine mem_closure_of_tendsto ((cesaro_zero_limit hT x).prodMk_nhds (cesaro_zero_limit hT y)) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
  refine ⟨?_, ⟨_, average_in_generator hT ht x⟩⟩
  rw [bernstein_graph hT] at hxy ⊢
  let C := RealKernel.ofMeasure (averageMeasure t)
  simp only [← average_eval hT ht, ← ofMeasure_eval (averageMeasure t)]
  rw [RealKernel.eval_comm (bernsteinRegularized g) C hT, hxy,
    RealKernel.eval_comm C resolventKernel hT]

private theorem phillips_zero {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x : X} (hx : (x,0) ∈ negativeGenerator T) :
    (x, (g.a : ℂ) • x) ∈ hpGraph T (bernsteinValue g) := by
  have he : (fun s => x - T s x) =ᵐ[g.mu] fun _ => (0 : X) :=
    (levy_pos g).mono fun _ hs => by dsimp only; rw [orbit_gap hT hx hs.le]; simp
  simpa [phillips, integral_congr_ae he] using phillips_graph hT g hx

private def lossKernel (a : ℝ) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : RealKernel :=
  ⟨atom (a + μ.real univ) 0, μ, inferInstance, inferInstance⟩

private theorem lossKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {a : ℝ} (ha : 0 ≤ a)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : X) :
    (lossKernel a μ).eval T x = (a + μ.real univ) • x - measureEval μ T x := by
  unfold lossKernel RealKernel.eval
  rw [atom_eval (add_nonneg ha (by positivity)), NNReal.coe_zero, time_zero hT]

-- Finite positive jump measures give bounded inverses by an operator geometric series.
private theorem finite_jump_inverse {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) :
    ∃ H : X →L[ℂ] X, ‖H‖ ≤ semigroupBound T / a ∧
      H * (lossKernel a μ).operator hT = 1 ∧ (lossKernel a μ).operator hT * H = 1 ∧
      ∀ K : RealKernel, Commute H (K.operator hT) := by
  let m := μ.real univ
  let c := a + m
  let q := c⁻¹ * m
  let P : X →L[ℂ] X := c⁻¹ • (RealKernel.ofMeasure μ).operator hT
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hc : 0 < c := add_pos_of_pos_of_nonneg ha hm
  have hq0 : 0 ≤ q := mul_nonneg (inv_nonneg.mpr hc.le) hm
  have hq1 : q < 1 := by
    change c⁻¹ * m < 1
    rw [← div_eq_inv_mul, div_lt_one hc]
    exact lt_add_of_pos_left _ ha
  have hL : (lossKernel a μ).operator hT = c • (1 - P) := by
    ext x
    rw [RealKernel.operator_apply, lossKernel_eval hT ha.le]
    simp only [smul_apply, sub_apply, one_apply_eq_self, P,
      RealKernel.operator_apply, ofMeasure_eval]
    change c • x - measureEval μ T x = c • (x - c⁻¹ • measureEval μ T x)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hpower (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (x : X) :
      ‖T s ((P ^ n) x)‖ ≤ (semigroupBound T * q ^ n) * ‖x‖ := by
    induction n generalizing s with
    | zero => simpa using orbit_norm hT hs x
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      change ‖T s (c⁻¹ • (RealKernel.ofMeasure μ).eval T ((P ^ n) x))‖ ≤ _
      rw [ofMeasure_eval, map_real_smul (T s) (T s).continuous, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      unfold measureEval
      rw [← (T s).integral_comp_comm (orbit_int μ hT _)]
      have hb := norm_integral_le_of_norm_le_const (μ := μ)
        (C := (semigroupBound T * q ^ n) * ‖x‖)
        (f := fun t => T s (T t ((P ^ n) x)))
        (Eventually.of_forall fun t : ℝ≥0 => by
          have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
          exact (congrArg norm (time_add hT hs ht ((P ^ n) x))).symm.le.trans
            (ih (s + (t : ℝ)) (add_nonneg hs ht)))
      refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)).trans_eq ?_
      rw [pow_succ]
      change c⁻¹ * (semigroupBound T * q ^ n * ‖x‖ * m) =
        (semigroupBound T * (q ^ n * (c⁻¹ * m))) * ‖x‖
      ring
  have hb (n : ℕ) : ‖P ^ n‖ ≤ semigroupBound T * q ^ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (semigroup_nonneg hT) (pow_nonneg hq0 _)) (fun x => ?_)
    simpa only [time_zero hT] using hpower n 0 le_rfl x
  have hq := summable_geometric_of_lt_one hq0 hq1
  have habs : Summable fun n : ℕ => ‖P ^ n‖ :=
    (hq.mul_left (semigroupBound T)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hP : Summable fun n : ℕ => P ^ n := habs.of_norm
  let S := ∑' n : ℕ, P ^ n
  let H : X →L[ℂ] X := c⁻¹ • S
  have hH : ‖H‖ ≤ semigroupBound T / a := by
    change ‖c⁻¹ • S‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    have hS : ‖S‖ ≤ semigroupBound T * (1 - q)⁻¹ := by
      calc _ ≤ ∑' n : ℕ, ‖P ^ n‖ := norm_tsum_le_tsum_norm habs
           _ ≤ ∑' n : ℕ, semigroupBound T * q ^ n := habs.tsum_le_tsum hb (hq.mul_left _)
           _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    refine (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hc.le)).trans_eq ?_
    have he : c * (1-q) = a := by
      change c * (1 - c⁻¹ * m) = a
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      exact add_sub_cancel_right a m
    rw [← he, div_eq_mul_inv, mul_inv]
    ring
  refine ⟨H, hH, ?_, ?_, fun K => ?_⟩
  · dsimp only [H]
    rw [hL, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hP.tsum_pow_mul_one_sub
  · dsimp only [H]
    rw [hL, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact hP.one_sub_mul_tsum_pow
  · have hPK : Commute P (K.operator hT) :=
      ((RealKernel.ofMeasure μ).operator_commute K hT).smul_left _
    exact (Commute.tsum_left _ (fun n => hPK.pow_left n)).smul_left _

private def step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem step_tendsto : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop), ?_⟩
  exact Eventually.of_forall step_pos

private def truncatedTimes (g : BernsteinData) (n : ℕ) : Measure ℝ≥0 :=
  atom (g.b * (step n)⁻¹) (step n).toNNReal + nonnegativeMap (jumpsAbove g (step n))

private instance (g : BernsteinData) (n : ℕ) : IsFiniteMeasure (truncatedTimes g n) := by
  have := jumpsAbove_finite g (step_pos n)
  change IsFiniteMeasure (atom _ _ + nonnegativeMap (jumpsAbove g (step n)))
  infer_instance

private def truncatedKernel (g : BernsteinData) (n : ℕ) := lossKernel g.a (truncatedTimes g n)

private theorem truncated_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (n : ℕ) (x : X) :
    (truncatedKernel g n).eval T x = (g.a : ℂ) • x +
      (g.b : ℂ) • ((step n)⁻¹ • (x - T (step n) x)) + ∫ s, (x - T s x) ∂jumpsAbove g (step n) := by
  have ht := step_pos n
  have : IsFiniteMeasure (jumpsAbove g (step n)) := jumpsAbove_finite g ht
  have hc : 0 ≤ g.b * (step n)⁻¹ := mul_nonneg g.b_nonneg (inv_nonneg.mpr ht.le)
  have hmeas : Continuous (fun s : ℝ => T (s.toNNReal : ℝ) x) :=
    (orbit_continuous hT x).comp continuous_real_toNNReal
  have h : Integrable (fun s : ℝ => T s x) (jumpsAbove g (step n)) := by
    refine (Integrable.of_bound hmeas.aestronglyMeasurable _
      (.of_forall fun s => orbit_norm hT s.toNNReal.2 x)).congr ?_
    exact (jumpsAbove_nonneg g _ ht.le).mono fun s hs => by simp [Real.coe_toNNReal s hs]
  rw [truncatedKernel, lossKernel_eval hT g.a_nonneg, truncatedTimes, add_mass, atom_mass hc,
    measureEval_add_measure _ _ hT, atom_eval hc, Real.coe_toNNReal _ ht.le,
    measureEval, nonnegativeMap_integral _ (hT.2 x) (jumpsAbove_nonneg g _ ht.le),
    nonnegativeMap_mass, integral_sub (integrable_const _) h, integral_const,
    Complex.coe_smul g.a, Complex.coe_smul g.b, smul_smul, smul_sub, add_smul, add_smul]
  abel

private theorem truncated_limit {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) :
    Tendsto (fun n => (truncatedKernel g n).eval T x) atTop (𝓝 (phillips g T x y)) := by
  unfold phillips
  simp only [truncated_eval hT]
  have hdrift (n : ℕ) : (step n)⁻¹ • (x - T (step n) x) = continuousCesaro T (step n) y := by
    rw [orbit_gap hT hxy (step_pos n).le, continuousCesaro, ← Complex.ofReal_inv, Complex.coe_smul,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (step_pos n).le]
  simp only [hdrift]
  apply (tendsto_const_nhds.add (tendsto_const_nhds.smul ((cesaro_zero_limit hT y).comp step_tendsto))).add
  simp only [jumpsAbove, ← integral_indicator measurableSet_Ioi]
  let f := fun s : ℝ => x - T s x
  have hf : Integrable f g.mu := orbit_gap_integrable hT g hxy
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
    (.of_forall fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun n => .of_forall fun s => norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards [levy_pos g] with s hs
  apply tendsto_const_nhds.congr'
  filter_upwards [((tendsto_nhdsWithin_iff.mp step_tendsto).1.eventually (gt_mem_nhds hs))] with n hn
  exact (indicator_of_mem (show s ∈ Ioi (step n) from hn) f).symm

private theorem generator_domain_dense {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    Dense (graphDomain (negativeGenerator T)) := by
  intro x
  refine mem_closure_of_tendsto (cesaro_zero_limit hT x) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
  exact ⟨_, average_in_generator hT ht x⟩

private theorem closed_range_of_graph_bound {B R : X →L[ℂ] X} {G : Graph X} (hclosed : IsClosed G)
    (hG : ∀ x y : X, (x,y) ∈ G ↔ B x = R y) {C : ℝ} (hb : ∀ x y, (x,y) ∈ G → ‖x‖ ≤ C * ‖y‖) :
    IsClosed (graphRange G) := by
  have : CompleteSpace G := hclosed.completeSpace_coe
  let p : G → X := fun z => z.1.2
  let K : ℝ≥0 := (max C 1).toNNReal
  have hK : (K : ℝ) = max C 1 := Real.coe_toNNReal _ (zero_le_one.trans (le_max_right _ _))
  have hp : AntilipschitzWith K p := AntilipschitzWith.of_le_mul_dist fun ⟨⟨x,y⟩, hxy⟩ ⟨⟨z,w⟩, hzw⟩ => by
    have hmem : (x-z,y-w) ∈ G := (hG _ _).mpr (by rw [map_sub, map_sub, (hG _ _).mp hxy, (hG _ _).mp hzw])
    change dist (x,y) (z,w) ≤ (K : ℝ) * dist y w
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hK, max_le_iff]
    exact ⟨(hb _ _ hmem).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (one_mul _).ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have he : range p = graphRange G := by
    ext y
    constructor
    · rintro ⟨⟨⟨x,z⟩, hxz⟩, rfl⟩
      exact ⟨x, hxz⟩
    · rintro ⟨x, hxy⟩
      exact ⟨⟨(x,y), hxy⟩, rfl⟩
  exact he ▸ hp.isClosed_range (uniformContinuous_snd.comp uniformContinuous_subtype_val)

private theorem bounded_inverse_of_graph_bound {B R : X →L[ℂ] X} {G : Graph X}
    (hG : ∀ x y : X, (x,y) ∈ G ↔ B x = R y) (hr : graphRange G = univ)
    {C : ℝ} (hb : ∀ x y, (x,y) ∈ G → ‖x‖ ≤ C * ‖y‖) : Bounded (graphInverse G) := by
  have hex (y : X) : ∃ x, (x,y) ∈ G := show y ∈ graphRange G by rw [hr]; trivial
  let h (y : X) := Classical.choose (hex y)
  have hmem (y : X) : (h y, y) ∈ G := Classical.choose_spec (hex y)
  have he {x y : X} (hxy : (x,y) ∈ G) : x = h y := by
    have hz : (x - h y, 0) ∈ G := (hG _ _).mpr (by
      rw [map_sub, (hG _ _).mp hxy, (hG _ _).mp (hmem y), sub_self, map_zero])
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hb _ _ hz) (norm_nonneg _)))
  let L : X →ₗ[ℂ] X :=
    ⟨⟨h, fun x y => (he ((hG _ _).mpr (by
      rw [map_add, map_add, (hG _ _).mp (hmem x), (hG _ _).mp (hmem y)]))).symm⟩,
      fun c x => (he ((hG _ _).mpr (by simp only [map_smul, (hG _ _).mp (hmem x), RingHom.id_apply]))).symm⟩
  refine ⟨L.mkContinuous C (fun y => hb _ _ (hmem y)), ?_⟩
  ext ⟨y,x⟩
  change (x,y) ∈ G ↔ x = h y
  exact ⟨he, fun hxy => hxy ▸ hmem y⟩

private theorem bernstein_inverse {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (ha : 0 < g.a) : graphRange (hpGraph T (bernsteinValue g)) = univ ∧
      Bounded (graphInverse (hpGraph T (bernsteinValue g))) := by
  classical
  let G := hpGraph T (bernsteinValue g)
  let B := (bernsteinRegularized g).operator hT
  let R := resolventKernel.operator hT
  let C := semigroupBound T / g.a
  have hG (x y : X) : (x,y) ∈ G ↔ B x = R y := bernstein_graph hT g x y
  choose H hH hleft hright hcomm using fun n : ℕ => finite_jump_inverse hT (truncatedTimes g n) ha
  let L (n : ℕ) := (truncatedKernel g n).operator hT
  have hHL (n : ℕ) (x : X) : H n (L n x) = x := by
    exact DFunLike.congr_fun (hleft n) x
  have hbound (n : ℕ) (x : X) : ‖H n x‖ ≤ C * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hH n) (norm_nonneg _))
  have hgclosed := bernstein_graph_closed hT g
  have hcore := (bernstein_core hT g).2
  have hbCore (x y : X) (hxy : (x,y) ∈ G) (hx : x ∈ graphDomain (negativeGenerator T)) :
      ‖x‖ ≤ C * ‖y‖ := by
    obtain ⟨z, hxz⟩ := hx
    have hval : phillips g T x z = y := resolvent_injective hT
      (((hG _ _).mp (phillips_graph hT g hxz)).symm.trans ((hG _ _).mp hxy))
    have hlim : Tendsto (fun n => L n x) atTop (𝓝 y) := hval ▸ truncated_limit hT g hxz
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul hlim.norm) (fun n => ?_)
    simpa only [hHL n x] using hbound n (L n x)
  have hb (x y : X) (hxy : (x,y) ∈ G) : ‖x‖ ≤ C * ‖y‖ := by
    have hset : IsClosed {p : X × X | ‖p.1‖ ≤ C * ‖p.2‖} :=
      isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
    change (x,y) ∈ hpGraph T (bernsteinValue g) at hxy
    rw [← hcore] at hxy
    exact closure_minimal (fun p hp => hbCore p.1 p.2 hp.1 hp.2) hset hxy
  have hclosedRange := closed_range_of_graph_bound hgclosed hG hb
  have hsub : graphDomain (negativeGenerator T) ⊆ graphRange G := by
    rintro y ⟨z, hyz⟩
    let w := phillips g T y z
    have hyw : (y,w) ∈ G := phillips_graph hT g hyz
    have hmem (n : ℕ) : H n w ∈ graphRange G := by
      refine ⟨H n y, (hG _ _).mpr ?_⟩
      have hB := DFunLike.congr_fun (hcomm n (bernsteinRegularized g)).eq y
      have hR := DFunLike.congr_fun (hcomm n resolventKernel).eq w
      change H n (B y) = B (H n y) at hB
      change H n (R w) = R (H n w) at hR
      rw [← hB, ← hR, (hG _ _).mp hyw]
    have hdiff : Tendsto (fun n => dist (H n w) y) atTop (𝓝 (0 : ℝ)) := by
      have hlim : Tendsto (fun n => L n y) atTop (𝓝 w) := truncated_limit hT g hyz
      have hlim' : Tendsto (fun n => C * ‖w - L n y‖) atTop (𝓝 (0 : ℝ)) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := w)).sub hlim).norm
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim'
      calc
        dist (H n w) y = ‖H n (w - L n y)‖ := by rw [map_sub, hHL n y, dist_eq_norm]
        _ ≤ C * ‖w - L n y‖ := hbound n (w - L n y)
    exact hclosedRange.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr hdiff) (.of_forall hmem)
  have hr : graphRange G = univ := by
    apply eq_univ_of_forall
    intro y
    exact closure_minimal hsub hclosedRange (generator_domain_dense hT y)
  exact ⟨hr, bounded_inverse_of_graph_bound hG hr hb⟩

end BernsteinHP

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Gomilko, Haase and Tomilov, Corollary 2.6. -/
theorem solution (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T) (g : BernsteinData) :
    HPRegularizable T (bernsteinValue g) ∧
    graphDomain (negativeGenerator T) ⊆ graphDomain (hpGraph T (bernsteinValue g)) ∧
    (∀ x ∈ graphDomain (negativeGenerator T), Integrable (fun s => x - T s x) g.mu ∧
      (x, (g.a : ℂ) • x + (g.b : ℂ) • graphValue (negativeGenerator T) x +
        ∫ s, x - T s x ∂g.mu) ∈ hpGraph T (bernsteinValue g)) ∧
    GraphCore (hpGraph T (bernsteinValue g)) (graphDomain (negativeGenerator T)) ∧
    (∀ x : X, (x, 0) ∈ negativeGenerator T → (x, (g.a : ℂ) • x) ∈ hpGraph T (bernsteinValue g)) ∧
    (0 < g.a → graphRange (hpGraph T (bernsteinValue g)) = univ ∧
      Bounded (graphInverse (hpGraph T (bernsteinValue g)))) := by
  refine ⟨BernsteinHP.bernstein_regularizable hT g, BernsteinHP.generator_subset hT g,
    ?_, BernsteinHP.bernstein_core hT g, fun _ => BernsteinHP.phillips_zero hT g,
    BernsteinHP.bernstein_inverse hT g⟩
  rintro x ⟨y, hxy⟩
  rw [BernsteinHP.generator_value_eq hT hxy]
  exact ⟨BernsteinHP.orbit_gap_integrable hT g hxy, BernsteinHP.phillips_graph hT g hxy⟩
