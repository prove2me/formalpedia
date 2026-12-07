-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compound_scaled_population_change_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:14:23.998981+00:00
-- url     : https://prove2.me/submissions/d999a428-7e66-4509-95bf-03e0893ca5f7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem local_joint_transition {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (x s t : Time)
    (A : Set (Mass × Mass)) (hA : MeasurableSet A) :
    Y.law x {w | (Y.process s w,Y.process (s+t) w) ∈ A} =
      ∫⁻ w, extendedTransition Y t (Y.process s w) (Prod.mk (Y.process s w) ⁻¹' A) ∂Y.law x := by
  letI := Y.probability x
  let K : Kernel Mass Mass := ⟨extendedTransition Y t,
    Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t⟩
  letI : IsMarkovKernel K := ⟨fun z => by
    change IsProbabilityMeasure (extendedTransition Y t z)
    by_cases hz : z = ⊤
    · rw [extendedTransition,if_pos hz]; infer_instance
    · letI := Y.probability z.toNNReal
      simpa [extendedTransition,hz,transition] using
        (Measure.isProbabilityMeasure_map (μ := Y.law z.toNNReal) (Y.measurable_coordinate t).aemeasurable)⟩
  let f := fun w => (Y.process s w,Y.process (s+t) w)
  have hf : Measurable f := (Y.measurable_coordinate s).prodMk (Y.measurable_coordinate (s+t))
  let P := (Y.law x).map f
  let P₀ := (Y.law x).map (Y.process s)
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure P₀ := Measure.isProbabilityMeasure_map (Y.measurable_coordinate s).aemeasurable
  have hEq : P = P₀ ⊗ₘ K := by
    apply Measure.ext_prod
    intro B C hB' hC
    have hk : Measurable fun z : Mass => K z C := K.measurable_coe hC
    have hP : MeasurableSet[naturalPast Y s] {w | Y.process s w ∈ B} :=
      (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 s s le_rfl hB'
    rw [show P = (Y.law x).map f from rfl,Measure.map_apply hf (hB'.prod hC),
      Measure.compProd_apply_prod hB' hC,show P₀ = (Y.law x).map (Y.process s) from rfl,
      Measure.restrict_map (Y.measurable_coordinate s) hB',lintegral_map hk (Y.measurable_coordinate s)]
    exact hM s t x {w | Y.process s w ∈ B} C hP hC
  have H := congrArg (fun p : Measure (Mass × Mass) => p A) hEq
  rw [show P = (Y.law x).map f from rfl,Measure.map_apply hf hA,Measure.compProd_apply hA,
    show P₀ = (Y.law x).map (Y.process s) from rfl] at H
  have hk := K.measurable_kernel_prodMk_left hA
  rw [lintegral_map hk (Y.measurable_coordinate s)] at H
  exact H

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (c k : ℝ) (hk : 0 ≤ k)
    (x s t : Time)
    (hAtom : ∀ z : Time, let a := ((z : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal
      (∀ᵐ y ∂transition Y t z, (a : Mass) ≤ y) ∧
      (transition Y t z) {(a : Mass)} = ENNReal.ofReal (Real.exp (-(z : ℝ)*k)))
    (hMean : Integrable (fun w => (Y.process s w).toReal) (Y.law x)) :
    let Z := fun (r : Time) w => ENNReal.ofReal (Real.exp (c*(r : ℝ))) * Y.process r w
    (∀ᵐ w ∂Y.law x, Z s w ≤ Z (s+t) w) ∧
    Y.law x {w | Z s w ≠ Z (s+t) w} ≤
      ENNReal.ofReal (k * ∫ w, (Y.process s w).toReal ∂Y.law x) := by
  let Z := fun (r : Time) w => ENNReal.ofReal (Real.exp (c*(r : ℝ))) * Y.process r w
  let d := ENNReal.ofReal (Real.exp (-c*(t : ℝ)))
  let f := fun z : Mass => d * z
  have hf : Measurable f := measurable_const.mul measurable_id
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF (z : Time) : f (z : Mass) = (((z : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal : Mass) := by
    unfold f d
    rw [← ENNReal.ofReal_coe_nnreal (p := z),← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
    rfl
  have hThen (z : Mass) :
      extendedTransition Y t z (Iio (f z)) = 0 ∧
      extendedTransition Y t z (Ioi (f z)) ≤ ENNReal.ofReal (k*z.toReal) := by
    by_cases hz : z = ⊤
    · subst z
      simp [f,extendedTransition,ENNReal.mul_top,hd,Measure.dirac_apply,measurableSet_Iio]
    let a := z.toNNReal
    have ha : (a : Mass) = z := ENNReal.coe_toNNReal hz
    rw [← ha,extendedTransition_finite,hF]
    obtain ⟨hLow,hA⟩ := hAtom a
    have hLow' := ae_iff.mp hLow
    have hN : (transition Y t a) (Iio (((a : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal : Mass)) = 0 := by
      simpa [Iio] using hLow'
    refine ⟨hN,?_⟩
    letI := Y.probability a
    letI : IsProbabilityMeasure (transition Y t a) := Measure.isProbabilityMeasure_map (μ := Y.law a) (Y.measurable_coordinate t).aemeasurable
    calc
      _ ≤ (transition Y t a) {(((a : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal : Mass)}ᶜ :=
        measure_mono fun _ h => ne_of_gt h
      _ = 1 - ENNReal.ofReal (Real.exp (-(a : ℝ)*k)) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton _),hA]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,ENNReal.coe_toReal]
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(a : ℝ)*k)])
  have hFst : ∀ᵐ w ∂Y.law x, f (Y.process s w) ≤ Y.process (s+t) w := by
    rw [ae_iff]
    change Y.law x {w | ¬ f (Y.process s w) ≤ Y.process (s+t) w} = 0
    simp_rw [not_le]
    let A : Set (Mass × Mass) := {p | p.2 < f p.1}
    have hA : MeasurableSet A := measurableSet_lt measurable_snd (hf.comp measurable_fst)
    rw [show {w | Y.process (s+t) w < f (Y.process s w)} =
      {w | (Y.process s w,Y.process (s+t) w) ∈ A} from rfl,
      local_joint_transition Y hB hM x s t A hA]
    simp_rw [show ∀ z : Mass, Prod.mk z ⁻¹' A = Iio (f z) from fun _ => rfl, (hThen _).1]
    exact lintegral_zero
  have hScale : ENNReal.ofReal (Real.exp (c*((s+t : Time) : ℝ))) * d =
      ENNReal.ofReal (Real.exp (c*(s : ℝ))) := by
    dsimp [d]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  have hRel (w : Ω) : Z s w ≤ Z (s+t) w ↔ f (Y.process s w) ≤ Y.process (s+t) w := by
    unfold Z f
    rw [← hScale,mul_assoc]
    exact ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
  refine ⟨hFst.mono fun w hw => (hRel w).mpr hw,?_⟩
  have hDiff : {w | Z s w ≠ Z (s+t) w} =ᵐ[Y.law x]
      {w | f (Y.process s w) < Y.process (s+t) w} := by
    filter_upwards [hFst] with w hw
    apply propext
    change Z s w ≠ Z (s+t) w ↔ f (Y.process s w) < Y.process (s+t) w
    refine ⟨fun h => lt_of_le_of_ne hw (fun he => ?_),fun hh h => ?_⟩
    · apply h
      unfold Z
      rw [← hScale,mul_assoc,← he]
    · have H : Z (s+t) w ≤ Z s w := h.ge
      unfold Z at H
      rw [← hScale,mul_assoc] at H
      have H' : Y.process (s+t) w ≤ f (Y.process s w) :=
        (ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top).mp H
      exact (not_le_of_gt hh) H'
  rw [measure_congr hDiff]
  let A : Set (Mass × Mass) := {p | f p.1 < p.2}
  have hA : MeasurableSet A := measurableSet_lt (hf.comp measurable_fst) measurable_snd
  rw [show {w | f (Y.process s w) < Y.process (s+t) w} =
    {w | (Y.process s w,Y.process (s+t) w) ∈ A} from rfl,
    local_joint_transition Y hB hM x s t A hA]
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hMean.const_mul k)
    (Eventually.of_forall fun w => mul_nonneg hk ENNReal.toReal_nonneg)]
  exact lintegral_mono fun w => (hThen (Y.process s w)).2
