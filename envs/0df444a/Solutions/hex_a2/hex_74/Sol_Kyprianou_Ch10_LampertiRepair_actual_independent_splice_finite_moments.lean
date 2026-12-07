-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_independent_splice_finite_moments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:30:30.063155+00:00
-- url     : https://prove2.me/submissions/72a4f151-44bd-414e-a609-1e9fd510f15a

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_94.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_driver_exponential_test_has_finite_real_moment
import Theorems.hex_70.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_uniform_section_moment_implies_product_integrability
import Theorems.hex_47.hex_a4.Thm_Kyprianou_Ch10_LampertiRepair_joint_measurability_of_independent_splice_path

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths ξ) (hX : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hT : HasKilledLaplaceExponent X ζ T)
    (L : Ω → Mass) (hL : Measurable L) (K : Time → Ω → ℝ)
    (hK : Measurable (fun u : Time × Ω => K u.1 u.2))
    (hKbound : ∀ t w, K t w ∈ Icc (0:ℝ) 1) (q : Time) :
    let Q := X.law 0
    let H (u : ℝ × (Ω × ξ)) :=
      let t := Real.toNNReal u.1
      if L u.2.1 < (t : Mass) then
        let d := t - (L u.2.1).toNNReal
        if (d : Mass) < ζ u.2.2 then Real.exp (-((q : ℝ) * X.path d u.2.2)) else 0
      else K t u.2.1
    Measurable H ∧ (∀ t, Integrable (fun p => H (t,p)) (P.prod Q)) ∧
      (∀ a b : ℝ, Integrable H ((volume.restrict (Ioc a b)).prod (P.prod Q))) ∧
      (∀ w a b, Integrable (fun u : ℝ × ξ => H (u.1,(w,u.2)))
        ((volume.restrict (Ioc a b)).prod Q)) := by
  let Q := X.law 0
  let G (d : Time) (z : ξ) :=
    if (d : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path d z)) else 0
  let W (u : Time × (Ω × ξ)) :=
    if L u.2.1 < (u.1 : Mass) then G (u.1 - (L u.2.1).toNNReal) u.2.2
    else K u.1 u.2.1
  let H (u : ℝ × (Ω × ξ)) := W (Real.toNNReal u.1,u.2)
  letI : IsProbabilityMeasure Q := X.probability 0
  have hG : Measurable (fun u : Time × ξ => G u.1 u.2) := by
    exact (Real.continuous_exp.measurable.comp (hX.const_mul _).neg).piecewise
      (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
        (hζ.comp measurable_snd)) measurable_const
  have hW : Measurable W := Kyprianou.Ch10.LampertiRepair.joint_measurability_of_independent_splice_path
    (fun u : Time × Ω => K u.1 u.2) (fun u : Time × ξ => G u.1 u.2) L hK hG hL
  have hH : Measurable H := hW.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hNon (d : Time) (z : ξ) : 0 ≤ G d z := by
    dsimp [G]; split <;> positivity
  have hWnon (t : Time) (w : Ω) (z : ξ) : 0 ≤ W (t,(w,z)) := by
    change 0 ≤ if L w < (t : Mass) then G (t-(L w).toNNReal) z else K t w
    split
    · exact hNon _ _
    · exact (hKbound t w).1
  have hMoment (d : Time) : Integrable (G d) Q ∧
      (∫ z, G d z ∂Q) = Real.exp ((d : ℝ) * Mechanism.psi T q) := by
    simpa [G,Q] using Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment X ζ hζ T hT 0 d q
  let C (t : Time) := Real.exp (|Mechanism.psi T q| * (t : ℝ))
  have hC (t : Time) : 1 ≤ C t := Real.one_le_exp (mul_nonneg (abs_nonneg _) t.coe_nonneg)
  have sec (t : Time) (w : Ω) : Integrable (fun z => W (t,(w,z))) Q ∧
      (∫ z, ‖W (t,(w,z))‖ ∂Q) ≤ C t := by
    have eNorm : (fun z => ‖W (t,(w,z))‖) = fun z => W (t,(w,z)) := by
      funext z
      exact Real.norm_of_nonneg (hWnon t w z)
    rw [eNorm]
    by_cases hw : L w < (t : Mass)
    · let d := t - (L w).toNNReal
      have e : (fun z => W (t,(w,z))) = G d := by
        funext z
        exact if_pos hw
      rw [e]
      refine ⟨(hMoment d).1,?_⟩
      rw [(hMoment d).2]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (d : ℝ) * |Mechanism.psi T q| := mul_le_mul_of_nonneg_left (le_abs_self _) d.coe_nonneg
        _ ≤ _ := by
          rw [mul_comm (d : ℝ)]
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self) (abs_nonneg _)
    · have e : (fun z => W (t,(w,z))) = fun _ => K t w := by
        funext z
        exact if_neg hw
      rw [e,integral_const]
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
        (show Integrable (fun _ : ξ => K t w) Q ∧ K t w ≤ C t from
          ⟨integrable_const _,(hKbound t w).2.trans (hC t)⟩)
  have each (t : Time) : Integrable (fun p => W (t,p)) (P.prod Q) ∧
      (∫ p, ‖W (t,p)‖ ∂(P.prod Q)) ≤ C t := by
    have hMt : Measurable (fun p => W (t,p)) := hW.comp (measurable_const.prodMk measurable_id)
    have hI := Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability P Q (fun p => W (t,p)) hMt (C t)
      (Filter.Eventually.of_forall fun w => (sec t w).1)
      (Filter.Eventually.of_forall fun w => (sec t w).2)
    refine ⟨hI,?_⟩
    rw [integral_prod _ hI.norm]
    exact (integral_mono hI.norm.integral_prod_left (integrable_const (C t))
      (fun w => (sec t w).2)).trans (by simp [integral_const])
  change Measurable H ∧ _
  have secBound (a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      C (Real.toNNReal t) ≤ C (Real.toNNReal b) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (Real.toNNReal_mono ht.2)) (abs_nonneg _))
  refine ⟨hH,fun t => (each (Real.toNNReal t)).1,?_,?_⟩
  · intro a b
    let I := volume.restrict (Ioc a b)
    letI : IsFiniteMeasure I := ⟨by
      simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
    refine Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability I (P.prod Q) H hH (C (Real.toNNReal b))
      (Filter.Eventually.of_forall fun t => (each (Real.toNNReal t)).1) ?_
    exact (secBound a b).mono fun t ht => ((each (Real.toNNReal t)).2).trans ht
  · intro w a b
    let I := volume.restrict (Ioc a b)
    letI : IsFiniteMeasure I := ⟨by
      simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
    have hm : Measurable (fun u : ℝ × ξ => H (u.1,(w,u.2))) :=
      hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    refine Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability I Q _ hm (C (Real.toNNReal b))
      (Filter.Eventually.of_forall fun t => (sec (Real.toNNReal t) w).1) ?_
    exact (secBound a b).mono fun t ht => ((sec (Real.toNNReal t) w).2).trans ht
