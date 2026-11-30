-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:03:13.000781+00:00
-- url     : https://prove2.me/submissions/a4fb3afe-2abc-4bff-acd3-d765ca517777

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
set_option autoImplicit false

/-- Joint characteristic integrals determine finite laws on nonnegative time and real position. -/
theorem solution (mu nu : Measure (NNReal × Real))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂nu)) :
    mu = nu := by
  let E := EuclideanSpace Real (Fin 2)
  let f : NNReal × Real → E := fun z => WithLp.toLp 2 ![(z.1 : Real), z.2]
  let g : E → NNReal × Real := fun x => ((x 0).toNNReal, x 1)
  have hf : Measurable f := by
    apply (WithLp.measurable_toLp 2 (Fin 2 → Real)).comp
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · change Measurable (fun z : NNReal × Real => (z.1 : Real))
      exact NNReal.continuous_coe.measurable.comp measurable_fst
    · exact measurable_snd
  have hg : Measurable g := by
    have h0 := (measurable_pi_apply (0 : Fin 2)).comp
      (WithLp.measurable_ofLp 2 (Fin 2 → Real))
    have h1 := (measurable_pi_apply (1 : Fin 2)).comp
      (WithLp.measurable_ofLp 2 (Fin 2 → Real))
    exact (continuous_real_toNNReal.measurable.comp h0).prodMk h1
  have hgf : g ∘ f = id := by
    funext z
    simp [g, f]
  have he : mu.map f = nu.map f := by
    apply Measure.ext_of_charFun
    funext x
    have hfun : Continuous (fun y : E =>
        Complex.exp ((↑⟪y, x⟫ : Complex) * Complex.I)) := by fun_prop
    rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable hfun.measurable.aestronglyMeasurable,
      integral_map hf.aemeasurable hfun.measurable.aestronglyMeasurable]
    have heq (z : NNReal × Real) :
        Complex.exp ((↑⟪f z, x⟫ : Complex) * Complex.I) =
        Complex.exp (Complex.I * (↑(x 0 * (z.1 : Real) + x 1 * z.2) : Complex)) := by
      rw [PiLp.inner_apply]
      congr 1
      rw [Fin.sum_univ_two]
      simp only [Real.inner_apply]
      change (↑((z.1 : Real) * x 0 + z.2 * x 1) : Complex) * Complex.I = _
      ring_nf
    simp_rw [heq]
    exact h (x 0) (x 1)
  have he' := congrArg (Measure.map g) he
  rw [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at he'
  exact he'
