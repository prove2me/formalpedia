-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleFactorLinearProjectionInfDivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:35:55.495566+00:00
-- url     : https://prove2.me/submissions/4cb209d5-3f50-4c30-84ac-e87562726122

import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Definitions.hex_f8.hex_78.Def_levy_foundations_isInfinitelyDivisible
import Theorems.hex_60.hex_4e.Thm_levy_foundations_charFun_iteratedConvolutionPower
import Theorems.hex_50.hex_6d.Thm_levy_foundations_iteratedConvolutionPower_eq_realConv
import Theorems.hex_2e.hex_4a.Thm_levy_foundations_probability_iteratedConvolutionPower
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

/-- Every real linear projection of an admissible joint factor is an
infinitely divisible real probability law. -/
theorem solution (mu : Measure (NNReal × Real)) (positive : Bool)
    (h : Kyprianou.Ch06.IsAdmissibleWienerHopfFactor positive mu)
    (a b : Real) :
    LevyFoundations.isInfinitelyDivisible
      (mu.map (fun z => a * (z.1 : Real) + b * z.2)) := by
  letI : IsProbabilityMeasure mu := h.1
  let f : NNReal × Real → Real := fun z => a * (z.1 : Real) + b * z.2
  have hf : Measurable f :=
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).add
      (measurable_const.mul measurable_snd)
  intro n hn
  obtain ⟨nu, hnu, hroot⟩ := h.2.2.2 n hn
  letI : IsProbabilityMeasure nu := hnu
  haveI : IsProbabilityMeasure (nu.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (mu.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  refine ⟨nu.map f, inferInstance, ?_⟩
  haveI : IsProbabilityMeasure (LevyFoundations.iteratedConv (nu.map f) n) := by
    rw [← levy_foundations_iteratedConvolutionPower_eq_realConv]
    exact levy_foundations_probability_iteratedConvolutionPower (nu.map f) n
  apply Measure.ext_of_charFun
  funext t
  have hcf (m : Measure (NNReal × Real)) [IsProbabilityMeasure m] :
      charFun (m.map f) t = ∫ z, Complex.exp
        (Complex.I * (↑((t*a) * (z.1 : Real) + (t*b) * z.2) : Complex)) ∂m := by
    rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [← levy_foundations_iteratedConvolutionPower_eq_realConv, hcf mu,
    levy_foundations_charFun_iteratedConvolutionPower, hcf nu]
  exact hroot (t*a) (t*b)
