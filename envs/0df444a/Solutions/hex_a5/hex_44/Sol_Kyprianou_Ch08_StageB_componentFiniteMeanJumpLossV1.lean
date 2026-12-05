-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentFiniteMeanJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:28.055334+00:00
-- url     : https://prove2.me/submissions/85e2cc5f-c25d-4f4d-a9fe-dd6d3a111ad8

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_bf.hex_c0.Thm_Kyprianou_Ch08_StageB_boundedVariationFiniteMeanJumpLossV1
import Theorems.hex_c7.hex_f5.Thm_Kyprianou_Ch08_StageB_componentPositiveMomentFromTripletV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple) (i : Fin n)
    (hC : HasIndependentCompetingLevyComponents P n C D triples)
    (hBV : HasBoundedVariationTriplet ((triples i).gaussianVariance : ℝ)
      (triples i).levyMeasure)
    (hX : Integrable (C.component i 1) P) :
    (∫⁻ z, ENNReal.ofReal (-z) ∂(triples i).levyMeasure).toReal =
      bvDrift (-(triples i).drift) (triples i).levyMeasure - ∫ w, C.component i 1 w ∂P := by
  let V := C.component i 1
  let T := triples i
  have hData := hC.2.1 i
  have hBV' : HasBoundedVariationTriplet 0 T.levyMeasure := ⟨rfl, hBV.2⟩
  have hσ : (0 : ℝ)^2 = (T.gaussianVariance : ℝ) := by rw [hBV.1]; norm_num
  have hChar : ∀ ξ : ℝ, charFun (P.map V) ξ =
      Complex.exp (Kyprianou.Ch01.levyTripleExponent T ξ) := by
    intro ξ
    simpa only [NNReal.coe_one, Complex.ofReal_one, one_mul, V, T] using hData.2.2 1 ξ
  have hMGF := componentPositiveMomentFromTripletV1 P V hX.aemeasurable T hData.2.1 0 hσ hChar
  obtain ⟨he, hnn⟩ := boundedVariationFiniteMeanJumpLossV1
    P V hX (-T.drift) T.levyMeasure T.levyMeasure_isLevyMeasure hData.2.1 hBV' hMGF
  rw [he, ENNReal.toReal_ofReal hnn]
