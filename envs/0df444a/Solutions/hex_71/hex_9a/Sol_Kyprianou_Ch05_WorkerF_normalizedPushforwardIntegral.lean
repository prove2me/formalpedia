-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.normalizedPushforwardIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:38:39.944678+00:00
-- url     : https://prove2.me/submissions/fc563150-c621-4ddb-9eae-82821012d7f9

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Evaluate the normalized pushforward Laplace integral by the integral map and scalar measure identities. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ) (b : ℝ)
    (hf : AEMeasurable f (P.restrict E)) :
    (∫ z, Real.exp (-b*z) ∂((P E)⁻¹ • Measure.map f (P.restrict E))) =
      (∫ w in E, Real.exp (-b*f w) ∂P) / (P E).toReal := by
  rw [integral_smul_measure, integral_map hf (by fun_prop), ENNReal.toReal_inv,
    smul_eq_mul, div_eq_inv_mul]
