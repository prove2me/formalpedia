-- Prove2me | solution 1 for OAI.PiExponent.FormalInterpolation.principal_divisor_positive_order_eq_coordinate_poles
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-21T04:23:32.638711+00:00
-- url     : https://prove2.me/submissions/11efe24e-83df-4f77-bdbb-50bb21c6641e

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Definitions.hex_d4.hex_01.Def_OAI_PiExponent_LogarithmicInterpolationNumerics
import Definitions.hex_14.hex_88.Def_OAI_PiExponent_WeightedIdealCurveCriterion
import Mathlib.RingTheory.Algebraic.Defs
import Theorems.hex_51.hex_72.Thm_OAI_PiExponent_FormalInterpolation_principal_divisor_positive_eq_poles
import Theorems.hex_3f.hex_f1.Thm_OAI_PiExponent_FormalInterpolation_coordinate_poles_invariant_sub_const

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.FormalInterpolation

noncomputable section

theorem solution
    {E : Type} [Field E] [Algebra Complex E]
    [Algebra.EssFiniteType Complex E]
    (htrdeg : Algebra.trdeg Complex E = 1) (z : E)
    (hz : Transcendental Complex z) (b : Complex) :
    (∑ᶠ nu : PolynomialCurvePlace E,
      max (polynomialCurveOrder nu (z - algebraMap Complex E b) : Real) 0) =
      ∑ᶠ nu : PolynomialCurvePlace E,
        max (-(polynomialCurveOrder nu z : Real)) 0 := by
  calc
    (∑ᶠ nu : PolynomialCurvePlace E,
      max (polynomialCurveOrder nu (z - algebraMap Complex E b) : Real) 0)
        = ∑ᶠ nu : PolynomialCurvePlace E,
          max (-(polynomialCurveOrder nu (z - algebraMap Complex E b) : Real)) 0 :=
            OAI.PiExponent.FormalInterpolation.principal_divisor_positive_eq_poles
              htrdeg (z - algebraMap Complex E b)
    _ = ∑ᶠ nu : PolynomialCurvePlace E,
          max (-(polynomialCurveOrder nu z : Real)) 0 :=
            OAI.PiExponent.FormalInterpolation.coordinate_poles_invariant_sub_const
              htrdeg z hz b