-- Prove2me | solution 1 for OAI.PiExponent.FormalInterpolation.function_divisor_le_weighted_poles
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-21T03:57:53.384389+00:00
-- url     : https://prove2.me/submissions/74663ff6-2c3a-4598-9442-2d972c4f51d4

import Theorems.hex_9c.hex_e0.Thm_OAI_PiExponent_FormalInterpolation_principal_divisor_positive_order_eq_coordinate_poles
import Theorems.hex_72.hex_81.Thm_OAI_PiExponent_FormalInterpolation_coordinate_pole_divisor_le_weighted

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Definitions.hex_d4.hex_01.Def_OAI_PiExponent_LogarithmicInterpolationNumerics
import Definitions.hex_14.hex_88.Def_OAI_PiExponent_WeightedIdealCurveCriterion
import Mathlib.RingTheory.Algebraic.Defs

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.FormalInterpolation

theorem solution
    {d : Nat} (E : Type) [Field E] [Algebra Complex E]
    [Algebra.EssFiniteType Complex E]
    (htrdeg : Algebra.trdeg Complex E = 1) (x : Fin d → E)
    (hgen : IntermediateField.adjoin Complex (Set.range x) = ⊤)
    (w : Fin d → Rat) (hw : ∀ i, 0 < (w i : Real))
    (k : Fin d) (hk : Transcendental Complex (x k)) (b : Complex) :
    (∑ᶠ nu : PolynomialCurvePlace E,
      max (polynomialCurveOrder nu
        (x k - algebraMap Complex E b) : Real) 0) ≤
      (w k : Real) *
        (∑ᶠ nu : PolynomialCurvePlace E, polynomialCurvePole nu x w) := by
  have hdiv :=
    OAI.PiExponent.FormalInterpolation.principal_divisor_positive_order_eq_coordinate_poles
      htrdeg (x k) hk b
  have hweight :=
    OAI.PiExponent.FormalInterpolation.coordinate_pole_divisor_le_weighted
      E htrdeg x hgen w hw k
  rw [hdiv]
  exact hweight