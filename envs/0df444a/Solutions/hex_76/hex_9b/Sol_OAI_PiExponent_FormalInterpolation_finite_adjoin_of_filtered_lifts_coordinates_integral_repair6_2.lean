-- Prove2me | solution 2 for OAI.PiExponent.FormalInterpolation.finite_adjoin_of_filtered_lifts_coordinates_integral_repair6
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-23T17:35:15.712201+00:00
-- url     : https://prove2.me/submissions/8b4104a3-06c2-4309-98f8-89322be4d247

import Definitions.hex_14.hex_88.Def_OAI_PiExponent_WeightedIdealCurveCriterion
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Theorems.hex_89.hex_51.Thm_OAI_PiExponent_FormalInterpolation_finite_adjoin_of_filtered_lifts_coordinates_integral_repair6_core

open scoped BigOperators
open OAI.PiExponent.FormalInterpolation

theorem solution
    {d : Nat} (w : Fin d → Rat) (hw : ∀ i, 0 < (w i : Real))
    (D : Nat) (hD : 0 < D)
    (m : Nat) (g : Fin m → MvPolynomial (Fin d) Complex)
    (hbound : ∀ j, ∀ a ∈ (g j).support,
      ∑ k, (w k : Real) * (a k : Real) ≤ (D : Real))
    (hfinite : Module.Finite
      (Algebra.adjoin Complex
        (Set.range (fun j =>
          MvPolynomial.weightedHomogeneousComponent
            (fun k => (w k : ℚ)) (D : ℚ) (g j))))
      (MvPolynomial (Fin d) Complex))
    (i : Fin d) :
    IsIntegral (Algebra.adjoin Complex (Set.range g) :
      Subalgebra Complex (MvPolynomial (Fin d) Complex))
      (MvPolynomial.X i : MvPolynomial (Fin d) Complex) := by
  letI : Module.Finite
      (Algebra.adjoin Complex (Set.range g))
      (MvPolynomial (Fin d) Complex) :=
    OAI.PiExponent.FormalInterpolation.finite_adjoin_of_filtered_lifts_coordinates_integral_repair6_core
      w hw D hD m g hbound hfinite
  exact IsIntegral.of_finite _ (MvPolynomial.X i)
