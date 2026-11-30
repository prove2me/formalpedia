-- Prove2me | solution 1 for crouzeix_palencia_of_convexThickening_cauchy_support_boundaryPhase_induction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:23:37.781797+00:00
-- url     : https://prove2.me/submissions/ef817435-ae68-46fc-a75c-40ee5e5ed48d

import Definitions.hex_18.hex_78.Def_Operator_Crouzeix_ScalarCompanionAssembly
import Definitions.hex_af.hex_0b.Def_Operator_Crouzeix_ScalarCompanionPhaseInduction
import Theorems.hex_54.hex_a6.Thm_crouzeixBoundaryPhaseContractive_of_dividedDifference_induction
import Theorems.hex_6f.hex_cc.Thm_crouzeix_palencia_of_convexThickening_cauchy_support_boundaryPhase_approximation


set_option autoImplicit false
open Complex Filter Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (Omega : ℕ → SmoothJordanDomain)
    (hcarrier : ∀ n, (Omega n).carrier =
      convexThickeningApprox (closure (numericalRange A)) n)
    (hCauchyP : ∀ (p : Polynomial ℂ) (n : ℕ),
      Polynomial.aeval A p =
        (2 * (Real.pi : ℂ) * I)⁻¹ •
          contourIntegral
            (fun z => Polynomial.eval z p • resolvent A z)
            (Omega n).boundaryParam)
    (hsupport : ∀ (n : ℕ) (t : ℝ),
      t ∈ Ioc (0 : ℝ) (2 * Real.pi) →
      ∀ w ∈ numericalRange A,
        ((starRingEnd ℂ) (-I * deriv (Omega n).boundaryParam t) *
          (w - (Omega n).boundaryParam t)).re ≤ 0)
    (hkernel : ∀ (n : ℕ) (z : ℂ), z ∈ (Omega n).carrier →
      crouzeixScalarCauchyKernel (Omega n) z = 1)
    (hreg : ∀ (p : Polynomial ℂ) (n : ℕ)
      (xi : ℂ), xi ∈ frontier (Omega n).carrier →
      Tendsto
        (crouzeixPolynomialScalarCompanionRegularized (Omega n) p xi)
        (nhdsWithin xi (Omega n).carrier)
        (nhds
          (crouzeixPolynomialScalarCompanionRegularized
            (Omega n) p xi xi)))
    (hphaseStep : ∀ (n : ℕ) (p : Polynomial ℂ), 0 < p.natDegree →
      (∀ xi ∈ frontier (Omega n).carrier,
        CrouzeixBoundaryPhaseContractive (Omega n)
          (p /ₘ (Polynomial.X - Polynomial.C xi))) →
      CrouzeixBoundaryPhaseContractive (Omega n) p)
    (happrox : ∀ (p : Polynomial ℂ) (n : ℕ),
      ∃ r : ℕ → Polynomial ℂ,
        ∀ (j : ℕ) (z : ℂ),
          z ∈ compactThickeningApprox (closure (numericalRange A)) n →
          ‖Polynomial.eval z (r j) -
              crouzeixPolynomialScalarCompanionClosedExtension
                (Omega n) p z‖ ≤
            1 / ((j : ℝ) + 1))
    (hPlemelj : ∀ (p : Polynomial ℂ) (n : ℕ),
      crouzeixAuxiliaryOperator A (Omega n)
          (crouzeixPolynomialScalarCompanionClosedExtension (Omega n) p) =
        crouzeixPolynomialAuxiliaryOperator A (Omega n) p) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2)
      (closure (numericalRange A)) := by
  apply
    crouzeix_palencia_of_convexThickening_cauchy_support_boundaryPhase_approximation
      A Omega hcarrier hCauchyP hsupport hkernel hreg
  · intro p n xi hxi
    exact
      (crouzeixBoundaryPhaseContractive_of_dividedDifference_induction
        (Omega n) (hphaseStep n) p) xi hxi
  · exact happrox
  · exact hPlemelj
