-- Prove2me | solution 1 for crouzeix_palencia_of_smoothJordan_exhaustion_oriented_support_tendsto_polynomial_companions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:15:16.673845+00:00
-- url     : https://prove2.me/submissions/79290c18-b670-404f-a439-054a58becdc5

import Definitions.hex_ff.hex_7b.Def_Operator_Crouzeix_ResolventContourHomotopy
import Definitions.hex_37.hex_35.Def_Operator_Crouzeix_PalenciaSmoothApproximation
import Definitions.hex_b2.hex_d1.Def_Operator_Crouzeix_PolynomialCauchyFromResolventMass
import Definitions.hex_8e.hex_87.Def_Operator_Crouzeix_ResolventCauchyKernel
import Definitions.hex_67.hex_56.Def_Operator_Crouzeix_ScalarCompanionBoundaryMeasureMass
import Definitions.hex_68.hex_3f.Def_Operator_Crouzeix_ScalarCompanionRadialAssembly
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
import Theorems.hex_d6.hex_f8.Thm_crouzeix_palencia_of_smoothJordan_exhaustion_cauchy_support_tendsto_polynomial_companions
import Theorems.hex_b4.hex_12.Thm_contourIntegral_resolvent_eq_two_pi_I_smul_one_of_oriented_convex_carrier
import Theorems.hex_9b.hex_40.Thm_polynomial_aeval_eq_normalized_contourIntegral_of_resolvent_mass


set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (Omega : ℕ → SmoothJordanDomain) (K : ℕ → Set ℂ)
    (hanti : Antitone K) (hcompact : ∀ n, IsCompact (K n))
    (hnonempty : ∀ n, (K n).Nonempty)
    (hinter : (⋂ n, K n) = closure (numericalRange A))
    (hfrontier : ∀ n, frontier (Omega n).carrier ⊆ K n)
    (hOmega : ∀ n, closure (numericalRange A) ⊆ (Omega n).carrier)
    (hsupport : ∀ (n : ℕ) (t : ℝ),
      t ∈ Ioc (0 : ℝ) (2 * Real.pi) →
      ∀ w ∈ numericalRange A,
        ((starRingEnd ℂ) (-I * deriv (Omega n).boundaryParam t) *
          (w - (Omega n).boundaryParam t)).re ≤ 0)
    (horiented : ∀ n, ∃ c ∈ (Omega n).carrier, ∀ t : ℝ,
      ((starRingEnd ℂ) (-I * deriv (Omega n).boundaryParam t) *
        (c - (Omega n).boundaryParam t)).re ≤ 0)
    (hcompanion : ∀ (p : Polynomial ℂ) (n : ℕ),
      ∃ q : ℕ → Polynomial ℂ,
        (∀ j, polynomialSupNorm (q j) (K n) ≤
          polynomialSupNorm p (K n)) ∧
        Tendsto (fun j => Polynomial.aeval A (q j)) atTop
          (nhds (crouzeixPolynomialAuxiliaryOperator A (Omega n) p))) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2)
      (closure (numericalRange A)) := by
  have hmass : ∀ n,
      contourIntegral (resolvent A) (Omega n).boundaryParam =
        (2 * (Real.pi : ℂ) * I) • (1 : E →L[ℂ] E) := by
    intro n
    obtain ⟨c, hc, hcside⟩ := horiented n
    exact
      contourIntegral_resolvent_eq_two_pi_I_smul_one_of_oriented_convex_carrier
        A (Omega n) c hc hcside (hOmega n)
  apply
    crouzeix_palencia_of_smoothJordan_exhaustion_cauchy_support_tendsto_polynomial_companions
      A Omega K hanti hcompact hnonempty hinter hfrontier hOmega
  · intro p n
    exact polynomial_aeval_eq_normalized_contourIntegral_of_resolvent_mass
      A (Omega n) (hOmega n) (hmass n) p
  · exact hsupport
  · exact hcompanion
