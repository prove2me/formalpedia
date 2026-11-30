-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.lift_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:44:44.085642+00:00
-- url     : https://prove2.me/submissions/4ff6339e-5b68-4535-8926-2f79f7b6159e

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution {y : (Σ k, ι k) → Ω} {b : K → ℕ} {H : MRing ι} (P : Polynomial Ω)
    (hP : ∀ j, j ∈ P.support → ∃ g : MRing ι, IsMultiHomog g b ∧ aeval y g = P.coeff j * aeval y H) :
    ∃ L : Polynomial (MRing ι), (∀ j, IsMultiHomog (L.coeff j) b) ∧
      L.map (aeval y : MRing ι →ₐ[ℤ] Ω).toRingHom = Polynomial.C (aeval y H) * P := by
  classical
  choose! g hg using hP
  refine ⟨∑ j ∈ P.support, Polynomial.monomial j (g j), fun j => ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hj
    · exact (hg j hj).1
    · exact form_zero b
  · ext n
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.coeff_C_mul]
    split_ifs with hn
    · exact ((hg n hn).2).trans (mul_comm _ _)
    · have hc : P.coeff n = 0 := by simpa using hn
      rw [map_zero, hc, mul_zero]
end GlobalTheory.CompanionTheory.Ar.AlgPoly
