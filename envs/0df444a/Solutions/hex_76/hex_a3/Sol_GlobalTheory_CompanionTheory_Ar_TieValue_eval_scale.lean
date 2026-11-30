-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieValue.eval_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:39.194241+00:00
-- url     : https://prove2.me/submissions/497c9886-bdaf-405b-b7d1-27e3dc0398f0

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.TieValue
theorem _root_.solution {F : Type} [CommRing F] (u : (Σ k, J k) → F) (lam : K → F) {G : MRing J} {d : K → ℕ}
    (hG : IsMultiHomog G d) :
    MvPolynomial.eval₂ (Int.castRingHom F) (fun p => lam p.1 * u p) G =
      (∏ k, lam k ^ d k) * MvPolynomial.eval₂ (Int.castRingHom F) u G := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have key : ∏ p, (lam p.1 * u p) ^ m p = (∏ k, lam k ^ d k) * ∏ p, u p ^ m p := by
    simp only [mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ∏ i, lam k ^ m ⟨k, i⟩ = lam k ^ d k
    rw [Finset.prod_pow_eq_pow_sum, hG m hm k]
  rw [key]
  ring
end GlobalTheory.CompanionTheory.Ar.TieValue
