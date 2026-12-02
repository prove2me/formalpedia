-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:26:51.392204+00:00
-- url     : https://prove2.me/submissions/e04bad2f-f102-443c-887f-a4410eb21445

import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
theorem _root_.solution (y : (Σ k, J k) → Ω) {g : MRing J} {d : K → ℕ} (hg : IsMultiHomog g d) :
    g ∈ mCoordIdeal y ↔ eval₂ (Int.castRingHom Ω) y g = 0  := by
  classical
  set Xd : MvPolynomial K Ω := ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k with hXd
  have hm : ∀ m ∈ g.support, mConeMap y (MvPolynomial.monomial m (g.coeff m)) =
      MvPolynomial.C (MvPolynomial.eval₂ (Int.castRingHom Ω) y (MvPolynomial.monomial m (g.coeff m))) * Xd := by
    intro m hmem
    have e1 : (m.prod fun p e => (MvPolynomial.C (y p) * MvPolynomial.X p.1 : MvPolynomial K Ω) ^ e) =
        ∏ p : (Σ k, J k), (MvPolynomial.C (y p) * MvPolynomial.X p.1 : MvPolynomial K Ω) ^ (m p) :=
      Finsupp.prod_fintype _ _ (fun p => pow_zero _)
    have e2 : (m.prod fun p e => y p ^ e) = ∏ p : (Σ k, J k), y p ^ (m p) :=
      Finsupp.prod_fintype _ _ (fun p => pow_zero _)
    have e3 : ∏ p : (Σ k, J k), (MvPolynomial.X p.1 : MvPolynomial K Ω) ^ (m p) = Xd := by
      rw [Fintype.prod_sigma, hXd]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum]
      rw [hg m hmem k]
    have e4 : ∏ p : (Σ k, J k), (MvPolynomial.C (y p) * MvPolynomial.X p.1 : MvPolynomial K Ω) ^ (m p) =
        MvPolynomial.C (∏ p : (Σ k, J k), y p ^ (m p)) * Xd := by
      rw [← e3]
      simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    simp only [mConeMap, MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial]
    rw [e1, e2, e4]
    simp [_root_.mul_assoc]
  have key : mConeMap y g = MvPolynomial.C (MvPolynomial.eval₂ (Int.castRingHom Ω) y g) * Xd := by
    have h1 : mConeMap y g = ∑ m ∈ g.support, mConeMap y (MvPolynomial.monomial m (g.coeff m)) := by
      conv_lhs => rw [g.as_sum]
      rw [map_sum]
    have h2 : MvPolynomial.eval₂ (Int.castRingHom Ω) y g =
        ∑ m ∈ g.support, MvPolynomial.eval₂ (Int.castRingHom Ω) y (MvPolynomial.monomial m (g.coeff m)) := by
      conv_lhs => rw [g.as_sum]
      rw [MvPolynomial.eval₂_sum]
    rw [h1, h2, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl hm
  have hX0 : Xd ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (MvPolynomial.X_ne_zero k))
  show mConeMap y g = 0 ↔ _
  rw [key, mul_eq_zero, MvPolynomial.C_eq_zero]
  simp [hX0]



