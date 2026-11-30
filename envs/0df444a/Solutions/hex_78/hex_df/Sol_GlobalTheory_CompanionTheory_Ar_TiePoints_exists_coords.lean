-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:16:46.054484+00:00
-- url     : https://prove2.me/submissions/3ad2762f-d3ce-44ff-9b6d-27d0b98d56b1

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_5f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_unique
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul
import Theorems.hex_96.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_one
import Theorems.hex_38.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_valAt
import Theorems.hex_2e.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_inv
import Theorems.hex_76.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_ratio_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution (T : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩))
    (h : genPt ξ ⤳ centre z) : ∃ w, CoordsAt ξ y z w := by
  classical
  have hξ := T.gen
  obtain ⟨c, hc0, hc⟩ := T.cover ⟨centre z, h⟩
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hc0 k (Finset.mem_univ k)
  have ht : ∀ p : Σ k, J k, ∃ r : R, ValAt ξ z (y p / y ⟨p.1, c p.1⟩) r := by
    rintro ⟨k, i⟩
    have h1 : y ⟨k, i⟩ / y ⟨k, c k⟩ ∈ regAt ξ ⟨centre z, h⟩ := by
      rw [← ratio_update y c hy k i]
      exact hc (Function.update c k i)
    exact exists_valAt hξ h h1
  choose w hw using ht
  have hw1 : ∀ k, w ⟨k, c k⟩ = 1 := fun k => by
    have h1 : ValAt ξ z (y ⟨k, c k⟩ / y ⟨k, c k⟩) (w ⟨k, c k⟩) := hw _
    rw [div_self (hy k)] at h1
    exact valAt_unique hξ h1 (valAt_one hξ h)
  refine ⟨w, fun k => ⟨c k, by rw [hw1]; exact isUnit_one⟩, fun k c' hu => ?_⟩
  have hv : ValAt ξ z (y ⟨k, c'⟩ / y ⟨k, c k⟩) (w ⟨k, c'⟩) := hw _
  obtain ⟨h0, r', hr', hm⟩ := valAt_inv hξ hv hu
  have hy' : y ⟨k, c'⟩ ≠ 0 := fun e => h0 (by rw [e, zero_div])
  refine ⟨hy', fun i => ⟨w ⟨k, i⟩ * r', ?_, ?_⟩⟩
  · have hv' : ValAt ξ z (y ⟨k, i⟩ / y ⟨k, c k⟩) (w ⟨k, i⟩) := hw _
    have h1 := valAt_mul hξ hv' hr'
    have h2 : y ⟨k, i⟩ / y ⟨k, c k⟩ * (y ⟨k, c'⟩ / y ⟨k, c k⟩)⁻¹ = y ⟨k, i⟩ / y ⟨k, c'⟩ := by
      have := hy k
      field_simp
    rwa [h2] at h1
  · rw [mul_assoc, hm, mul_one]
end GlobalTheory.CompanionTheory.Ar.TiePoints
