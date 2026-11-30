-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.ratio_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:42.626267+00:00
-- url     : https://prove2.me/submissions/d573e376-6a13-437a-a5d2-4ae4247eb7b6

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique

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
theorem _root_.solution [DecidableEq K] (y : (Σ k, J k) → Ω) (c : ∀ k, J k)
    (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : J k) :
    (∏ l, y ⟨l, Function.update c k i l⟩) / (∏ l, y ⟨l, c l⟩) = y ⟨k, i⟩ / y ⟨k, c k⟩ := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l => y ⟨l, Function.update c k i l⟩) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun l => y ⟨l, c l⟩) (Finset.mem_univ k)]
  have e : ∏ l ∈ Finset.univ.erase k, y ⟨l, Function.update c k i l⟩ =
      ∏ l ∈ Finset.univ.erase k, y ⟨l, c l⟩ :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h0 : ∏ l ∈ Finset.univ.erase k, y ⟨l, c l⟩ ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hy l
  have h1 := hy k
  simp only [e, Function.update_self]
  field_simp
end GlobalTheory.CompanionTheory.Ar.TiePoints
