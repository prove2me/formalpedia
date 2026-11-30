-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.coords_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:46.383736+00:00
-- url     : https://prove2.me/submissions/47dfdd8c-1837-45c0-b96f-021bb0ec812f

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_aeval_eq_zero_of_ratio
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom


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
theorem _root_.solution (hξ : IsCptGen ξ) (h : genPt ξ ⤳ centre z) {w : (Σ k, J k) → R}
    (hz : CoordsAt ξ y z w) (g : MvPolynomial (Σ k, J k) ℤ) (hg : g ∈ mCoordIdeal y) :
    aeval w g = 0 := by
  choose c hc using hz.1
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hz.2 k (c k) (hc k)).1
  obtain ⟨φ, h1, _⟩ := ValHom.exists_valAt_hom X Ω ξ R z h hξ
  have hb : ∀ p : Σ k, J k, ∃ b : regAt ξ ⟨centre z, h⟩, (b : Ω) = y p / y ⟨p.1, c p.1⟩ ∧
      w p = φ b * w ⟨p.1, c p.1⟩ := by
    rintro ⟨k, i⟩
    obtain ⟨r, hv, e⟩ := (hz.2 k (c k) (hc k)).2 i
    obtain ⟨ha, e'⟩ := (h1 _ _).1 hv
    exact ⟨⟨_, ha⟩, rfl, by rw [e, e']⟩
  choose b hb1 hb2 using hb
  exact aeval_eq_zero_of_ratio y c hy w _ φ b hb1 hb2 g hg
end GlobalTheory.CompanionTheory.Ar.TiePoints
