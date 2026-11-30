-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.aeval_eq_zero_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:08:14.184801+00:00
-- url     : https://prove2.me/submissions/f294a579-e51f-4400-b9d6-a05429fd754f

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_99.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_map_aeval_int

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
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} (y : (Σ k, J k) → Ω)
    (c : ∀ k, J k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : (Σ k, J k) → R) (B : Subring Ω) (φ : B →+* R)
    (b : (Σ k, J k) → B) (hb : ∀ p, (b p : Ω) = y p / y ⟨p.1, c p.1⟩)
    (hw : ∀ p, w p = φ (b p) * w ⟨p.1, c p.1⟩) (g : MvPolynomial (Σ k, J k) ℤ)
    (hg : g ∈ mCoordIdeal y) : aeval w g = 0 := by
  have hg' : mConeMap y g = 0 := hg
  let σ : MvPolynomial K Ω →+* MvPolynomial K Ω :=
    eval₂Hom C (fun k => C (y ⟨k, c k⟩)⁻¹ * X k)
  let inc : MvPolynomial K B →+* MvPolynomial K Ω := MvPolynomial.map B.subtype
  let th : MvPolynomial K B →+* R := eval₂Hom φ (fun k => w ⟨k, c k⟩)
  let mm : MvPolynomial (Σ k, J k) ℤ → MvPolynomial K B :=
    fun g => aeval (fun p => C (b p) * X p.1) g
  have h0 : inc (mm g) = 0 := by
    have e1 : inc (mm g) = σ (mConeMap y g) := by
      change inc (aeval _ g) = σ (aeval _ g)
      rw [map_aeval_int, map_aeval_int]
      congr 2
      funext p
      simp only [inc, σ, map_mul, map_C, map_X, eval₂Hom_C, eval₂Hom_X']
      simp only [Subring.subtype_apply, hb, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul]
      congr 2
      have := hy p.1
      field_simp
    rw [e1, hg', map_zero]
  have h1 : mm g = 0 := by
    apply MvPolynomial.map_injective B.subtype Subtype.val_injective
    simpa [inc] using h0
  have h2 : aeval w g = th (mm g) := by
    change _ = th (aeval _ g)
    rw [map_aeval_int]
    congr 2
    funext p
    simp only [th, map_mul, eval₂Hom_C, eval₂Hom_X']
    exact hw p
  rw [h2, h1, map_zero]
end GlobalTheory.CompanionTheory.Ar.TiePoints
