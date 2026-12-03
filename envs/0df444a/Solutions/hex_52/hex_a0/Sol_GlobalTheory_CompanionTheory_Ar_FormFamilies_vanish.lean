-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:29:58.291455+00:00
-- url     : https://prove2.me/submissions/d85530f7-e5fe-489b-95cc-23bd0b939da9

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_rename_mem
import Theorems.hex_3b.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_homogAt_isHomogeneous
import Theorems.hex_e0.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_homogAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
theorem _root_.solution {L : Type} [Field L] {z : (Σ k, J k) → L}
    (hz : z ∈ Small.ptsOver L (mCoordIdeal y)) {k₀ : K} (i : J k₀) (hy : y ⟨k₀, i⟩ ≠ 0)
    (hzi : z ⟨k₀, i⟩ ≠ 0) (G : MvPolynomial (J k₀) ℤ)
    (hG : aeval (fun j => y ⟨k₀, j⟩ / y ⟨k₀, i⟩) G = 0) :
    aeval (fun j => z ⟨k₀, j⟩ / z ⟨k₀, i⟩) G = 0 := by
  have hy0 : aeval (fun j => y ⟨k₀, j⟩) (homogAt i G) = 0 := by
    rw [aeval_homogAt (fun j => y ⟨k₀, j⟩) i hy, hG, mul_zero]
  have hm := rename_mem y k₀ (homogAt_isHomogeneous i G) hy0
  have h1 := hz.2 _ hm
  rw [aeval_rename] at h1
  have h2 := aeval_homogAt (fun j => z ⟨k₀, j⟩) i hzi G
  have h3 : aeval (fun j => z ⟨k₀, j⟩) (homogAt i G) = 0 := h1
  rw [h3] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ hzi)
end GlobalTheory.CompanionTheory.Ar.FormFamilies
