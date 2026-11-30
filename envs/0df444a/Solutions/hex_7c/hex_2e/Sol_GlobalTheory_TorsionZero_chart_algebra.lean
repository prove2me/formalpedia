-- Prove2me | solution 1 for GlobalTheory.TorsionZero.chart_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:21.753579+00:00
-- url     : https://prove2.me/submissions/0cce3e70-fe03-4447-af3f-e4e5c262f2d1

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_1f.hex_49.Thm_GlobalTheory_TorsionZero_aeval_mem_of_isHomogeneous
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_TorsionZero_aeval_mul_of_isHomogeneous
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_TorsionZero_exists_homogenisation
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
open MvPolynomial
variable {K R C E σ : Type} [Field K] [CommRing R] [Algebra K R] [CommRing C] [Algebra K C]
  [CommRing E] [Algebra K E]
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsDomain E] (𝒜 : ℕ → Submodule K R) [SetLike.GradedMonoid 𝒜] {N : ℕ}
    {x : σ → R} (hx : ∀ j, x j ∈ 𝒜 N) (θ : R →ₐ[K] E) (l : C →ₐ[K] E) (r : σ → C) (i : σ)
    (hθ : ∀ e, ∀ y ∈ 𝒜 e, ∀ y' ∈ 𝒜 e, θ y = θ y' → y = y') (hl : Function.Injective l)
    (hr : Function.Surjective (aeval r : MvPolynomial σ K →ₐ[K] C))
    (hxr : ∀ j, θ (x j) = l (r j) * θ (x i)) (hi : θ (x i) ≠ 0)
    (hq : ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ f, θ y = l f * θ (x i) ^ e) :
    r i = 1 ∧ (∀ n (G : MvPolynomial σ K), G.IsHomogeneous n → (aeval x G = 0 ↔ aeval r G = 0)) ∧
      ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ (n : ℕ) (G : MvPolynomial σ K),
        G.IsHomogeneous (n + e) ∧ y * x i ^ n = aeval x G := by
  have h1 : r i = 1 := hl (mul_right_cancel₀ hi (by rw [← hxr i, map_one, _root_.one_mul]))
  have h2 : ∀ n (G : MvPolynomial σ K), G.IsHomogeneous n →
      θ (aeval x G) = l (aeval r G) * θ (x i) ^ n := fun n G hG => by
    rw [comp_aeval_apply, comp_aeval_apply, ← aeval_mul_of_isHomogeneous _ _ hG]
    exact congrArg (fun v => aeval v G) (funext hxr)
  refine ⟨h1, fun n G hG => ⟨fun h => ?_, fun h => ?_⟩, fun e y hy => ?_⟩
  · have h3 := h2 n G hG
    rw [h, map_zero] at h3
    exact hl (((mul_eq_zero.1 h3.symm).resolve_right (pow_ne_zero _ hi)).trans (map_zero l).symm)
  · refine hθ _ _ (aeval_mem_of_isHomogeneous 𝒜 hx hG) _ (zero_mem _) ?_
    rw [h2 n G hG, h, map_zero, map_zero, zero_mul]
  · obtain ⟨f, hf⟩ := hq e y hy
    obtain ⟨F, rfl⟩ := hr f
    obtain ⟨n, G, hG, hF⟩ := exists_homogenisation F i
    have hG' : (G * X i ^ e).IsHomogeneous (n + e) := by
      simpa using hG.mul ((isHomogeneous_X K i).pow e)
    refine ⟨n, G * X i ^ e, hG', hθ (N * (n + e)) _ ?_ _ (aeval_mem_of_isHomogeneous 𝒜 hx hG') ?_⟩
    · have h4 := SetLike.mul_mem_graded hy (SetLike.pow_mem_graded n (hx i))
      rwa [show N * e + n • N = N * (n + e) by rw [smul_eq_mul]; ring] at h4
    · rw [map_mul, map_mul, map_mul, h2 n G hG, hF C r h1, hf, map_pow, map_pow, aeval_X, map_pow]
      ring
end GlobalTheory.TorsionZero
