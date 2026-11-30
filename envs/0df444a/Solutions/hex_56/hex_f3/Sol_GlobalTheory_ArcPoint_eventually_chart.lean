-- Prove2me | solution 1 for GlobalTheory.ArcPoint.eventually_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:36.468419+00:00
-- url     : https://prove2.me/submissions/305c54ad-cf93-4748-b6d5-f5d2f27fff0b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_32.hex_82.Thm_GlobalTheory_ArcPoint_add_mem_sumRing
import Theorems.hex_fb.hex_74.Thm_GlobalTheory_ArcPoint_mul_mem_sumRing
import Theorems.hex_05.hex_1e.Thm_GlobalTheory_ArcPoint_mem_sumRing_coe
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a4.hex_84.Thm_GlobalTheory_GlobalFunctions_isIso_app
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_ProperFunctions_isIso_app
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution {Z : Scheme.{0}} {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] (t : Z ⟶ Sp F) (k : Sp R ⟶ Z) [IsOpenImmersion k]
    (hk : k ≫ t = spMap (algebraMap F R)) (φ : R →+* ℂ⸨X⸩) (σ : F →+* ℂ)
    (hφ : ∀ x, φ (algebraMap F R x) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (σ x)))
    (z : ℂ → (Sp ℂ ⟶ Z)) (hzt : ∀ᶠ w in upI, z w ≫ t = spMap σ)
    (hz : ∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ k.opensRange)
    (hf : ∀ f : Γ(Z, k.opensRange), ∀ᶠ w in upI,
      (valR (spMap φ ≫ k) k.opensRange f, valR (z w) k.opensRange f) ∈ sumRing w) :
    ∀ᶠ w in upI, ∃ ψ : R →+* ℂ, spMap ψ ≫ k = z w ∧ (∀ x, ψ (algebraMap F R x) = σ x) ∧
      ∀ f, (φ f, ψ f) ∈ sumRing w := by
  have e : ⊤ ≤ k ⁻¹ᵁ k.opensRange := k.preimage_opensRange.ge
  have hsurj : ∀ r : R, ∃ f : Γ(Z, k.opensRange), ∀ {C : Type} [CommRing C] (ψ : R →+* C),
      valR (spMap ψ ≫ k) k.opensRange f = ψ r := by
    intro r
    have hiso : IsIso (k.appLE k.opensRange ⊤ e) := by
      have := k.isIso_app k.opensRange le_rfl
      rw [Scheme.Hom.appLE]
      have : IsIso (homOfLE e) := (isIso_iff_of_thin _).2 ⟨homOfLE le_top⟩
      infer_instance
    obtain ⟨f, hf⟩ := (asIso (k.appLE k.opensRange ⊤ e)).commRingCatIsoToRingEquiv.surjective
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
    refine ⟨f, fun ψ => ?_⟩
    rw [← valR_appLE _ k e (le_preimage_top _)]
    exact (congrArg (valR (spMap ψ) ⊤) hf).trans (valR_specMap (CommRingCat.ofHom ψ) r)
  choose sec hsec using hsurj
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := F) (A := R)
  filter_upwards [hzt, hz, (eventually_all_finset S).2 fun r _ => hf (sec r)] with w h1 h2 h3
  have hr : Set.range (z w) ⊆ Set.range k := by
    rintro _ ⟨q, rfl⟩
    exact h2 (x := q) trivial
  let ψ : R →+* ℂ := (Spec.preimage (IsOpenImmersion.lift k (z w) hr)).hom
  have hψ : spMap ψ ≫ k = z w := by
    rw [← IsOpenImmersion.lift_fac k (z w) hr]
    congr 1
    exact Spec.map_preimage _
  have hσ : ∀ x, ψ (algebraMap F R x) = σ x := by
    rw [← hψ, Category.assoc, hk, ← Spec.map_comp] at h1
    exact fun x => congrArg (fun a => a.hom x) (Spec.map_injective h1)
  refine ⟨ψ, hψ, hσ, fun f => ?_⟩
  have hf' : f ∈ Algebra.adjoin F (S : Set R) := hS.ge Algebra.mem_top
  induction hf' using Algebra.adjoin_induction with
  | mem r hr' =>
    have := h3 r hr'
    rwa [← hψ, hsec, hsec] at this
  | algebraMap x =>
    rw [hφ, hσ]
    exact mem_sumRing_coe.2 (hasSum_C _ _)
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact add_mem_sumRing ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    exact mul_mem_sumRing ha hb
end GlobalTheory.ArcPoint
