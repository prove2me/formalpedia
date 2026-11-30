-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.htW_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:11.263094+00:00
-- url     : https://prove2.me/submissions/9c44c7fc-9fe7-497e-91f3-ee82a137c3f3

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Theorems.hex_8f.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_mem_htW_iff
import Theorems.hex_c4.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_eigSp_of_mem_htDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) (L : LB G.left) (n : ℕ) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.HtLatCheck
theorem _root_.solution (d : O) (hd : σ d ≠ 0) (q : Cpt ξ) (hσ : ∀ a, σ a ∈ regAt ξ q) :
    M.htW L n ρ σ (Ideal.span {d}) q = (M.htDual L n ρ σ).scale (σ d)⁻¹ q := by
  ext e
  rw [mem_htW_iff]
  constructor
  · rintro ⟨-, h⟩
    refine Submodule.mem_map.2 ⟨σ d • e, h d (Ideal.mem_span_singleton_self d), ?_⟩
    simp [smul_smul, inv_mul_cancel₀ hd]
  · intro h
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 h
    have hue := M.mem_eigSp_of_mem_htDual L n ρ σ hu
    refine ⟨(eigSp ρ σ).smul_mem _ hue, fun a ha => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : σ (b * d) • ((σ d)⁻¹ • u) = (⟨σ b, hσ b⟩ : regAt ξ q) • u := by
      show _ = σ b • u
      rw [smul_smul, map_mul, mul_inv_cancel_right₀ hd]
    show σ (b * d) • ((σ d)⁻¹ • u) ∈ _
    rw [this]; exact Submodule.smul_mem _ _ hu
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
