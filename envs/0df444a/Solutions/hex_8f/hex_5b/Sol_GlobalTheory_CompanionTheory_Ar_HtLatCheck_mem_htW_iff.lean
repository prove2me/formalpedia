-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.mem_htW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:04.032955+00:00
-- url     : https://prove2.me/submissions/efd3da06-05db-42dd-b107-22b9ea4193b6

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Theorems.hex_ed.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_eigSp_of_mem_htW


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
theorem _root_.solution (𝔡 : Ideal O) (q : Cpt ξ) (e : E) :
    e ∈ M.htW L n ρ σ 𝔡 q ↔ e ∈ eigSp ρ σ ∧ ∀ d ∈ 𝔡, σ d • e ∈ M.htDual L n ρ σ q := by
  refine ⟨fun he => ⟨M.mem_eigSp_of_mem_htW L n ρ σ 𝔡 he, ?_⟩, fun h => Submodule.subset_span h⟩
  induction he using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => intro d _; simp
  | add x y _ _ hx hy => intro d hd; rw [smul_add]; exact Submodule.add_mem _ (hx d hd) (hy d hd)
  | smul c x _ hx =>
    intro d hd
    have : σ d • (c • x) = c • (σ d • x) := by
      show σ d • ((c : Ω) • x) = (c : Ω) • (σ d • x)
      exact smul_comm _ _ _
    rw [this]; exact Submodule.smul_mem _ c (hx d hd)
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
