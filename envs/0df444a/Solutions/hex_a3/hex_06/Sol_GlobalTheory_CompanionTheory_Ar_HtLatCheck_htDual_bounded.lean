-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.htDual_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:51.674325+00:00
-- url     : https://prove2.me/submissions/32077a84-cee4-46b7-b4dc-887993316f2c

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Theorems.hex_e2.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_htDual_iff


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
theorem _root_.solution (q : Cpt ξ) (hn : ∀ w ∈ M.omLat q, n • w ∈ M.htOm L n q) {e : E}
    (he : e ∈ M.htDual L n ρ σ q) {w : Module.Dual Ω E} (hw : w ∈ M.omLat q) : w (n • e) ∈ regAt ξ q := by
  have := ((M.mem_htDual_iff L n ρ σ q e).1 he).2 _ (hn w hw)
  simpa using this
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
