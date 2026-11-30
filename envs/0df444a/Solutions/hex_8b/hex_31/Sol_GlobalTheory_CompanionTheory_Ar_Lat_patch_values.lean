-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lat.patch_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:26.598867+00:00
-- url     : https://prove2.me/submissions/6e842116-89f3-49ca-a199-aa481ebdd5e4

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
import Definitions.hex_51.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticePatchAtPrimes
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_not
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_unique
import Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_inFibre_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
namespace Lat
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type)
    [AddCommGroup E] [Module Ω E] (S : Finset ℕ) (L₀ : Lat ξ E) (Lp : ℕ → Lat ξ E) (q : Cpt ξ), (∀ p ∈ S, p.Prime) →
    ((∀ p ∈ S, ¬ InFibre ξ p q) → Lat.patch S L₀ Lp q = L₀ q) ∧
      ∀ p ∈ S, InFibre ξ p q → Lat.patch S L₀ Lp q = Lp p q := by
  intro X Ω _ ξ E _ _ S L₀ Lp q hS
  exact ⟨fun h => Lat.patch_of_not S L₀ Lp h, fun p hp h => Lat.patch_of_unique S L₀ Lp hp h
    fun p' hp' h' => inFibre_unique (hS p hp) (hS p' hp') h h'⟩
end Lat
end GlobalTheory.CompanionTheory.Ar
