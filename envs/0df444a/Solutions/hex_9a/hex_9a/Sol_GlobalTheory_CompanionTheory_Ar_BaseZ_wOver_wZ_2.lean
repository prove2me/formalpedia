-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BaseZ.wOver_wZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:57.388429+00:00
-- url     : https://prove2.me/submissions/74ef0907-45ed-4904-88bb-51fb420c2070

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_BaseZ_emb_sheet
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BaseZ
variable {k : Type} [CommRing k] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.BaseZ
theorem _root_.solution {p : X ⟶ Sp k} (L : HermLB p) (t : X ⟶ Sp ℤ) (τ : ℤ →+* ℂ) : WOver L.φ (wZ L t τ) := by
  intro σ i y _
  have key : ∀ (σ' : k →+* ℂ) (_ : σ' = σ) (y' : CxPts p σ'), y'.1 = y.1 → (L.φ σ').φ i y' = (L.φ σ).φ i y := by
    rintro σ' rfl y' h
    rw [Subtype.ext h]
  exact key _ (emb_sheet t τ y) _ rfl
end GlobalTheory.CompanionTheory.Ar.BaseZ
