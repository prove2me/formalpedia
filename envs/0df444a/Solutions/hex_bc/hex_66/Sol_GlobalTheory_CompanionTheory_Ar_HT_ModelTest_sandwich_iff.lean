-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.ModelTest.sandwich_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:14.873135+00:00
-- url     : https://prove2.me/submissions/ac318af5-1526-4216-813b-03433ffc80b8

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Theorems.hex_9a.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_omP_le
import Theorems.hex_91.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_dR_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ModelTest
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
namespace GlobalTheory.CompanionTheory.Ar.HT.ModelTest
theorem _root_.solution (p : ℕ) (κ : Ω) : Sandwich 𝔐 p κ ↔ ∀ q, InFibre 𝔐.ξ p q → κ ∈ regAt 𝔐.ξ q ∧
    (∀ w ∈ 𝔐.M.omLat q, κ • w ∈ omP 𝔐 p q) ∧
    ∀ s, ∀ e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) q, κ • e ∈ 𝔐.dR s q := by
  unfold GlobalTheory.CompanionTheory.Ar.HT.Sandwich
  constructor
  · intro h q hq
    obtain ⟨h1, -, h3, h4⟩ := h q hq
    exact ⟨h1, h3, fun s => (h4 s).2⟩
  · intro h q hq
    obtain ⟨h1, h3, h4⟩ := h q hq
    exact ⟨h1, omP_le 𝔐 p q, h3, fun s => ⟨dR_le 𝔐 p s q, h4 s⟩⟩
end GlobalTheory.CompanionTheory.Ar.HT.ModelTest
