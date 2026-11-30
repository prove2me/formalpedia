-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:35.177663+00:00
-- url     : https://prove2.me/submissions/2075024f-576c-4536-bbe0-c74aa8b7292c

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre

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
namespace GlobalTheory.CompanionTheory.Ar.HT.ModelTest
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {p : ℕ} (hp : p.Prime) {κ : Ω} (h : IsCp p κ) : κ ≠ 0 := by
  unfold GlobalTheory.CompanionTheory.Ar.HT.IsCp at h
  split_ifs at h with h2
  · rw [h]
    norm_num
  · obtain ⟨ζ, hζ, rfl⟩ := h
    exact sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
end GlobalTheory.CompanionTheory.Ar.HT.ModelTest
