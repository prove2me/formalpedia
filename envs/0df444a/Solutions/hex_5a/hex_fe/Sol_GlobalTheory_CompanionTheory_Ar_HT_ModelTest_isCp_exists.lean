-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.ModelTest.isCp_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:32.944924+00:00
-- url     : https://prove2.me/submissions/43bfdd3c-77a6-4c12-a713-0aff907303c1

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ModelTest
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace GlobalTheory.CompanionTheory.Ar.HT.ModelTest
theorem _root_.solution (p : ℕ) (hp : p ≠ 0) : ∃ κ : ℂ, IsCp p κ := by
  by_cases h2 : p = 2
  · refine ⟨4, ?_⟩
    unfold GlobalTheory.CompanionTheory.Ar.HT.IsCp
    simp [h2]
  · refine ⟨Complex.exp (2 * Real.pi * Complex.I / p) - 1, ?_⟩
    unfold GlobalTheory.CompanionTheory.Ar.HT.IsCp
    rw [if_neg h2]
    exact ⟨_, Complex.isPrimitiveRoot_exp p hp, rfl⟩
end GlobalTheory.CompanionTheory.Ar.HT.ModelTest
