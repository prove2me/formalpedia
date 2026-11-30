-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.inChart_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:26:50.712913+00:00
-- url     : https://prove2.me/submissions/f727906e-7d89-4d54-8242-f419553d1ebd

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hd : Dominates ξ' ξ f i) (hg' : IsCptGen ξ') {κ : Type} {x : κ → Ω}
    (hcov : ∀ p : Cpt ξ, ∃ c, InChart ξ x c p) (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1) {d : κ} (hd0 : x d ≠ 0)
    (hr : ∀ c, i (x c / x d) ∈ regAt ξ' p') : InChart ξ x d ⟨f p'.1, hp⟩ := by
  obtain ⟨hp2, hreg, hunit⟩ := RegAtDom.regAt_dominates X Ω ξ X' Ω' ξ' f i hd p'
  obtain ⟨c₀, hc₀, hrat⟩ := hcov ⟨f p'.1, hp⟩
  have ha : x d / x c₀ ∈ regAt ξ ⟨f p'.1, hp⟩ := hrat d
  have hu' : unitAt ξ' p' (i (x d / x c₀)) := by
    refine ⟨(map_ne_zero i).2 (div_ne_zero hd0 hc₀), hreg _ ha, ?_⟩
    rw [← map_inv₀, inv_div]
    exact hr c₀
  have hu := hunit hg' _ ha hu'
  refine ⟨hd0, fun c => ?_⟩
  have : x c / x d = x c / x c₀ * (x d / x c₀)⁻¹ := by field_simp
  rw [this]
  exact mul_mem (hrat c) hu.2.2
end GlobalTheory.CompanionTheory.Ar.FlagPull
