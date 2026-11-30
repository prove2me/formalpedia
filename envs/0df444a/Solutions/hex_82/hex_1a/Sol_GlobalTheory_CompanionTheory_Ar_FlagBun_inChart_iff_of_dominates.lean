-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.inChart_iff_of_dominates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:59:25.372746+00:00
-- url     : https://prove2.me/submissions/4a4af81f-6626-4f57-8aac-4d2558897ba0

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_96.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsCharts
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominates
import Theorems.hex_23.hex_48.Thm_PositivityTheory_Xgp_inChart_iff_inChart_map_of_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
namespace GlobalTheory.CompanionTheory.Ar.FlagBun
theorem _root_.solution : ∀ (X X' : Scheme.{0}) (Ω G : Type) [Field Ω] [Field G] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ξ' : Spec (CommRingCat.of G) ⟶ X') (f : X' ⟶ X) (i : Ω →+* G) (κ : Type) (x : κ → Ω), CoordTie ℤ ξ x → IsCptGen ξ' → GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i → ∀ (p' : Cpt ξ') (c₁ : κ) (h : genPt ξ ⤳ f p'.1), InChart ξ x c₁ ⟨f p'.1, h⟩ ↔ InChart ξ' (fun k => i (x k)) c₁ p' :=
  @PositivityTheory.Xgp.inChart_iff_inChart_map_of_dominates
end GlobalTheory.CompanionTheory.Ar.FlagBun
