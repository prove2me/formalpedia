-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.holoOn_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:00.805135+00:00
-- url     : https://prove2.me/submissions/961193c7-2150-4621-ba4e-d488e8217b99

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {U : Set X} {f g : X → ℂ} (hf : A.HoloOn U f) (hg : A.HoloOn U g) (h0 : ∀ y ∈ U, g y ≠ 0) :
    A.HoloOn U (fun y => f y / g y) := fun j z hz => (hf j z hz).div (hg j z hz) (h0 _ hz.2)
end PositivityTheory.Xgp.c_bm_exists_boundary
