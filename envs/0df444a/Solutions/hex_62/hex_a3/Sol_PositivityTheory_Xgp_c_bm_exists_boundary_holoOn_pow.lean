-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.holoOn_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:04.909513+00:00
-- url     : https://prove2.me/submissions/c7eb4c4b-4b85-4723-b8b9-b6e2f9a44a25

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
theorem _root_.solution {U : Set X} {f : X → ℂ} (hf : A.HoloOn U f) (m : ℕ) : A.HoloOn U (fun y => f y ^ m) :=
  fun j z hz => (hf j z hz).pow m
end PositivityTheory.Xgp.c_bm_exists_boundary
