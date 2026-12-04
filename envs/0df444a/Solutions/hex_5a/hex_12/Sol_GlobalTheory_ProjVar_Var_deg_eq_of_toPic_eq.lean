-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.deg_eq_of_toPic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:05:00.260121+00:00
-- url     : https://prove2.me/submissions/94e00d65-0380-4e66-acba-230de82e08bd

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_e5.hex_bc.Thm_GlobalTheory_interNumRed_one_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (C : Y.Cl) {Δ : Y.Dv} {L : LB Y.X} (hL : L.IsLB)
    (e : toPic Δ = cls L hL) : Y.deg C Δ = interNumRed F C ![L] :=
  interNumRed_one_congr (isLB_toLB Δ) hL e C
end GlobalTheory.ProjVar.Var
