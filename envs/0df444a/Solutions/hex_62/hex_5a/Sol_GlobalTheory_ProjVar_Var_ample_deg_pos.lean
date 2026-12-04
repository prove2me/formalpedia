-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.ample.deg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:15.433904+00:00
-- url     : https://prove2.me/submissions/84761091-0c9e-4542-b65e-875d3d058632

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane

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
variable {Δ A B : Y.Dv} {L : LB Y.X}
namespace GlobalTheory.ProjVar.Var
namespace ample
theorem _root_.solution (h : Y.ample A) {C : Y.Cl} (hC : Y.IsCurve C) : 0 < Y.deg C A :=
  IsAmpleLB.interNumRed_pos h ((Y.isCurve_iff C).1 hC)
end ample
end GlobalTheory.ProjVar.Var
