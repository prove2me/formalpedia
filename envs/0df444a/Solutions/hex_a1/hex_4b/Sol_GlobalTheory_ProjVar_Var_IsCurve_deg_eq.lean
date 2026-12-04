-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.IsCurve.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:11:40.806489+00:00
-- url     : https://prove2.me/submissions/00d5b4fa-b967-4578-b4fd-1bce19148d62

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_ProjVar_Var_deg_eq
import Theorems.hex_d6.hex_38.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_neg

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
open GlobalTheory.ProjVar.Var.IsCurve
variable {C : Y.Cl} (hC : Y.IsCurve C)
include hC
namespace GlobalTheory.ProjVar.Var.IsCurve
theorem _root_.solution (Δ : Y.Dv) : Y.deg C Δ = Y.chiOn C Δ - Y.chiOn C 0 := by
  have := Y.deg_eq C (-Δ)
  rw [hC.deg_neg, neg_neg] at this
  omega
end GlobalTheory.ProjVar.Var.IsCurve
