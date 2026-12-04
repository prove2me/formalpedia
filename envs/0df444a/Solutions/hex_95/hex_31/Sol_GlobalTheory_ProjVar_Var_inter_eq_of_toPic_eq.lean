-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.inter_eq_of_toPic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:04:50.856461+00:00
-- url     : https://prove2.me/submissions/4e68725d-f682-4ee1-91a6-a55cbec3fb81

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_c7.hex_14.Thm_GlobalTheory_interNum_congr_cls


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
theorem _root_.solution {Δ : Fin Y.dim → Y.Dv} {L : Fin Y.dim → LB Y.X}
    (hL : ∀ i, (L i).IsLB) (e : ∀ i, toPic (Δ i) = cls (L i) (hL i)) :
    Y.inter Δ = interNum F (structureModule Y.X) L :=
  interNum_congr_cls F _ (fun i => isLB_toLB (Δ i)) hL e
end GlobalTheory.ProjVar.Var
