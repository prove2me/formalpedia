-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.ample_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:07:57.217422+00:00
-- url     : https://prove2.me/submissions/dda75401-64d1-478a-b27e-7134440cd3e0

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_8f.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_iff_of_toPic_eq
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq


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
variable (Y)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart F Y.N i) :
    Y.ample (Y.hyp hi) :=
  (ample_iff_of_toPic_eq Y.isLineBundle_twistingSheafOne (Y.presents_hyp hi).toPic_eq).2 Y.isAmple_projective_O_one
end GlobalTheory.ProjVar.Var
