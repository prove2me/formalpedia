-- Prove2me | solution 1 for GlobalTheory.lbIso_lbPow_finPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:10.227679+00:00
-- url     : https://prove2.me/submissions/20d535d4-c412-4967-9bc8-d0b0b68b8b40

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (hL : L.IsLB) (f : Y ⟶ X) (n : ℕ) :
    LBIso (lbPow (L.pull f) n) (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)) := lbIso_of_chartPull (chartPullPowFin L f n) (LB.isLB_linComb hL _ _)
end GlobalTheory
