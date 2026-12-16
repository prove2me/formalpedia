-- Prove2me | solution 1 for GlobalTheory.T.chart_roots_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:42.946482+00:00
-- url     : https://prove2.me/submissions/1cd41977-6f7a-421e-8790-dd5e5e8e9ae8

import Mathlib
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHolds
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_LocM_RootsPrescribe_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LocM.Cht.RootsSt := by
  first | exact @GlobalTheory.LocM.RootsPrescribe.roots | exact GlobalTheory.LocM.RootsPrescribe.roots | (intros; apply GlobalTheory.LocM.RootsPrescribe.roots <;> assumption)
end _root_.GlobalTheory.T
