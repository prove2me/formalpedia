-- Prove2me | solution 1 for GlobalTheory.T.chart_frame_base_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:40.694759+00:00
-- url     : https://prove2.me/submissions/6740100f-a4aa-4976-95b1-905610733b27

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHoldsStatement
import Theorems.hex_28.hex_e6.Thm_GlobalTheory_LocM_FrameBase_frameBase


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
theorem _root_.solution : GlobalTheory.LocM.Cht.FrameBaseSt := by
  first | exact @GlobalTheory.LocM.FrameBase.frameBase | exact GlobalTheory.LocM.FrameBase.frameBase | (intros; apply GlobalTheory.LocM.FrameBase.frameBase <;> assumption)
end _root_.GlobalTheory.T
