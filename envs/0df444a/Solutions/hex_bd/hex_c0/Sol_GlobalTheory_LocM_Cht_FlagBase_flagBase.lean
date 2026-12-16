-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.FlagBase.flagBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:33:17.832664+00:00
-- url     : https://prove2.me/submissions/3ac0c043-87e3-4558-987d-d97cfc2c8c6f

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHoldsStatement
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Theorems.hex_aa.hex_79.Thm_GlobalTheory_LocM_Cht_FlagBase_flagBase_of
import Theorems.hex_70.hex_44.Thm_GlobalTheory_T_chart_frame_base_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.FlagBase
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.LocM.Cht.FlagBase
theorem _root_.solution : FlagBaseSt := flagBase_of GlobalTheory.T.chart_frame_base_holds
end GlobalTheory.LocM.Cht.FlagBase
