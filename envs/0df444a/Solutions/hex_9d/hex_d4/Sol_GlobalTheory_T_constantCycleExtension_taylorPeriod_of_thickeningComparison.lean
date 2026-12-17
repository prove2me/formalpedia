-- Prove2me | solution 1 for GlobalTheory.T.constantCycleExtension_taylorPeriod_of_thickeningComparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:16.794484+00:00
-- url     : https://prove2.me/submissions/03c1dcc0-aae7-464f-ae49-22cb9724e299

import Mathlib
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCycleExtensionTaylorPeriodOfThickeningCo
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCycleExtensionTaylorPeriodOfThickeningCoStatement
import Theorems.hex_58.hex_17.Thm_GlobalTheory_AnPer_pTaylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.AnPer.PTaylor := by
  first | exact @GlobalTheory.AnPer.pTaylor | exact GlobalTheory.AnPer.pTaylor | (intros; apply GlobalTheory.AnPer.pTaylor <;> assumption)
end _root_.GlobalTheory.T
