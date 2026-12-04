-- Prove2me | solution 1 for GlobalTheory.T.thetaModels_eq_coverDiscreteSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:56.419399+00:00
-- url     : https://prove2.me/submissions/5737116c-f14a-40b8-9f22-6d0db7f1293a

import Mathlib
import Definitions.hex_a5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeries
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_af.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeriesStatement
import Theorems.hex_99.hex_a7.Thm_GlobalTheory_modelsAreCoverSeries_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D := by
  first | exact @GlobalTheory.modelsAreCoverSeries_of_hypotheses | exact GlobalTheory.modelsAreCoverSeries_of_hypotheses | (intros; apply GlobalTheory.modelsAreCoverSeries_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
