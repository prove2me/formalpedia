-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.whitGenEqOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:41:48.840097+00:00
-- url     : https://prove2.me/submissions/3f3e528b-9e7e-41e8-bac0-451b00b3ec4b

import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq
import Definitions.hex_99.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_WqMain
import Theorems.hex_1d.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_whitGenEqOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
theorem solution : PositivityTheory.SiegelWeilFormula.Gen.WhitGenEqOf := by
  exact PositivityTheory.SiegelWeilFormula.Gen.WQ.whitGenEqOf
