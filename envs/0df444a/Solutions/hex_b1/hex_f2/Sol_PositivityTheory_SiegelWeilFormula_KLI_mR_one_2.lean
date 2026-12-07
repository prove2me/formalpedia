-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KLI.mR_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:47.536296+00:00
-- url     : https://prove2.me/submissions/08b70d8b-b91d-4da6-b66b-45b21cd76469

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
theorem solution : mR (1 : GR n) = 1 := by 
  first | rfl | exact map_one _
