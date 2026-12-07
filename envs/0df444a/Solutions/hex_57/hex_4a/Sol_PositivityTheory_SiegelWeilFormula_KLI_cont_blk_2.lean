-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KLI.cont_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:45.37593+00:00
-- url     : https://prove2.me/submissions/87f7090c-9ca0-4c51-8c81-9b78044055f4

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
theorem solution (f g : Fin n → Fin n ⊕ Fin n) : Continuous fun M : M2 n => (Matrix.of fun i j => M (f i) (g j)) := by 
  exact continuous_pi fun i => continuous_pi fun j => (continuous_apply (g j)).comp (continuous_apply (f i))
