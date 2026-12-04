-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.automorphy_first_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:49:45.974663+00:00
-- url     : https://prove2.me/submissions/1889b6b1-8a60-4687-9808-0e29e5df9fdb

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Theorems.hex_7a.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_det_ne_zero_of_im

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
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (g : GR n) : (u1 (mR g)).det ≠ 0 := fun h0 =>
  automorphy_det_ne_zero_of_im g Complex.I (by norm_num [Complex.ext_iff]) (by rw [u1] at h0; exact h0)
end PositivityTheory.SiegelWeilFormula.KLI
