-- Prove2me | solution 1 for GlobalTheory.T.trace_dual_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:51.208368+00:00
-- url     : https://prove2.me/submissions/3b411baf-3a16-463a-b98e-1d54838345a7

import Mathlib
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_9d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlaceStatement
import Theorems.hex_e8.hex_15.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_traceDualAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.TraceDualAt := by
  first | exact @GlobalTheory.CompanionTheory.Gunr.TraceDual.traceDualAt | exact GlobalTheory.CompanionTheory.Gunr.TraceDual.traceDualAt | (intros; apply GlobalTheory.CompanionTheory.Gunr.TraceDual.traceDualAt <;> assumption)
end _root_.GlobalTheory.T
