-- Prove2me | solution 1 for GlobalTheory.T.transfer_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:47:31.70759+00:00
-- url     : https://prove2.me/submissions/5e5d319f-ce3c-4075-b95a-4687ce3c14f4

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_c8.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatementStatement
import Theorems.hex_ca.hex_1c.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_transfer
import Theorems.hex_d5.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_transfer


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
theorem _root_.solution : PositivityTheory.RgDs.K.Transfer := by
  first | exact @GlobalTheory.CompanionTheory.RgKeyTransfer.transfer | exact GlobalTheory.CompanionTheory.RgKeyTransfer.transfer | (intros; apply GlobalTheory.CompanionTheory.RgKeyTransfer.transfer <;> assumption)
end _root_.GlobalTheory.T
