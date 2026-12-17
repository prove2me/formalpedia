-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.partCharInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:23:01.607545+00:00
-- url     : https://prove2.me/submissions/59226374-8c5f-417d-8d7f-e03835f0b600

import Definitions.hex_a5.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInvOf
import Definitions.hex_6c.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SplitPoint
import Definitions.hex_b7.hex_0d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInvAlt
import Theorems.hex_a4.hex_74.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_finPart
import Theorems.hex_24.hex_57.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_partCharInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution : PartCharInv := PCI.partCharInv_of PCI.finPart
end PositivityTheory.SiegelWeilFormula.Ald
