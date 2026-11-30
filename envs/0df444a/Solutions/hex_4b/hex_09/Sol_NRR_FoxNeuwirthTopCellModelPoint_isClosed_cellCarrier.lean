-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.isClosed_cellCarrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:44:04.358298+00:00
-- url     : https://prove2.me/submissions/3300f14e-6f1f-4dfd-ac32-1f14b4875d42

import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ}
open NRR.FoxNeuwirthTopCellModelPoint
namespace NRR.FoxNeuwirthTopCellModelPoint
theorem _root_.solution (c : FoxNeuwirthTopCell p) :
    IsClosed (cellCarrier c) := by
  exact isClosed_eq (continuous_fst) continuous_const
end NRR.FoxNeuwirthTopCellModelPoint
