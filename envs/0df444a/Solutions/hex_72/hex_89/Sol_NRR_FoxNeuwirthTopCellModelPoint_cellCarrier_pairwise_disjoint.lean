-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.cellCarrier_pairwise_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:44:43.431142+00:00
-- url     : https://prove2.me/submissions/55e16cf5-caf1-41e8-911d-50deb6da8b45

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
theorem _root_.solution
    {c d : FoxNeuwirthTopCell p} (hcd : c ≠ d) :
    Disjoint (cellCarrier c) (cellCarrier d) := by
  rw [Set.disjoint_left]
  intro z hzc hzd
  change z.1 = c at hzc
  change z.1 = d at hzd
  exact hcd (hzc.symm.trans hzd)
end NRR.FoxNeuwirthTopCellModelPoint
