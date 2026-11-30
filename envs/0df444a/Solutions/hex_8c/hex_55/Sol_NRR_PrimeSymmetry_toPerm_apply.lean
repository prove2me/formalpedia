-- Prove2me | solution 1 for NRR.PrimeSymmetry.toPerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:25.591929+00:00
-- url     : https://prove2.me/submissions/9010b6d1-49fd-41ab-985e-00aaef70a6a3

import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open Equiv
variable {p : ℕ}
namespace NRR
namespace PrimeSymmetry
theorem _root_.solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) :
    PrimeSymmetry.toPerm hp g = (g : Equiv.Perm (Fin p)) := rfl
end PrimeSymmetry
end NRR
