-- Prove2me | solution 1 for NRR.PrimeSymmetry.toPerm_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:26.360314+00:00
-- url     : https://prove2.me/submissions/0b129a07-4859-4fdb-b645-ff4cc1364713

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
theorem _root_.solution (hp : Nat.Prime p) :
    Function.Injective (PrimeSymmetry.toPerm hp) :=
  (primeSymmetrySubgroup hp).subtype_injective
end PrimeSymmetry
end NRR
