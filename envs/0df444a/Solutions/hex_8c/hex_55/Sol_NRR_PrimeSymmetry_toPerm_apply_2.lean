-- Prove2me | solution 2 for NRR.PrimeSymmetry.toPerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:15.379488+00:00
-- url     : https://prove2.me/submissions/1cfa5b21-71bc-4139-a247-fe010592a9d2

import Mathlib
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
theorem solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) :
    PrimeSymmetry.toPerm hp g = (g : Equiv.Perm (Fin p)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Equiv.Perm; first | rfl | simp_all | ring | omega | grind | aesop)
