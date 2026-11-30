-- Prove2me | solution 1 for NRR.coordinateMean_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:05.346134+00:00
-- url     : https://prove2.me/submissions/22c54378-bd37-4ab6-b50b-8e042e93d2d3

import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {n : ℕ}
namespace NRR
theorem _root_.solution
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    coordinateMean hn (fun i => v (σ.symm i)) = coordinateMean hn v := by
  rw [coordinateMean_apply, coordinateMean_apply, Equiv.sum_comp]
end NRR
