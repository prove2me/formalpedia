-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.abs_reference_le_l1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:31:18.545613+00:00
-- url     : https://prove2.me/submissions/b4c5c99d-ba79-419d-ae46-1c6e5d1cce1e

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp) (x : M.Point) (i : Fin p) :
    |M.reference x i| ≤ M.referenceL1 x := by
  unfold referenceL1
  exact Finset.single_le_sum (fun j _ => abs_nonneg (M.reference x j))
    (Finset.mem_univ i)
end NRR.PrimeConfigurationModel
