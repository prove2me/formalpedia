-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.augmentedReference_left_mem_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:42:54.2867+00:00
-- url     : https://prove2.me/submissions/3c24ec00-5925-49cd-af7b-ae87cda11de3

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference
import Theorems.hex_d0.hex_ba.Thm_NRR_PrimeConfigurationModel_abs_scaledReference_lt_half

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
    (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.augmentedReference (x, SignedInterval.left) ∈ negativeOrthant p := by
  intro i
  have h := M.abs_scaledReference_lt_half x i
  rw [abs_lt] at h
  change M.scaledReference x i + (-1 : ℝ) < 0
  linarith
end NRR.PrimeConfigurationModel
