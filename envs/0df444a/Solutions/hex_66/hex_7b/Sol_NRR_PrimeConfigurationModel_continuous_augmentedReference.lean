-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.continuous_augmentedReference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:42:47.765256+00:00
-- url     : https://prove2.me/submissions/68f51076-76d4-4cde-8e5c-456827c79553

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
import Theorems.hex_63.hex_e6.Thm_NRR_SignedInterval_continuous_coord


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
theorem _root_.solution (M : PrimeConfigurationModel hp) :
    Continuous M.augmentedReference := by
  unfold augmentedReference
  exact continuous_pi fun i =>
    ((continuous_apply i).comp
      (continuous_induced_dom.comp (M.scaledReference.continuous.comp continuous_fst))).add
      (SignedInterval.continuous_coord.comp continuous_snd)
end NRR.PrimeConfigurationModel
