-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.action_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:05.425117+00:00
-- url     : https://prove2.me/submissions/c3b92b31-ebd9-4956-bfb8-fef221a20f1e

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Theorems.hex_57.hex_24.Thm_NRR_PrimeConfigurationModel_smul_eq_self_imp
import Theorems.hex_1d.hex_6a.Thm_NRR_Config_smul_eq_self_imp


set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction
namespace NRR.PrimeConfigurationModel
theorem _root_.solution (M : PrimeConfigurationModel hp) :
    ∀ {g : PrimeSymmetry hp} {x : M.Point}, g • x = x → g = 1 := by
  intro g x h
  exact M.smul_eq_self_imp g x h
end NRR.PrimeConfigurationModel
