-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.reference_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:05.819548+00:00
-- url     : https://prove2.me/submissions/45f3e668-6610-4413-a652-d74417b1728e

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model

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
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.reference (g • x) = g • M.reference x :=
  M.reference_equivariant g x
end NRR.PrimeConfigurationModel
