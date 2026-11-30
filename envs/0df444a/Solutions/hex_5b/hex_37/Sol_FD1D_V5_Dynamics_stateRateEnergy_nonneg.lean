-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateRateEnergy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:30:39.32581+00:00
-- url     : https://prove2.me/submissions/05ebf071-4878-44bd-9876-f0037fb16dc7

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Theorems.hex_cd.hex_0d.Thm_FD1D_nodeMass_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m) (d : ℕ) :
    0 ≤ stateRateEnergy a x d := by
  unfold stateRateEnergy hazardEnergy weightedLevel
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (nodeMass_nonneg d v) (sq_nonneg _)
end FD1D.V5.Dynamics
