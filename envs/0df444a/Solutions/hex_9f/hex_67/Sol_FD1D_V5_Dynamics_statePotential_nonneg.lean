-- Prove2me | solution 1 for FD1D.V5.Dynamics.statePotential_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:10:04.095416+00:00
-- url     : https://prove2.me/submissions/e2138349-8efa-406a-bae1-b2b1c430dabd

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_1a.hex_26.Thm_FD1D_globalHarmonicPotential_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ statePotential a x :=
  globalHarmonicPotential_nonneg (by linarith : 0 < a / 2)
end FD1D.V5.Dynamics
