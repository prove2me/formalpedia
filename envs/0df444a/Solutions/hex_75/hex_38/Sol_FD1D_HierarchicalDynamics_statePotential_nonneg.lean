-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.statePotential_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:35:41.429915+00:00
-- url     : https://prove2.me/submissions/057254fc-999c-44ba-8a7e-9daa7e3b966f

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_1a.hex_26.Thm_FD1D_globalHarmonicPotential_nonneg


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ statePotential a x :=
  globalHarmonicPotential_nonneg ha
end FD1D.HierarchicalDynamics
