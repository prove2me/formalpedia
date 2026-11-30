-- Prove2me | solution 1 for FD1D.V5.Dynamics.selectedDeletedLeaf_eq_selectedIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:52:20.840553+00:00
-- url     : https://prove2.me/submissions/f00773da-9511-4f02-9121-94a6bbe31246

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Theorems.hex_5d.hex_0f.Thm_FD1D_V5_Dynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_a2.hex_f2.Thm_FD1D_SupplyConfiguration_selectedSupplyIndex_leaf_of_ne_zero
import Theorems.hex_a4.hex_e0.Thm_FD1D_SupplyConfiguration_supports_of_deletionRule
import Theorems.hex_f7.hex_cc.Thm_FD1D_V5_Transport_stateDyadicMass_leafMass_eq_deletionRule


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu0 : u ≠ 0) :
    selectedDeletedLeaf a C fallback u =
      (stateDyadicMass a C.countState).selectedIndex u := by
  apply C.selectedSupplyIndex_leaf_of_ne_zero
    (stateDyadicMass a C.countState)
    (stateDyadicMass_isProbability a ha hm C.countState)
    (C.supports_of_deletionRule
      (stateDyadicMass a C.countState)
      (deletionRule a ha hm)
      (stateDyadicMass_leafMass_eq_deletionRule
        a ha hm C.countState))
    fallback hu hu0
end FD1D.V5.Dynamics
