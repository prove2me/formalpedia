-- Prove2me | solution 1 for FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:55:30.974019+00:00
-- url     : https://prove2.me/submissions/0e43c08e-4fc8-421d-a55e-3b502377cbd8

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) :
    inventoryPerm (m := m) e = inventoryStatePerm (m := m) e := by
  apply Equiv.ext
  intro x
  apply InventoryState.ext
  intro i
  rfl
end FD1D.TreeSymmetry
