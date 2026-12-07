-- Prove2me | solution 2 for FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:21:34.720236+00:00
-- url     : https://prove2.me/submissions/8af1d3cf-f08a-46d9-ae88-dff823b27d1c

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
theorem solution
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) :
    inventoryPerm (m := m) e = inventoryStatePerm (m := m) e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
