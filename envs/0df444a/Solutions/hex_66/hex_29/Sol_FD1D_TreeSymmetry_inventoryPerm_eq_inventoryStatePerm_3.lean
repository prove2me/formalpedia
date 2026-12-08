-- Prove2me | solution 3 for FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:11.409159+00:00
-- url     : https://prove2.me/submissions/f1627df8-df96-4a5c-9256-6700f1b728dc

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
