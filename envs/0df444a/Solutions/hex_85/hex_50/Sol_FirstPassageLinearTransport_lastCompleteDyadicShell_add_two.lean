-- Prove2me | solution 1 for FirstPassageLinearTransport.lastCompleteDyadicShell_add_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:36:42.955418+00:00
-- url     : https://prove2.me/submissions/5e9cc916-96ab-4cd1-889e-cbe9135769c5

import Definitions.hex_f0.hex_d9.Def_FirstPassageLinearTransport_SharpJointExceptionalOrders
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Definitions.hex_d3.hex_59.Def_FirstPassageLinearTransport_FixedJointExceptionalOrder
import Theorems.hex_6a.hex_fd.Thm_FirstPassageLinearTransport_lastCompleteDyadicShell_succ


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {X : ℕ} (hX : 4 ≤ X) :
    lastCompleteDyadicShell X + 2 = Nat.log 2 X + 1 := by
  have h := lastCompleteDyadicShell_succ hX
  omega
end FirstPassageLinearTransport
