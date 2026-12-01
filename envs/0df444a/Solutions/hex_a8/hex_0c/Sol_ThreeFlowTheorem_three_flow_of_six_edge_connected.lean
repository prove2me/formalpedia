-- Prove2me | solution 1 for ThreeFlowTheorem.three_flow_of_six_edge_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:56:27.67315+00:00
-- url     : https://prove2.me/submissions/8db02340-0610-4142-b4d6-e333d5ef9e18

module
public import Mathlib
public import Definitions.hex_fa.hex_19.Def_ThreeFlowLib_ThreeFlow
public import Definitions.hex_85.hex_1b.Def_ThreeFlowLib_Solution
public import Theorems.hex_3e.hex_41.Thm_ThreeFlow_three_flow_of_six_edge_connected


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ThreeFlowTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace ThreeFlowTheorem
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ℤ, IsNowhereZeroFlow G 3 φ :=
  ThreeFlow.three_flow_of_six_edge_connected G hG
end ThreeFlowTheorem
