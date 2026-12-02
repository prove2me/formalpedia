-- Prove2me | solution 1 for SquareMaximality.tauRect_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:40.103872+00:00
-- url     : https://prove2.me/submissions/bf50e968-2673-422c-84b5-3976b61805d6

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution (r s : ℕ) : tauRect r s = tauRect s r := by
  unfold tauRect tau
  exact treeCount_congr (rectangleSwapIso r s)
end SquareMaximality
