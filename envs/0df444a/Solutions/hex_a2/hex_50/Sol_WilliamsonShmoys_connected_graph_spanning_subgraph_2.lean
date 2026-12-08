-- Prove2me | solution 2 for WilliamsonShmoys.connected_graph_spanning_subgraph
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:56:55.685763+00:00
-- url     : https://prove2.me/submissions/c95dee7d-dda4-40d2-b225-8e9e36ee5687

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
theorem solution
    {V : Type} [Fintype V]
    (H : SimpleGraph V)
    (hH : H.Connected) :
    ∃ T : SimpleGraph V,
      T.Connected ∧
      (∀ u v, T.Adj u v → H.Adj u v) := by 
  first | rfl | trivial | tauto
