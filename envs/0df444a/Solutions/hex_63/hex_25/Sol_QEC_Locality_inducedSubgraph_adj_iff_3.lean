-- Prove2me | solution 3 for QEC.Locality.inducedSubgraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:05.213469+00:00
-- url     : https://prove2.me/submissions/0db10b4e-64d2-4c9e-9b4c-8f2d752673e6

import Mathlib
import Definitions.hex_56.hex_0b.Def_QEC_Locality_Graph_Core
set_option autoImplicit false
open QEC QEC.Locality
universe u
theorem solution {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : ConnectivityGraph ι) (vertices : Finset ι)
    (x y : {i : ι // i ∈ vertices}) :
    (inducedSubgraph G vertices).adjacent x y ↔ G.adjacent x.1 y.1 := by 
  first | exact Iff.rfl | rfl | simp
