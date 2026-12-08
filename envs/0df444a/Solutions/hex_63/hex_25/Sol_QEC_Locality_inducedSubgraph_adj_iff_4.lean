-- Prove2me | solution 4 for QEC.Locality.inducedSubgraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:30.875178+00:00
-- url     : https://prove2.me/submissions/be6baec8-2cc4-4ea5-ade4-04f198708777

import Mathlib
import Definitions.hex_56.hex_0b.Def_QEC_Locality_Graph_Core
set_option autoImplicit false
open QEC QEC.Locality
universe u
theorem solution {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : ConnectivityGraph ι) (vertices : Finset ι)
    (x y : {i : ι // i ∈ vertices}) :
    (inducedSubgraph G vertices).adjacent x y ↔ G.adjacent x.1 y.1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold inducedSubgraph; try unfold vertices; try unfold adjacent; first | tauto | simp_all | grind | aesop)
