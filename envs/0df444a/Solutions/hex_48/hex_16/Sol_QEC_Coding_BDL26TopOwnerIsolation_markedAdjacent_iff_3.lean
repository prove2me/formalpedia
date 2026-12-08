-- Prove2me | solution 3 for QEC.Coding.BDL26TopOwnerIsolation.markedAdjacent_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:16.853924+00:00
-- url     : https://prove2.me/submissions/d8ce4402-b530-49a6-87c6-39826ad1abdf

import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
import Definitions.hex_7e.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_TopOwnerIsolation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26TopOwnerIsolation
open BDL26FiniteTannerSquare BDL26DecodingGraph MultiscaleDecoder
open scoped Classical
theorem solution (M : Finset Node)
    (u v : {w : Node // w ∈ M}) :
    markedAdjacent M u v ↔ graph.adjacent u.val v.val := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold markedAdjacent; try unfold graph.adjacent; try unfold u.val; first | tauto | simp_all | grind | aesop)
