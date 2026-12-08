-- Prove2me | solution 3 for QEC.Coding.BDL26ConnectedSetCounting.graph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:50.730482+00:00
-- url     : https://prove2.me/submissions/144ae479-6efc-4f7d-bce8-c030250aa36a

import Definitions.hex_90.hex_d4.Def_QEC_Locality_Graph_ConnectedSetCounting
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_ConnectedSetCounting
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ConnectedSetCounting
open Classical MultiscaleDecoder BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26GraphQuantitativeBounds
theorem solution (S : OddScale) (depth : Nat) (u v : (decodingGraph S depth).Node) :
    (graph S depth).Adj u v ↔ (decodingGraph S depth).adjacent u v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold graph; try unfold depth; try unfold Adj; first | tauto | simp_all | grind | aesop)
