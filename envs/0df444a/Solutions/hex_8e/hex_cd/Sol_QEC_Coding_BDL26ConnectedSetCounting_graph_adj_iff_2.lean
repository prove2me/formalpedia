-- Prove2me | solution 2 for QEC.Coding.BDL26ConnectedSetCounting.graph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:10:21.250823+00:00
-- url     : https://prove2.me/submissions/569f57b9-ad8b-423c-97d8-bf8be5f05624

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
  exact Iff.rfl
