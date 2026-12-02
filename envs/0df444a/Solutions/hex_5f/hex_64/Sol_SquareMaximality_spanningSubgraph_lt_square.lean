-- Prove2me | solution 1 for SquareMaximality.spanningSubgraph_lt_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:28:01.400914+00:00
-- url     : https://prove2.me/submissions/8b74e17a-c939-4ffb-8aa1-362ceb26f918

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_0c.hex_e6.Thm_SquareMaximality_paper_spanningSubgraph_lt_square


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hconn : G.Connected)
    (hproper : G < inducedGrid S) :
    treeCount G < tauRect n n :=
  paper_spanningSubgraph_lt_square
    hn S hcard G hconn hproper
end SquareMaximality
