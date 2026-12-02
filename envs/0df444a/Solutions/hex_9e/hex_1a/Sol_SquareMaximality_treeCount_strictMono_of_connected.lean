-- Prove2me | solution 1 for SquareMaximality.treeCount_strictMono_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:32:36.009419+00:00
-- url     : https://prove2.me/submissions/2b77e7fd-2458-4a6b-8048-5e5a55a8e603

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Theorems.hex_73.hex_c5.Thm_SquareMaximality_treeCount_lt_of_connected_of_added_edge

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
universe u
variable {V : Type u} [Finite V]
variable {G H : SimpleGraph V}
namespace SquareMaximality
theorem _root_.solution (hG : G.Connected) (hGH : G < H) :
    treeCount G < treeCount H := by
  have hmissing : ∃ u v, H.Adj u v ∧ ¬G.Adj u v := by
    by_contra h
    apply hGH.2
    intro u v huvH
    by_contra huvG
    exact h ⟨u, v, huvH, huvG⟩
  obtain ⟨u, v, huvH, huvG⟩ := hmissing
  exact treeCount_lt_of_connected_of_added_edge hG hGH.le huvH huvG
end SquareMaximality
