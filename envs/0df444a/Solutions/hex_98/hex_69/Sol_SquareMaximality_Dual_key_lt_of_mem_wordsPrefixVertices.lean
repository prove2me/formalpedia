-- Prove2me | solution 1 for SquareMaximality.Dual.key_lt_of_mem_wordsPrefixVertices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:21:21.376674+00:00
-- url     : https://prove2.me/submissions/2aabde34-1867-4de2-9762-8837c040cc86

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (w : V)
    (hw : w ∈ wordsPrefixVertices coord k) :
    wordsOnPageKey (coord w) <
      wordsOnPageKey (coord
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)) := by
  classical
  let e := (wordsOnPageOrderIso coord).toEquiv
  have hw' : (e.symm w).1 < k := by
    rw [wordsPrefixVertices] at hw
    exact (Finset.mem_filter.mp hw).2
  have hfin : e.symm w < (⟨k, hk⟩ : Fin (Fintype.card V)) := by
    exact hw'
  have hword : @LT.lt V (wordsOnPageLinearOrder coord).toLT
      (e (e.symm w)) (e ⟨k, hk⟩) :=
    (@OrderIso.lt_iff_lt (Fin (Fintype.card V)) V inferInstance
      (wordsOnPageLinearOrder coord).toPreorder
      (wordsOnPageOrderIso coord) _ _).mpr hfin
  rw [e.apply_symm_apply] at hword
  change wordsOnPageKey (coord w) <
    wordsOnPageKey (coord (e ⟨k, hk⟩)) at hword
  exact hword
end SquareMaximality.Dual
