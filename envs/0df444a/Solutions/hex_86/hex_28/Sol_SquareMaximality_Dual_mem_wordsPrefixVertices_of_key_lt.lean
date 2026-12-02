-- Prove2me | solution 1 for SquareMaximality.Dual.mem_wordsPrefixVertices_of_key_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:25.792185+00:00
-- url     : https://prove2.me/submissions/57c004ef-6c2b-4f3a-9ab4-6090ec2e0edd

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
    (hkey : wordsOnPageKey (coord w) <
      wordsOnPageKey (coord
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩))) :
    w ∈ wordsPrefixVertices coord k := by
  classical
  letI : LinearOrder V := wordsOnPageLinearOrder coord
  let e := wordsOnPageOrderIso coord
  have hword : @LT.lt V (wordsOnPageLinearOrder coord).toLT w
      (e.toEquiv ⟨k, hk⟩) := by
    exact hkey
  have hfin : e.symm w < e.symm (e.toEquiv ⟨k, hk⟩) :=
    e.symm.lt_iff_lt.mpr hword
  have heq : e.symm (e.toEquiv ⟨k, hk⟩) = ⟨k, hk⟩ :=
    e.symm_apply_apply ⟨k, hk⟩
  rw [heq] at hfin
  rw [wordsPrefixVertices]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin⟩
end SquareMaximality.Dual
