-- Prove2me | solution 1 for NUS.CompressionState.unitGraph_adj_of_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:20:57.766178+00:00
-- url     : https://prove2.me/submissions/3e0c699a-b551-486b-a90a-f607abdd65d5

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) {R : ℤ}
    {r : Fin n → ℤ} (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    {x y : Option V} (hxy : x ≠ y) (hedge : st.IsEdgeRow r x y) :
    (st.unitGraph R).Adj x y := by
  rw [CompressionState.unitGraph, SimpleGraph.fromRel_adj]
  exact ⟨hxy, Or.inl ⟨r, hr, hR, hedge⟩⟩
end CompressionState
end NUS
