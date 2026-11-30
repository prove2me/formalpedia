-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_unitGraph_neighbor_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:24.65935+00:00
-- url     : https://prove2.me/submissions/e9206347-2594-469f-b075-e4c96d25f00e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_f5.hex_9c.Thm_NUS_DepartingSystem_row_mem_colLat
import Theorems.hex_81.hex_56.Thm_NUS_DepartingSystem_promoted_row_core_norm_le_eight_mul
import Theorems.hex_27.hex_c0.Thm_NUS_CompressionState_exists_unitGraph_neighbor_at

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) (T : Finset V)
    (i : {v : V // v ∉ T})
    (hu : IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)))
    (hi : (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e))
      (Sum.inr i) = 1) :
    ∃ y, ((st.promote T).unitGraph (8 * M)).Adj (some i) y := by
  exact (st.promote T).exists_unitGraph_neighbor_at (D.row e) (D.row_mem_colLat e)
    (D.promoted_row_core_norm_le_eight_mul st e T hM hM1) i hu hi
end DepartingSystem
end NUS
