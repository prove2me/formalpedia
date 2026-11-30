-- Prove2me | solution 1 for NUS.DepartingSystem.unitGraph_adj_of_same_type
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:36:41.187856+00:00
-- url     : https://prove2.me/submissions/acb0cba9-61c6-4bcc-8a6b-daa0590c421a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_bb.hex_36.Thm_NUS_DepartingSystem_row_sub_mem_colLat
import Theorems.hex_00.hex_a6.Thm_NUS_DepartingSystem_row_sub_live_eq
import Theorems.hex_cf.hex_68.Thm_NUS_DepartingSystem_row_sub_core_norm_le
import Theorems.hex_b1.hex_32.Thm_NUS_CompressionState_unitGraph_adj_of_row

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (e e' : OrderedDistinct V)
    (hanchor : e.1.1 = e'.1.1) (htype : D.liveType e = D.liveType e')
    (hlabel : e.1.2 ≠ e'.1.2) :
    (st.unitGraph (8 * M)).Adj (some e.1.2) (some e'.1.2) := by
  apply st.unitGraph_adj_of_row (D.row_sub_mem_colLat e e')
    (D.row_sub_core_norm_le st hM e e')
  · intro heq
    exact hlabel (Option.some.inj heq)
  · exact D.row_sub_live_eq st e e' hanchor htype
end DepartingSystem
end NUS
