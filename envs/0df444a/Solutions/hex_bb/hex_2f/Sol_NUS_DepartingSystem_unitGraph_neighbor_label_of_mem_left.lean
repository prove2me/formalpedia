-- Prove2me | solution 1 for NUS.DepartingSystem.unitGraph_neighbor_label_of_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:32:39.620231+00:00
-- url     : https://prove2.me/submissions/9562d9f8-8ce3-47cd-a75a-a2449610c147

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_f2.hex_54.Thm_NUS_departingLive_label_of_mem_left
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_a7.hex_ae.Thm_NUS_CompressionState_coreBound_nonneg
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
import Theorems.hex_f5.hex_9c.Thm_NUS_DepartingSystem_row_mem_colLat
import Theorems.hex_c5.hex_bb.Thm_NUS_DepartingSystem_row_unit_of_mem_left
import Theorems.hex_10.hex_66.Thm_NUS_DepartingSystem_row_core_norm_le
import Theorems.hex_27.hex_c0.Thm_NUS_CompressionState_exists_unitGraph_neighbor_at

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.1 ∈ D.liveType e) :
    ∃ y, (st.unitGraph (8 * M)).Adj (some e.1.2) y := by
  apply st.exists_unitGraph_neighbor_at (D.row e) (D.row_mem_colLat e)
    (le_trans (D.row_core_norm_le st hM e) (by
      have hM0 := st.coreBound_nonneg hM
      linarith)) e.1.2 (D.row_unit_of_mem_left st e hmem)
  change st.projectedRow (D.t e) (Sum.inr e.1.2) = 1
  rw [congrFun (st.projectedRow_live e.2 (D.mem_rectangle e)) e.1.2]
  exact departingLive_label_of_mem_left e.1.1 e.1.2 (D.liveType e) e.2
    (liveLabels_card_le_two st.blocks _) hmem
    (liveLabels_departing_ne st.blocks e.2 (D.leaves_rectangle e))
end DepartingSystem
end NUS
