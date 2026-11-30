-- Prove2me | solution 1 for NUS.DepartingSystem.row_unit_of_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:01:57.319076+00:00
-- url     : https://prove2.me/submissions/6923a8c1-faab-41c5-a658-82bc9534a787

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_8d.hex_a5.Thm_NUS_departingLive_unit_of_mem_right
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) :
    IsUnitRelation (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by
  change IsUnitRelation (fun v => st.projectedRow (D.t e) (Sum.inr v))
  rw [st.projectedRow_live e.2 (D.mem_rectangle e)]
  exact departingLive_unit_of_mem_right e.1.1 e.1.2 (D.liveType e)
    (liveLabels_card_le_two st.blocks _) hmem
    (liveLabels_departing_ne st.blocks e.2 (D.leaves_rectangle e))
end NUS.DepartingSystem
