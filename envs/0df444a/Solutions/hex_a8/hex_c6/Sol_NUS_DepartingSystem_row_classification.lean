-- Prove2me | solution 1 for NUS.DepartingSystem.row_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:48:38.261467+00:00
-- url     : https://prove2.me/submissions/f3717bca-9bf5-4686-a310-dd6c268eacd6

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_44.hex_5c.Thm_NUS_CompressionState_projected_departing_classification

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) :
    IsUnitRelation (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) ∨
      IsEasyDeparture e.1.1 e.1.2 (D.liveType e) ∨
      IsProperDeparture e.1.1 e.1.2 (D.liveType e) := by
  exact st.projected_departing_classification e.2
    (D.mem_rectangle e) (D.leaves_rectangle e)
end NUS.DepartingSystem
