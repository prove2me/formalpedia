-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_row_unit_of_proper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:26:00.335872+00:00
-- url     : https://prove2.me/submissions/6c5eb305-3996-49ba-a495-aa91c4a266a7

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_69.hex_90.Thm_NUS_proper_after_promote_unit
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
    (hproper : IsProperDeparture e.1.1 e.1.2 (D.liveType e))
    (T : Finset V) (hiT : e.1.1 ∉ T) (hjT : e.1.2 ∈ T)
    (hhit : ∃ u ∈ T, u ∈ D.liveType e) :
    IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by
  have hlive := st.projectedRow_live e.2 (D.mem_rectangle e)
  have hu := proper_after_promote_unit hproper T hiT hjT hhit
  rw [show (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) =
      (fun v => departingLive e.1.1 e.1.2 (D.liveType e) v.1) by
    funext v
    rw [st.promote_live_coord_row]
    exact congrFun hlive v.1]
  exact hu
end NUS.DepartingSystem
