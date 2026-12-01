-- Prove2me | solution 1 for ThreeFlow.cut_card_delE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:45.187978+00:00
-- url     : https://prove2.me/submissions/0358a486-f758-4eab-95eb-d0c32aa0d5dd

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_fe.hex_36.Thm_ThreeFlow_agreeOff_delE
public import Theorems.hex_38.hex_cd.Thm_ThreeFlow_cut_card_modify


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (A : Finset V) :
    ((delE M e).cut A).card + chi M A e = (M.cut A).card := by
  have h := cut_card_modify (agreeOff_delE M e) A
  rw [sum_singleton, sum_singleton] at h
  have : chi (delE M e) A e = 0 := by simp [chi, Crosses, delE]
  omega
end ThreeFlow
