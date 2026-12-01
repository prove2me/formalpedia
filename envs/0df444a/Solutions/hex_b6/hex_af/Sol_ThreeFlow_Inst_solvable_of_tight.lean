-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:53.241787+00:00
-- url     : https://prove2.me/submissions/224781f4-ca36-4130-83be-5c866b858c8f

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_f7.hex_39.Thm_ThreeFlow_Inst_contrRoot_good
public import Theorems.hex_2d.hex_87.Thm_ThreeFlow_Inst_contrRoot_measure
public import Theorems.hex_f3.hex_43.Thm_ThreeFlow_Inst_glue_solvable
public import Theorems.hex_fe.hex_7d.Thm_ThreeFlow_Inst_Good_pre
public import Theorems.hex_5c.hex_12.Thm_ThreeFlow_Inst_contrW_good
public import Theorems.hex_b7.hex_94.Thm_ThreeFlow_Inst_contrW_lift
public import Theorems.hex_c1.hex_af.Thm_ThreeFlow_Inst_contrW_measure


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) {A : Finset V}
    (hAW : A ⊆ I.W) (h2 : 2 ≤ A.card) (hne : A ≠ I.W) (htight : RootOK (I.d A) (-I.bs A)) :
    I.Solvable := by
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨f1, hf1⟩ := ih _ (contrW_good hI ha hAW) (contrW_measure hI ha hAW h2)
  obtain ⟨hf0, hfD, hfout, -⟩ := contrW_lift ha hAW hf1
  obtain ⟨f2, hf2⟩ := ih _ (contrRoot_good hI.pre hAW hf0 hfout htight
    (fun B hB hne hBA => hI.cuts B (hB.trans hAW) hne fun h => hBA (Subset.antisymm hB (h ▸ hAW))))
    (contrRoot_measure hI.pre hAW hne)
  exact glue_solvable hI.pre hAW hf0 hfD hfout hf2
end ThreeFlow.Inst
