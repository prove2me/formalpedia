-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_forty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:58.385307+00:00
-- url     : https://prove2.me/submissions/472d7902-bc51-4b81-b03b-390a3b903f2c

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_01.hex_2e.Thm_ThreeFlow_Inst_FortyData_good
public import Theorems.hex_70.hex_18.Thm_ThreeFlow_Inst_FortyData_measure_lt
public import Theorems.hex_67.hex_e1.Thm_ThreeFlow_Inst_FortyData_solvable
public import Theorems.hex_49.hex_d8.Thm_ThreeFlow_Inst_exists_fortyData
public import Theorems.hex_45.hex_2c.Thm_ThreeFlow_Inst_Pre_good


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hloop : I.NoLoop)
    (hdig : I.NoDigon) (hW2 : 2 ≤ I.W.card) {u : V} (hu : u ∈ I.W) (h4 : I.d {u} = 4)
    (hβ : I.β u = 0) : I.Solvable := by
  obtain ⟨p1, q1, a1, b1, p2, q2, a2, b2, hF⟩ := exists_fortyData hI hdig hW2 hu h4 hβ
  exact hF.solvable (ih _ (hF.good hI hR hloop h4 hβ) (hF.measure_lt hI))
end ThreeFlow.Inst
