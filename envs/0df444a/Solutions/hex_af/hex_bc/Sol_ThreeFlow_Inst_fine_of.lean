-- Prove2me | solution 1 for ThreeFlow.Inst.fine_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:44.811298+00:00
-- url     : https://prove2.me/submissions/6c07a969-765f-4a4b-a449-84d3275dee09

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_78.hex_28.Thm_ThreeFlow_Inst_bs_singleton
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card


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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hR htype
namespace ThreeFlow.Inst
theorem _root_.solution {Y : Finset V} (hYW : Y ⊆ I.W) (hY : Y.Nonempty) (hYne : Y ≠ I.W) :
    Fine (I.d Y) (I.bs Y) := by
  by_cases h2 : 2 ≤ Y.card
  · exact Or.inl (hR Y hYW h2 hYne)
  · obtain ⟨w, hw⟩ := hY
    rw [eq_singleton_of_card ⟨w, hw⟩ h2 hw, bs_singleton]
    exact Or.inr (htype w (hYW hw))
end ThreeFlow.Inst
