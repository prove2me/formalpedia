-- Prove2me | solution 1 for ThreeFlow.Inst.five_t_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:45.299075+00:00
-- url     : https://prove2.me/submissions/8e1d68c2-98bf-4eb7-9333-1f7cfda27d2f

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_9e.hex_4d.Thm_ThreeFlow_ebtw_single_eq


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
namespace ThreeFlow.Inst
theorem _root_.solution {Y : Finset V} (hxY : x ∉ Y) (F : Finset E) (hF : F ⊆ I.M.cut {x})
    (hFY : ∀ e ∈ F, other I.M x e ∈ Y) : F.card ≤ ebtw I.M {x} Y := by
  rw [ebtw_single_eq I.M hxY]
  exact card_le_card fun e he => mem_filter.mpr ⟨hF he, hFY e he⟩
end ThreeFlow.Inst
