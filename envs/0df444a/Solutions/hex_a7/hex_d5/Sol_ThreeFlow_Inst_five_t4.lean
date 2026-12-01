-- Prove2me | solution 1 for ThreeFlow.Inst.five_t4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:45:48.446965+00:00
-- url     : https://prove2.me/submissions/45a9c65d-c5f0-43fc-b965-ae4a861a9efe

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_aa.hex_44.Thm_ThreeFlow_five_t4_arith
public import Theorems.hex_0a.hex_44.Thm_ThreeFlow_Inst_bs_inter_union
public import Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
public import Theorems.hex_29.hex_66.Thm_ThreeFlow_Inst_five_ins
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod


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
include hR htype hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution (hW' : I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0) {B B' : Finset V}
    (hB : Dang I x B) (hB' : Dang I x B') (hZ : (B ∩ B').Nonempty)
    (ht : 4 ≤ ebtw I.M {x} (B ∪ B')) : False := by
  have hZF := fine_of_erase hR htype hx (inter_subset_left.trans hB.1) hZ
  have hsub := cut_card_submod I.M B B'
  have hb := bs_inter_union I B B'
  have hY : (I.d (B ∪ B') = 8 ∧ I.bs (B ∪ B') = 0) ∨
      ∃ D' t : ℕ, D' + 2 * t = 5 + I.d (B ∪ B') ∧ 4 ≤ t ∧ Roomy D' (I.bs (B ∪ B') + 1) := by
    by_cases hU : B ∪ B' = I.W.erase x
    · left
      rw [hU]
      exact hW'
    · right
      obtain ⟨D', t, h1, rfl, h3⟩ := five_ins hR hx hdx hβx (union_subset hB.1 hB'.1)
        (hZ.mono (inter_subset_union)) hU
      exact ⟨D', _, h1, ht, h3⟩
  exact five_t4_arith (e := ebtw I.M (B \ B') (B' \ B)) hsub hb.symm hB.2.2 hB'.2.2 hZF hY
end ThreeFlow.Inst
