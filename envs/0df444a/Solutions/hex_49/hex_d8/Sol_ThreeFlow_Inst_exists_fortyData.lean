-- Prove2me | solution 1 for ThreeFlow.Inst.exists_fortyData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:00.436218+00:00
-- url     : https://prove2.me/submissions/c790296f-b459-4300-8951-f2bd0abf10d6

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_de.hex_08.Thm_ThreeFlow_Inst_root_edges_le_two
public import Theorems.hex_c7.hex_e9.Thm_ThreeFlow_Inst_exists_fortyData_of_pairs
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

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
theorem _root_.solution (hI : I.Good) (hdig : I.NoDigon) (hW2 : 2 ≤ I.W.card) {u : V}
    (hu : u ∈ I.W) (h4 : I.d {u} = 4) (hβ : I.β u = 0) :
    ∃ p1 q1 a1 b1 p2 q2 a2 b2, FortyData I u p1 q1 a1 b1 p2 q2 a2 b2 := by
  have hroot := root_edges_le_two hI hW2 hu h4 hβ
  obtain ⟨e1, t, he1, hC, ht⟩ := card_eq_succ.mp (show (I.M.cut {u}).card = 3 + 1 from h4)
  obtain ⟨e2, e3, e4, d23, d24, d34, rfl⟩ := card_eq_three.mp ht
  simp only [mem_insert, mem_singleton, not_or] at he1
  obtain ⟨d12, d13, d14⟩ := he1
  have m1 : e1 ∈ I.M.cut {u} := hC ▸ (by simp)
  have m2 : e2 ∈ I.M.cut {u} := hC ▸ (by simp)
  have m3 : e3 ∈ I.M.cut {u} := hC ▸ (by simp)
  have m4 : e4 ∈ I.M.cut {u} := hC ▸ (by simp)
  have hcov : ∀ e ∈ I.M.cut {u}, e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
    intro e he
    rw [← hC] at he
    simpa using he
  have three : ∀ x ∈ I.M.cut {u}, ∀ y ∈ I.M.cut {u},
      ∀ w ∈ I.M.cut {u}, x ≠ y → x ≠ w → y ≠ w →
      other I.M u x = I.z → other I.M u y = I.z → other I.M u w = I.z → False := by
    intro x hx y hy w hw hxy hxw hyw h1 h2 h3
    have hsub : ({x, y, w} : Finset E) ⊆ (I.M.cut {u}).filter
        fun e => other I.M u e = I.z := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hx, h1⟩
      · exact mem_filter.mpr ⟨hy, h2⟩
      · exact mem_filter.mpr ⟨hw, h3⟩
    have := card_le_card hsub
    rw [card_eq_three.mpr ⟨x, y, w, hxy, hxw, hyw, rfl⟩] at this
    omega
  by_cases hA : ¬ (other I.M u e1 = I.z ∧ other I.M u e2 = I.z) ∧
      ¬ (other I.M u e3 = I.z ∧ other I.M u e4 = I.z)
  · exact exists_fortyData_of_pairs hI hdig hu m1 m2 m3 m4 d12 d13 d14 d23 d24 d34
      (fun e he => hcov e he) hA.1 hA.2
  · refine exists_fortyData_of_pairs hI hdig hu m1 m3 m2 m4 d13 d12 d14 (Ne.symm d23) d34 d24
      (fun e he => by rcases hcov e he with h | h | h | h <;> simp [h]) ?_ ?_
    · rintro ⟨h1, h3⟩
      by_cases h2 : other I.M u e2 = I.z
      · exact three e1 m1 e2 m2 e3 m3 d12 d13 d23 h1 h2 h3
      · by_cases h4' : other I.M u e4 = I.z
        · exact three e1 m1 e3 m3 e4 m4 d13 d14 d34 h1 h3 h4'
        · exact hA ⟨fun h => h2 h.2, fun h => h4' h.2⟩
    · rintro ⟨h2, h4'⟩
      by_cases h1 : other I.M u e1 = I.z
      · exact three e1 m1 e2 m2 e4 m4 d12 d14 d24 h1 h2 h4'
      · by_cases h3 : other I.M u e3 = I.z
        · exact three e2 m2 e3 m3 e4 m4 d23 d24 d34 h2 h3 h4'
        · exact hA ⟨fun h => h1 h.1, fun h => h3 h.1⟩
end ThreeFlow.Inst
