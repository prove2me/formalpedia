-- Prove2me | solution 1 for ThreeFlow.ebtw_sum_le_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:11.142154+00:00
-- url     : https://prove2.me/submissions/3021aca9-25b2-4105-91d1-533759bd393a

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {X Y1 Y2 Y3 Y4 : Finset V}
    (h1 : Disjoint X Y1) (h2 : Disjoint X Y2) (h3 : Disjoint X Y3) (h4 : Disjoint X Y4)
    (h12 : Disjoint Y1 Y2) (h13 : Disjoint Y1 Y3) (h14 : Disjoint Y1 Y4)
    (h23 : Disjoint Y2 Y3) (h24 : Disjoint Y2 Y4) (h34 : Disjoint Y3 Y4) :
    ebtw M X Y1 + ebtw M X Y2 + ebtw M X Y3 + ebtw M X Y4 ≤ (M.cut X).card := by
  set F : Finset V → Finset E := fun Y =>
    M.act.filter fun e => (M.src e ∈ X ∧ M.tgt e ∈ Y) ∨ (M.src e ∈ Y ∧ M.tgt e ∈ X)
  have hF : ∀ Y, ebtw M X Y = (F Y).card := fun Y => rfl
  have hsub : ∀ Y, Disjoint X Y → F Y ⊆ M.cut X := by
    intro Y hY e he
    simp only [F, mem_filter] at he
    rw [MG.mem_cut]
    refine ⟨he.1, ?_⟩
    rcases he.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, fun h => disjoint_left.mp hY h b⟩
    · exact Or.inr ⟨fun h => disjoint_left.mp hY h a, b⟩
  have hdisj : ∀ Y Y', Disjoint X Y → Disjoint Y Y' → Disjoint (F Y) (F Y') := by
    intro Y Y' hY hYY'
    rw [disjoint_left]
    intro e he he'
    simp only [F, mem_filter] at he he'
    rcases he.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he'.2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact disjoint_left.mp hYY' b d
    · exact disjoint_left.mp hY d b
    · exact disjoint_left.mp hY c a
    · exact disjoint_left.mp hYY' a c
  rw [hF, hF, hF, hF, ← card_union_of_disjoint (hdisj _ _ h1 h12),
    ← card_union_of_disjoint, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (union_subset (union_subset (hsub _ h1) (hsub _ h2))
      (hsub _ h3)) (hsub _ h4))
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj _ _ h1 h14, hdisj _ _ h2 h24⟩,
      hdisj _ _ h3 h34⟩
  · exact disjoint_union_left.mpr ⟨hdisj _ _ h1 h13, hdisj _ _ h2 h23⟩
end ThreeFlow
