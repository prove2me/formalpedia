-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_flip2_delete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:50.841404+00:00
-- url     : https://prove2.me/submissions/bafddb3b-18fe-4306-8387-e7175b96503a

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_59.hex_11.Thm_ThreeFlow_sum_kappa_ends
public import Theorems.hex_43.hex_a1.Thm_ThreeFlow_Inst_delete_pre
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_49.hex_5a.Thm_ThreeFlow_Inst_flip_D
public import Theorems.hex_e6.hex_39.Thm_ThreeFlow_Inst_flip_measure
public import Theorems.hex_c7.hex_3a.Thm_ThreeFlow_Inst_flip_bs
public import Theorems.hex_d8.hex_94.Thm_ThreeFlow_Inst_flip_pre
public import Theorems.hex_c0.hex_5c.Thm_ThreeFlow_Inst_flip_solvable
public import Theorems.hex_06.hex_0f.Thm_P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
public import Theorems.hex_23.hex_9e.Thm_ThreeFlow_Inst_outVal_spec
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_a6.hex_64.Thm_ThreeFlow_Ends_chi_eq
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_01.hex_2e.Thm_ThreeFlow_Inst_FortyData_good
public import Theorems.hex_fe.hex_7d.Thm_ThreeFlow_Inst_Good_pre
public import Theorems.hex_45.hex_2c.Thm_ThreeFlow_Inst_Pre_good
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_55.hex_bf.Thm_ThreeFlow_Inst_delete_bs
public import Theorems.hex_55.hex_3b.Thm_ThreeFlow_Inst_delete_d
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_9e.hex_af.Thm_ThreeFlow_Inst_solvable_of_delete
public import Theorems.hex_cb.hex_93.Thm_ThreeFlow_cutOK_of_roomy
public import Theorems.hex_6c.hex_76.Thm_ThreeFlow_cutOK_of_roomy_sub_one
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z


attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z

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
theorem _root_.solution (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    (hd5 : I.d {I.z} ≤ 5) {x v : V} (hx : x ∈ I.W) (hv : v ∈ I.W) (hxv : x ≠ v)
    {e1 e2 q : E} (h12 : e1 ≠ e2) (he1 : Ends I.M e1 x I.z) (he2 : Ends I.M e2 x I.z)
    (hk1 : kappa I.M I.D x e1 = -1) (hk2 : kappa I.M I.D x e2 = -1) (hq : Ends I.M q x v)
    (hxacc : CutOK (I.d {x} - 1) (I.β x - 1)) (hvacc : CutOK (I.d {v} - 1) (I.β v - 1)) :
    I.Solvable := by
  have hxz : x ≠ I.z := (mem_W.mp hx).1
  have hvz : v ≠ I.z := (mem_W.mp hv).1
  have he1z : e1 ∈ I.M.cut {I.z} := he1.symm.mem_cut (Ne.symm hxz)
  have he2z : e2 ∈ I.M.cut {I.z} := he2.symm.mem_cut (Ne.symm hxz)
  obtain ⟨hs, hsx, hsv⟩ := outVal_spec hq hxv
  set s := outVal I.M x q
  set K := ((I.flip e1).flip e2).delete q s
  have hqz : q ∉ I.M.cut {I.z} := hq.not_mem_cut (Ne.symm hxz) (Ne.symm hvz)
  have hsD : q ∈ ((I.flip e1).flip e2).M.cut {((I.flip e1).flip e2).z} →
      s = ((I.flip e1).flip e2).D q := fun h => absurd h hqz
  have hpre : K.Pre := delete_pre (flip_pre (flip_pre hI.pre he1z) he2z) hsD
  have hKd : ∀ A, K.d A = I.d A - chi I.M A q := fun A => delete_d _ q s A
  have hKbs : ∀ A, A ⊆ I.W → K.bs A = I.bs A - (if x ∈ A then 1 else 0) -
      (if v ∈ A then 1 else 0) := by
    intro A hA
    have hzA : I.z ∉ A := fun h => (mem_W.mp (hA h)).1 rfl
    rw [delete_bs, flip_bs, flip_bs]
    have k2 : ∀ w, kappa I.M (I.flip e1).D w e2 = kappa I.M I.D w e2 := fun w =>
      kappa_congr_val (by rw [flip_D, Function.update_of_ne (Ne.symm h12)])
    simp only [flip_M, k2]
    rw [sum_kappa_ends he1 hxz, sum_kappa_ends he2 hxz, sum_kappa_ends hq hxv, if_neg hzA,
      hk1, hk2, hsx, hsv]
    split_ifs <;> ring
  have hgood : K.Good := by
    refine hpre.good ?_ ?_
    · change RootOK (K.d {I.z}) _
      rw [hKd]
      exact Or.inl (by omega)
    · intro A hA hne hW
      change A ⊆ I.W at hA
      change A ≠ I.W at hW
      rw [hKd, hKbs A hA, hq.chi_eq]
      by_cases hxA : x ∈ A <;> by_cases hvA : v ∈ A <;> simp only [hxA, hvA, if_true, if_false]
      · simp only [true_and, not_true, and_false, or_false, if_false, Nat.sub_zero]
        have h2 : 2 ≤ A.card := one_lt_card.mpr ⟨x, hxA, v, hvA, hxv⟩
        have := cutOK_of_roomy (hR A hA h2 hW) (I.bs A - 1 - 1)
        exact this
      · simp only [not_false_eq_true, and_self, true_or, if_true, sub_zero]
        by_cases h2 : 2 ≤ A.card
        · have := cutOK_of_roomy_sub_one (hR A hA h2 hW) (c := -1) (by decide)
          rwa [← sub_eq_add_neg] at this
        · rw [eq_singleton_of_card hne h2 hxA]
          simpa [bs] using hxacc
      · simp only [not_false_eq_true, and_self, or_true, if_true, zero_sub, sub_zero]
        by_cases h2 : 2 ≤ A.card
        · have := cutOK_of_roomy_sub_one (hR A hA h2 hW) (c := -1) (by decide)
          rwa [← sub_eq_add_neg] at this
        · rw [eq_singleton_of_card hne h2 hvA]
          simpa [bs] using hvacc
      · simp only [false_and, and_false, or_self, if_false, Nat.sub_zero, sub_zero]
        exact hI.cuts A hA hne hW
  have hsolK := ih K hgood (by
    have := delete_measure' (I := (I.flip e1).flip e2) hq.1 s
    rwa [flip_measure, flip_measure] at this)
  exact flip_solvable he1z (flip_solvable he2z (solvable_of_delete hs hsD hsolK))
end ThreeFlow.Inst
