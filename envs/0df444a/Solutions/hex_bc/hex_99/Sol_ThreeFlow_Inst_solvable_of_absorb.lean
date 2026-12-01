-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_absorb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:38:02.973307+00:00
-- url     : https://prove2.me/submissions/0a045459-a497-415a-b43d-2fdb81ba37bc

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Theorems.hex_8a.hex_02.Thm_ThreeFlow_kappa_delE_of_ne
public import Theorems.hex_cb.hex_06.Thm_ThreeFlow_chi_delE_of_ne
public import Theorems.hex_13.hex_6e.Thm_ThreeFlow_bd_eq_sum_cut
public import Theorems.hex_c3.hex_26.Thm_ThreeFlow_Ends_chi_of_not_mem
public import Theorems.hex_ba.hex_db.Thm_ThreeFlow_Inst_outVal_ne_of_cut
public import Theorems.hex_7e.hex_a9.Thm_ThreeFlow_Inst_kappa_outVal_of_cut
public import Theorems.hex_06.hex_0f.Thm_P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_fe.hex_7d.Thm_ThreeFlow_Inst_Good_pre
public import Theorems.hex_f7.hex_39.Thm_ThreeFlow_Inst_contrRoot_good
public import Theorems.hex_2d.hex_87.Thm_ThreeFlow_Inst_contrRoot_measure
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_55.hex_bf.Thm_ThreeFlow_Inst_delete_bs
public import Theorems.hex_55.hex_3b.Thm_ThreeFlow_Inst_delete_d
public import Theorems.hex_43.hex_a1.Thm_ThreeFlow_Inst_delete_pre
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_f3.hex_43.Thm_ThreeFlow_Inst_glue_solvable
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_23.hex_9e.Thm_ThreeFlow_Inst_outVal_spec
public import Theorems.hex_9e.hex_af.Thm_ThreeFlow_Inst_solvable_of_delete
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
public import Theorems.hex_cf.hex_4f.Thm_ThreeFlow_bd_delE
public import Theorems.hex_31.hex_80.Thm_ThreeFlow_bd_eq_zero_of_not_mem
public import Theorems.hex_6c.hex_76.Thm_ThreeFlow_cutOK_of_roomy_sub_one
public import Theorems.hex_17.hex_79.Thm_ThreeFlow_cut_delE_subset
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_59.hex_11.Thm_ThreeFlow_sum_kappa_ends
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
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (ih : I.IH) (hI : I.Good) (hR : I.NoTight) {x a1 a2 : V} {q1 q2 : E}
    (hx : x ∈ I.W) (hq12 : q1 ≠ q2) (hq1 : Ends I.M q1 x a1) (hq2 : Ends I.M q2 x a2)
    (ha1 : a1 ∈ I.W) (ha2 : a2 ∈ I.W) (hxa1 : x ≠ a1) (hxa2 : x ≠ a2) (ha12 : a1 ≠ a2)
    (hout : ∀ e ∈ I.M.cut {x}, e ∈ I.M.cut {I.z} → kappa I.M I.D x e = -1)
    (hβx : I.β x = -((I.d {x} : ℕ) : ZMod 3))
    (hdW : I.d (I.W.erase x) = 8) (hbW : I.bs (I.W.erase x) = 0)
    (ha1acc : CutOK (I.d {a1} - 1) (I.β a1 - 1)) (ha2acc : CutOK (I.d {a2} - 1) (I.β a2 - 1))
    (hdang : ∀ B ⊆ I.W.erase x, a1 ∈ B → a2 ∈ B → B ≠ I.W.erase x →
      ¬ ((I.d B = 6 ∧ I.bs B = 0) ∨ (I.d B = 7 ∧ I.bs B = -1))) : I.Solvable := by
  have hxz : x ≠ I.z := (mem_W.mp hx).1
  have ha1z : a1 ≠ I.z := (mem_W.mp ha1).1
  have ha2z : a2 ≠ I.z := (mem_W.mp ha2).1
  obtain ⟨hs1, hs1x, hs1a⟩ := outVal_spec hq1 hxa1
  obtain ⟨hs2, hs2x, hs2a⟩ := outVal_spec hq2 hxa2
  set s1 := outVal I.M x q1
  set s2 := outVal I.M x q2
  set W' := I.W.erase x with hW'
  have hq1z : q1 ∉ I.M.cut {I.z} := hq1.not_mem_cut (Ne.symm hxz) (Ne.symm ha1z)
  have hq2z : q2 ∉ I.M.cut {I.z} := hq2.not_mem_cut (Ne.symm hxz) (Ne.symm ha2z)
  have hsD1 : q1 ∈ I.M.cut {I.z} → s1 = I.D q1 := fun h => absurd h hq1z
  set I0 := I.delete q1 s1
  have hsD2 : q2 ∈ I0.M.cut {I0.z} → s2 = I0.D q2 := fun h => absurd (cut_delE_subset _ _ _ h) hq2z
  set I1 := I0.delete q2 s2
  have hpre : I1.Pre := delete_pre (delete_pre hI.pre hsD1) hsD2
  have hW1 : I1.W = I.W := rfl
  have hAW : W' ⊆ I1.W := erase_subset _ _
  have hxW' : x ∉ W' := notMem_erase x _
  have hd1 : ∀ B, I1.d B = I.d B - chi I.M B q1 - chi I.M B q2 := by
    intro B
    rw [delete_d, delete_d]
    change I.d B - chi I.M B q1 - chi (delE I.M q1) B q2 = _
    rw [chi_delE_of_ne _ (Ne.symm hq12)]
  have hbs1 : ∀ B, I1.bs B = I.bs B - ∑ v ∈ B, kappa I.M (fun _ => s1) v q1 -
      ∑ v ∈ B, kappa I.M (fun _ => s2) v q2 := by
    intro B
    rw [delete_bs, delete_bs]
    change I.bs B - _ - ∑ v ∈ B, kappa (delE I.M q1) (fun _ => s2) v q2 = _
    simp only [kappa_delE_of_ne _ (Ne.symm hq12)]
  have hchi : ∀ B, x ∉ B → chi I.M B q1 = (if a1 ∈ B then 1 else 0) ∧
      chi I.M B q2 = (if a2 ∈ B then 1 else 0) :=
    fun B hxB => ⟨hq1.chi_of_not_mem hxB, hq2.chi_of_not_mem hxB⟩
  have hsum : ∀ B, x ∉ B → ∑ v ∈ B, kappa I.M (fun _ => s1) v q1 = (if a1 ∈ B then 1 else 0) ∧
      ∑ v ∈ B, kappa I.M (fun _ => s2) v q2 = (if a2 ∈ B then 1 else 0) := by
    intro B hxB
    rw [sum_kappa_ends hq1 hxa1, sum_kappa_ends hq2 hxa2, if_neg hxB, if_neg hxB, hs1a, hs2a]
    simp
  set g := I.absorbVal x
  have hg0 : ∀ e ∈ I1.M.act, ¬ Inside I1.M W' e → g e ≠ 0 := by
    intro e he _
    simp only [g, absorbVal]
    split_ifs with h1 h2
    · exact hI.D_ne e h1
    · exact outVal_ne_of_cut h2
    · exact one_ne_zero
  have hgD : ∀ e ∈ I1.M.cut {I1.z}, g e = I1.D e := by
    intro e he
    have he' : e ∈ I.M.cut {I.z} := cut_delE_subset _ _ _ (cut_delE_subset _ _ _ he)
    simp only [g, absorbVal, if_pos he']
    rfl
  have hgb : ∀ v, v ∉ W' → I1.M.bd g v = I1.β v := by
    intro v hv
    by_cases hvS : v ∈ I.S
    · by_cases hvz : v = I.z
      · subst hvz
        change I1.M.bd g I1.z = I1.β I1.z
        rw [← hpre.D_bd]
        exact bd_congr_at _ hgD
      · have hvx : v = x := by
          by_contra hvx
          exact hv (mem_erase.mpr ⟨hvx, mem_W.mpr ⟨hvz, hvS⟩⟩)
        subst hvx
        have e1 := bd_delE (delE I.M q1) q2 g v
        have e2 := bd_delE I.M q1 g v
        have hk1 : kappa I.M g v q1 = -1 := by
          rw [kappa_congr_val (h := fun _ => s1)]
          · exact hs1x
          · simp [g, absorbVal, hq1z, hq1.mem_cut hxa1, s1]
        have hk2 : kappa I.M g v q2 = -1 := by
          rw [kappa_congr_val (h := fun _ => s2)]
          · exact hs2x
          · simp [g, absorbVal, hq2z, hq2.mem_cut hxa2, s2]
        rw [kappa_delE_of_ne _ (Ne.symm hq12), hk2] at e1
        rw [hk1] at e2
        have hsumx : I.M.bd g v = -((I.d {v} : ℕ) : ZMod 3) := by
          rw [bd_eq_sum_cut]
          have : ∀ e ∈ I.M.cut {v}, kappa I.M g v e = -1 := by
            intro e he
            by_cases hez : e ∈ I.M.cut {I.z}
            · rw [kappa_congr_val (h := I.D) (by simp [g, absorbVal, hez])]
              exact hout e he hez
            · rw [kappa_congr_val (h := fun _ => outVal I.M v e)
                (by simp [g, absorbVal, hez, he])]
              exact kappa_outVal_of_cut he
          rw [sum_congr rfl this, sum_const, d]
          simp
        change (delE (delE I.M q1) q2).bd g v =
          I.β v - kappa I.M (fun _ => s1) v q1 - kappa (delE I.M q1) (fun _ => s2) v q2
        rw [kappa_delE_of_ne _ (Ne.symm hq12), hs1x, hs2x, hβx, ← hsumx]
        linear_combination e1 + e2
    · rw [bd_eq_zero_of_not_mem hpre.ends g hvS, hpre.β_out v hvS]
  have htight : RootOK (I1.d W') (-I1.bs W') := by
    obtain ⟨c1, c2⟩ := hchi W' hxW'
    obtain ⟨k1, k2⟩ := hsum W' hxW'
    have ha1W : a1 ∈ W' := mem_erase.mpr ⟨Ne.symm hxa1, ha1⟩
    have ha2W : a2 ∈ W' := mem_erase.mpr ⟨Ne.symm hxa2, ha2⟩
    rw [hd1, hbs1, c1, c2, k1, k2, hdW, hbW]
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · simp [ha1W, ha2W]
    · simp only [ha1W, ha2W, if_true]
      decide
  have hcuts : ∀ B ⊆ W', B.Nonempty → B ≠ W' → CutOK (I1.d B) (I1.bs B) := by
    intro B hB hne hBW
    have hxB : x ∉ B := fun h => hxW' (hB h)
    have hBW0 : B ⊆ I.W := hB.trans (erase_subset _ _)
    have hBne : B ≠ I.W := fun h => hxB (h ▸ hx)
    obtain ⟨c1, c2⟩ := hchi B hxB
    obtain ⟨k1, k2⟩ := hsum B hxB
    rw [hd1, hbs1, c1, c2, k1, k2]
    by_cases h1 : a1 ∈ B <;> by_cases h2 : a2 ∈ B <;> simp only [h1, h2, if_true, if_false]
    · have hc : 2 ≤ B.card := one_lt_card.mpr ⟨a1, h1, a2, h2, ha12⟩
      have hroomy := hR B hBW0 hc hBne
      have hnd := hdang B hB h1 h2 hBW
      rcases hroomy with h | ⟨h6, hb⟩ | ⟨h7, hb⟩
      · exact Or.inl (by omega)
      · exact absurd (Or.inl ⟨h6, hb⟩) hnd
      · have hb' : I.bs B ≠ -1 := fun h => hnd (Or.inr ⟨h7, h⟩)
        refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        intro h
        apply hb'
        revert h
        generalize I.bs B = b
        revert b
        decide
    · by_cases hc : 2 ≤ B.card
      · have := cutOK_of_roomy_sub_one (hR B hBW0 hc hBne) (c := -1) (by decide)
        simpa [← sub_eq_add_neg] using this
      · rw [eq_singleton_of_card hne hc h1]
        simpa [bs] using ha1acc
    · by_cases hc : 2 ≤ B.card
      · have := cutOK_of_roomy_sub_one (hR B hBW0 hc hBne) (c := -1) (by decide)
        simpa [← sub_eq_add_neg] using this
      · rw [eq_singleton_of_card hne hc h2]
        simpa [bs] using ha2acc
    · simpa using hI.cuts B hBW0 hne hBne
  have hK := contrRoot_good hpre hAW hg0 hgb htight hcuts
  have hne : W' ≠ I1.W := fun h => hxW' (h ▸ hx)
  have hm : (I1.contrRoot W' g).measure < I.measure := by
    have m1 := contrRoot_measure (g := g) hpre hAW hne
    have m2 : I1.measure < I0.measure := delete_measure' (I := I0) (show q2 ∈ I0.M.act from
      mem_erase.mpr ⟨Ne.symm hq12, hq2.1⟩) s2
    have m3 : I0.measure < I.measure := delete_measure' (I := I) hq1.1 s1
    omega
  obtain ⟨f2, hf2⟩ := ih _ hK hm
  exact solvable_of_delete hs1 hsD1 (solvable_of_delete hs2 hsD2
    (glue_solvable hpre hAW hg0 hgD hgb hf2))
end ThreeFlow.Inst
