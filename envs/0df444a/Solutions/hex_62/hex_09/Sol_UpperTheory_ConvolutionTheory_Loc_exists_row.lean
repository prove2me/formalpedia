-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.exists_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:50.092394+00:00
-- url     : https://prove2.me/submissions/d2a465e0-3240-44bc-8cb2-e6f658379339

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
import Theorems.hex_49.hex_80.Thm_UpperTheory_ConvolutionTheory_Loc_vecMul_bound
import Theorems.hex_c4.hex_a0.Thm_UpperTheory_ConvolutionTheory_Loc_exists_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] [ValuativeRel E]
private theorem Nr.const {γ : ValueGroupWithZero E} {a : E} (h : valuation E a ≤ 1) : Nr γ a a :=
  ⟨h, h, by simp⟩
private theorem Nr.mul {γ : ValueGroupWithZero E} {a a' b b' : E} (h : Nr γ a a') (h' : Nr γ b b') :
    Nr γ (a * b) (a' * b') := by
  refine ⟨by rw [map_mul]; exact mul_le_one' h.1 h'.1, by rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1, ?_⟩
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' h.1).trans h'.2.2
  · exact (mul_le_of_le_one_right' h'.2.1).trans h.2.2
private theorem Nr.sum {γ : ValueGroupWithZero E} {n : ℕ} {a a' : Fin n → E} (h : ∀ l, Nr γ (a l) (a' l)) :
    Nr γ (∑ l, a l) (∑ l, a' l) := by
  refine ⟨Valuation.map_sum_le _ fun l _ => (h l).1, Valuation.map_sum_le _ fun l _ => (h l).2.1, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Valuation.map_sum_le _ fun l _ => (h l).2.2
private theorem Nr.inv {γ : ValueGroupWithZero E} {a a' : E} (h : Nr γ a a') (h1 : valuation E a = 1)
    (h2 : valuation E a' = 1) : Nr γ a⁻¹ a'⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; simp at h1
  have ha' : a' ≠ 0 := by rintro rfl; simp at h2
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  rw [show a⁻¹ - a'⁻¹ = -((a - a') * a⁻¹ * a'⁻¹) by field_simp; ring]
  simpa [h1, h2] using h.2.2
private theorem Nr.map {γ : ValueGroupWithZero E} {σ : E ≃+* E} (hσ : ∀ x, valuation E (σ x) = valuation E x)
    {a a' : E} (h : Nr γ a a') : Nr γ (σ a) (σ a') :=
  ⟨(hσ _).le.trans h.1, (hσ _).le.trans h.2.1, by rw [← map_sub, hσ]; exact h.2.2⟩
private theorem Nr.small {γ ρ : ValueGroupWithZero E} {a a' c : E} (h : Nr γ a a') (hc : valuation E c ≤ ρ)
    (hρ : ρ ≤ 1) : Nr (ρ * γ) (c * a) (c * a') := by
  refine ⟨by rw [map_mul]; exact mul_le_one' (hc.trans hρ) h.1,
    by rw [map_mul]; exact mul_le_one' (hc.trans hρ) h.2.1, ?_⟩
  rw [← mul_sub, map_mul]
  exact mul_le_mul' hc h.2.2
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
end UpperTheory.ConvolutionTheory.Loc
end

set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] [ValuativeRel E]
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution {n : ℕ} {σ : E ≃+* E} (hσ : Isom σ) (t : Fin n → Eˣ) {r ρ : ValueGroupWithZero E} (hr : r ≤ ρ)
    (hρ : ρ < 1) (ht : ∀ j l, j < l → valuation E ((t j : E) / t l) ≤ ρ) (b c : Matrix (Fin n) (Fin n) E)
    (hcb : c * b = 1) (hb1 : ∀ j l, valuation E (b j l) ≤ 1) (hc1 : ∀ j l, valuation E (c j l) ≤ 1)
    (hbd : ∀ j, valuation E (b j j) = 1) (hcd : ∀ j, valuation E (c j j) = 1)
    (hbl : ∀ j l, l < j → valuation E (b j l) ≤ r)
    (hcu : ∀ j l, j < l → valuation E ((t j : E) / t l * c j l) ≤ r) (i : Fin n) :
    ∃ (x : Fin n → E) (μ : E), valuation E (μ - c i i) ≤ r ∧
      (∀ l, valuation E (x l - (1 : Matrix (Fin n) (Fin n) E) i l) ≤ r) ∧
      ∀ j, x j * t j * μ = t i * ∑ l, σ (x l) * c l j := by
  classical
  have hr1 : r < 1 := hr.trans_lt hρ
  have hσ' : ∀ x, valuation E (σ.symm x) = valuation E x := fun x => by rw [← hσ, RingEquiv.apply_symm_apply]
  set e : Fin n → E := fun l => (1 : Matrix (Fin n) (Fin n) E) i l with he
  let y : (Fin n → E) → Fin n → E := fun x j => ∑ l, σ (x l) * c l j
  let w : (Fin n → E) → Fin n → E := fun x l => if l < i then (t l : E) / t i * (x l * y x i) else y x l
  let F : (Fin n → E) → Fin n → E := fun x j =>
    if j < i then σ.symm (∑ l, w x l * b l j) else if i < j then (t i : E) / t j * (y x j * (y x i)⁻¹) else 1
  have he1 : ∀ l, valuation E (e l) ≤ 1 := fun l => by
    simp only [he, one_apply]; split_ifs <;> simp
  have hx1 : ∀ x : Fin n → E, (∀ l, valuation E (x l - e l) ≤ r) → ∀ l, valuation E (x l) ≤ 1 := fun x hx l => by
    rw [← sub_add_cancel (x l) (e l)]
    exact Valuation.map_add_le _ ((hx l).trans hr1.le) (he1 l)
  have hy : ∀ (x x' : Fin n → E) γ, (∀ l, Nr γ (x l) (x' l)) → ∀ j, Nr γ (y x j) (y x' j) := fun x x' γ h j =>
    Nr.sum fun l => ((h l).map hσ).mul (.const (hc1 l j))
  have hye : ∀ j, y e j = c i j := fun j => by
    simp [y, he, one_apply, apply_ite σ]
  have hyc : ∀ x : Fin n → E, (∀ l, valuation E (x l - e l) ≤ r) → ∀ j, Nr r (y x j) (c i j) := fun x hx j =>
    hye j ▸ hy x e r (fun l => ⟨hx1 x hx l, he1 l, hx l⟩) j
  have hμ : ∀ x : Fin n → E, (∀ l, valuation E (x l - e l) ≤ r) → valuation E (y x i) = 1 := fun x hx => by
    rw [← sub_add_cancel (y x i) (c i i), Valuation.map_add_eq_of_lt_right, hcd]
    exact hcd i ▸ (hyc x hx i).2.2.trans_lt hr1
  obtain ⟨x, hx, hF⟩ := exists_fixed e r ρ hρ F (fun x hx j => by
      rcases lt_trichotomy j i with h | h | h
      · simp only [F, if_pos h, he, one_apply_ne h.ne', sub_zero, hσ']
        refine Valuation.map_sum_le _ fun l _ => ?_
        rw [map_mul]
        by_cases hl : l < i
        · refine (mul_le_of_le_one_right' (hb1 l j)).trans ?_
          have := hx l
          simp only [he, one_apply_ne hl.ne', sub_zero] at this
          simp only [w, if_pos hl, map_mul, hμ x hx, mul_one]
          exact (mul_le_of_le_one_left' ((ht l i hl).trans hρ.le)).trans this
        · simp only [w, if_neg hl]
          exact (mul_le_of_le_one_left' (hyc x hx l).1).trans (hbl l j (h.trans_le (not_lt.1 hl)))
      · simp [F, h, he]
      · simp only [F, if_neg h.not_gt, if_pos h, he, one_apply_ne h.ne, sub_zero]
        rw [← mul_assoc, map_mul, map_inv₀, hμ x hx, inv_one, mul_one, ← sub_add_cancel (y x j) (c i j), mul_add]
        refine Valuation.map_add_le _ ?_ (hcu i j h)
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((ht i j h).trans hρ.le)).trans (hyc x hx j).2.2)
    (fun x x' γ hx hx' hd j => by
      have hN : ∀ l, Nr γ (x l) (x' l) := fun l => ⟨hx1 x hx l, hx1 x' hx' l, hd l⟩
      rcases lt_trichotomy j i with h | h | h
      · simp only [F, if_pos h]
        refine ((Nr.sum fun l => ?_).map hσ').2.2
        by_cases hl : l < i
        · simp only [w, if_pos hl]
          exact (((hN l).mul (hy x x' γ hN i)).small (ht l i hl) hρ.le).mul (.const (hb1 l j))
        · simp only [w, if_neg hl, mul_comm _ (b l j)]
          exact (hy x x' γ hN l).small ((hbl l j (h.trans_le (not_lt.1 hl))).trans hr) hρ.le
      · simp [F, h]
      · simp only [F, if_neg h.not_gt, if_pos h]
        exact (((hy x x' γ hN j).mul ((hy x x' γ hN i).inv (hμ x hx) (hμ x' hx'))).small (ht i j h) hρ.le).2.2)
  have hμ0 : y x i ≠ 0 := fun h => by simpa [h] using hμ x hx
  have hw : ∀ l, w x l = y x l := fun l => by
    have := vecMul_bound b hb1 hbd (fun j l h => (hbl j l h).trans_lt hr1) i (fun l => w x l - y x l) 0
      (fun l hl => by simp only [w, if_neg (not_lt.2 (show i ≤ l from hl)), sub_self]) (fun j hj => by
        have h1 := congrFun hF j
        simp only [F, if_pos (show j < i from hj), RingEquiv.symm_apply_eq] at h1
        have h2 : ∑ l, y x l * b l j = σ (x j) := by
          have : (fun l => σ (x l)) ᵥ* c ᵥ* b = fun l => σ (x l) := by rw [vecMul_vecMul, hcb, vecMul_one]
          exact congrFun this j
        simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self, map_zero, le_refl]) l
    simpa [sub_eq_zero] using this
  refine ⟨x, y x i, (hyc x hx i).2.2, hx, fun j => ?_⟩
  show _ = _ * y x j
  have h1 := congrFun hF j
  rcases lt_trichotomy j i with h | h | h
  · rw [← hw j]
    simp only [w, if_pos h]
    field_simp
  · subst h
    simp only [F, lt_irrefl, if_false] at h1
    rw [← h1, one_mul]
  · simp only [F, if_neg h.not_gt, if_pos h] at h1
    rw [← h1]
    field_simp
end UpperTheory.ConvolutionTheory.Loc
