-- Prove2me | solution 1 for P2M_GlobalTheory_LocGL_nonempty_prod__equiv_multiProd_9338b2387cd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:00.510133+00:00
-- url     : https://prove2.me/submissions/9195730a-88fc-47d2-83ad-e19afdfd41ef

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_SmGL_MultiIrr_tensorCons_tmul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_a7.hex_2b.Thm_GlobalTheory_SmGL_deltaHalf_two
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_SmGL_stdBlocks_val
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
namespace GlobalTheory.LocGL
theorem _root_.solution {d : Fin 2 → ℕ} (hd : ∑ a, d a = d 0 + d 1) {X : Fin 2 → Type}
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) :
    Nonempty ((prod₂ (π 0) (π 1)).Equiv (multiProd (stdBlocks d hd) π)) := by
  have e0 : ∀ i : Fin (d 0), stdBlocks d hd ⟨0, i⟩ = two (stdSum (rfl : d 0 + d 1 = d 0 + d 1)) ⟨false, i⟩ := by
    intro i
    apply Fin.ext
    rw [stdBlocks_val, two_false, stdSum_inl, Finset.sum_eq_zero (fun b _ => absurd b.2 (by simp)), zero_add]
  have e1 : ∀ j : Fin (d 1), stdBlocks d hd ⟨1, j⟩ = two (stdSum (rfl : d 0 + d 1 = d 0 + d 1)) ⟨true, j⟩ := by
    intro j
    apply Fin.ext
    rw [stdBlocks_val, two_true, stdSum_inr, Finset.sum_eq_single (⟨0, by simp⟩ : Fin (1 : Fin 2))]
    · rfl
    · intro b _ hb
      exact absurd (Fin.ext (by simpa using b.2)) hb
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e0' : ∀ (h : 0 < 2) (i : Fin (d ⟨0, h⟩)),
      stdBlocks d hd ⟨⟨0, h⟩, i⟩ = two (stdSum (rfl : d 0 + d 1 = d 0 + d 1)) ⟨false, i⟩ := fun _ i => e0 i
  have e1' : ∀ (h : 1 < 2) (i : Fin (d ⟨1, h⟩)),
      stdBlocks d hd ⟨⟨1, h⟩, i⟩ = two (stdSum (rfl : d 0 + d 1 = d 0 + d 1)) ⟨true, i⟩ := fun _ i => e1 i
  have hQP : parab k (stdBlocks d hd) ≤ parab k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) := by
    intro g hg
    rw [mem_parab_iff] at hg ⊢
    intro a b i j hab
    cases a <;> cases b
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · have := hg 1 0 i j (by decide)
      rwa [e1, e0] at this
    · exact absurd hab (by decide)
  have hPQ : parab k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) ≤ parab k (stdBlocks d hd) := by
    intro g hg
    rw [mem_parab_iff] at hg ⊢
    intro a b i j hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab' : b < a := hab
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 0 := by omega
    have := hg true false i j (by decide)
    rw [e1' ha i, e0' hb j]
    exact this
  have b0 : ∀ q : parab k (stdBlocks d hd), leviProj k (stdBlocks d hd) q 0 =
      (leviProj k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) ⟨q, hQP q.2⟩ false : GL (Fin (d 0)) k) := by
    intro q
    ext i j
    simp only [leviProj_apply, e0]
  have b1 : ∀ q : parab k (stdBlocks d hd), leviProj k (stdBlocks d hd) q 1 =
      (leviProj k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) ⟨q, hQP q.2⟩ true : GL (Fin (d 1)) k) := by
    intro q
    ext i j
    simp only [leviProj_apply, e1]
  have m0 : modExp (fun a : Fin 2 => Fin (d a)) 0 = d 1 := by
    simp [modExp, Finset.sum_filter, Fin.sum_univ_two]
  have m1 : modExp (fun a : Fin 2 => Fin (d a)) 1 = -(d 0 : ℤ) := by
    simp [modExp, Finset.sum_filter, Fin.sum_univ_two]
  have hδ : ∀ q : parab k (stdBlocks d hd), deltaHalf k (fun a : Fin 2 => Fin (d a)) (leviProj k (stdBlocks d hd) q) =
      deltaHalf k (Two (Fin (d 0)) (Fin (d 1)))
        (leviProj k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) ⟨q, hQP q.2⟩) := by
    intro q
    rw [← (leviTwo k (Fin (d 0)) (Fin (d 1))).apply_symm_apply
      (leviProj k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1))) ⟨q, hQP q.2⟩), deltaHalf_two,
      deltaHalf_apply, Fin.prod_univ_two, m0, m1, b0 q, b1 q]
    simp only [Fintype.card_fin, Int.cast_neg, Int.cast_natCast]
    rfl
  let L : X 0 ⊗[ℂ] X 1 ≃ₗ[ℂ] ⨂[ℂ] i, X i :=
    (TensorProduct.congr (LinearEquiv.refl ℂ (X 0))
      (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun j : Fin 1 => X j.succ) 0).symm).trans
      (MultiIrr.tensorCons X)
  have hL : ∀ (x : X 0) (y : X 1), L (x ⊗ₜ y) =
      PiTensorProduct.tprod ℂ (Fin.cons x fun i => Function.update (0 : ∀ j : Fin 1, X j.succ) 0 y i) := by
    intro x y
    simp only [L, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    rw [PiTensorProduct.subsingletonEquiv_symm_apply]
    erw [MultiIrr.tensorCons_tmul]
    congr
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Function.update_self]
  suffices hc : ∀ (q : parab k (stdBlocks d hd)) (v : X 0 ⊗[ℂ] X 1),
      (twist (piTensor π) (deltaHalf k fun a : Fin 2 => Fin (d a))).comp (leviProj k (stdBlocks d hd)) q (L v) =
        ((1 : GL (Fin (d 0 + d 1)) k →* ℂˣ) q : ℂ) • L
          ((twist ((extTensor (π 0) (π 1)).comp (leviTwo k (Fin (d 0)) (Fin (d 1))).symm.toMonoidHom)
            (deltaHalf k (Two (Fin (d 0)) (Fin (d 1))))).comp
              (leviProj k (two (stdSum (rfl : d 0 + d 1 = d 0 + d 1)))) ⟨q, hQP q.2⟩ v) by
    have key := smIndTwistEquiv hQP hPQ isSmoothChar_one L hc
    rw [twist_one] at key
    exact ⟨key⟩
  intro q v
  rw [MonoidHom.one_apply, Units.val_one, one_smul]
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    rw [hL]
    simp only [MonoidHom.comp_apply, twist_apply]
    rw [map_smul, ← hδ q]
    congr 1
    rw [piTensor_tprod, extTensor_tmul, hL]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      rw [b0 q]
      rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Fin.cons_succ, Function.update_self]
      show π 1 (leviProj k (stdBlocks d hd) q 1) y = _
      rw [b1 q]
      rfl
end GlobalTheory.LocGL
