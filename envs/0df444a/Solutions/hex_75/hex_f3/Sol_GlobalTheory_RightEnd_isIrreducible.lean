-- Prove2me | solution 1 for GlobalTheory.RightEnd.isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:35.033992+00:00
-- url     : https://prove2.me/submissions/3ce0f42e-d3b9-4133-8362-8aee9113d2cf

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_RightEnd_chain_ends
import Theorems.hex_46.hex_09.Thm_GlobalTheory_RightEnd_split_step
import Theorems.hex_42.hex_14.Thm_GlobalTheory_RightEnd_isIrreducible_of_embed
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_RightEnd_exists_coatom
import Theorems.hex_f2.hex_d6.Thm_GlobalTheory_RightEnd_aeval_jac_eq_zero
import Theorems.hex_04.hex_44.Thm_GlobalTheory_RightEnd_lineRep_apply
import Theorems.hex_69.hex_94.Thm_GlobalTheory_RightEnd_scalars_comm
import Theorems.hex_ca.hex_54.Thm_GlobalTheory_RightEnd_embed_of_cells
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_52.hex_f5.Thm_GlobalTheory_FiniteGL_lineRep_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_JacInj_jacMap_injective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_18.hex_14.Thm_GlobalTheory_SmGL_Model_evalOne_bijective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
namespace GlobalTheory.RightEnd
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : m ⊕ Fin 1 ≃ n) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [Nontrivial V'] (π : Representation ℂ (GL n k) V) (π' : Representation ℂ (GL m k) V') (hπ : IsSmooth π) (hirr : π.IsIrreducible) (hπ' : IsSmooth π') (hfl : HasFiniteLength π') (ξ : kˣ →* ℂˣ) (hξ : IsSmoothChar ξ) (ϖ : kˣ) (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e π)) (hS : Monotone S) (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤) (t₀ : Fin N) (φ : (subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor π' (detRep (Fin 1) ξ))) (hother : ∀ t, t ≠ t₀ → ∃ c : ℂ, c ≠ (ξ ϖ : ℂ) ∧ ∀ w ∈ (S t.succ).toSubmodule, jac₂ e π (1, GeneralLinearGroup.scalar (Fin 1) ϖ) w - c • w ∈ (S t.castSucc).toSubmodule) (hii : ∀ (m' : Type) [Fintype m'] [DecidableEq m'] (e' : m' ⊕ Fin 1 ≃ m), ∃ q : Polynomial ℂ, q.eval (ξ ϖ : ℂ) ≠ 0 ∧ Polynomial.aeval (jac₂ e' π' (1, GeneralLinearGroup.scalar (Fin 1) ϖ)) q = 0), π'.IsIrreducible := by
  intro k _ _ _ _ hG n m _ _ _ _ e V V' _ _ _ _ _ π π' hπ hirr hπ' hfl ξ hξ ϖ N S _ h0 hN t₀ φ hother hii
  let s : Bool → kˣ := fun j => cond j ϖ 1
  have hzs : ∀ (a : Type) [Fintype a] [DecidableEq a],
      leviTwo k a (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) = scalars (Two a (Fin 1)) s := by
    intro a _ _
    funext j
    cases j
    · exact (map_one (GeneralLinearGroup.scalar a : kˣ →* _)).symm
    · rfl
  have hdet : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) ϖ) = ϖ := by
    ext; simp [GeneralLinearGroup.scalar]
  have hzc : ∀ g : GL m k × GL (Fin 1) k, g * (1, GeneralLinearGroup.scalar (Fin 1) ϖ) =
      (1, GeneralLinearGroup.scalar (Fin 1) ϖ) * g := fun g =>
    (leviTwo k m (Fin 1)).injective (by rw [map_mul, map_mul, hzs, scalars_comm])
  have hrid : ∀ g y, TensorProduct.rid ℂ V' (extTensor π' (detRep (Fin 1) ξ) g y) =
      (detChar (Fin 1) ξ g.2 : ℂ) • π' g.1 (TensorProduct.rid ℂ V' y) := by
    intro g y
    induction y with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul v a => simp [detRep, smul_smul]
  have hσ : ∀ y, extTensor π' (detRep (Fin 1) ξ) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) y =
      (ξ ϖ : ℂ) • y := fun y => (TensorProduct.rid ℂ V').injective (by
    rw [hrid]; simp [hdet])
  obtain ⟨⟨q₁, h₁, k₁⟩, q₂, h₂, k₂⟩ := chain_ends
    (jac₂ e π (1, GeneralLinearGroup.scalar (Fin 1) ϖ)) (ξ ϖ : ℂ) N (fun t => (S t).toSubmodule)
    (congrArg Subrepresentation.toSubmodule h0) (congrArg Subrepresentation.toSubmodule hN) t₀
    fun t ht => (hother t ht).elim fun c hc =>
      ⟨Polynomial.X - Polynomial.C c, by simpa using sub_ne_zero.2 hc.1.symm, fun w hw => by
        simpa [Module.algebraMap_end_apply] using hc.2 w hw⟩
  obtain ⟨⟨p, hp, hps⟩, σ, hσi, hσj⟩ := split_step _ _ φ _ hzc _ hσ q₁ q₂ h₁ h₂ k₁ k₂
  obtain ⟨M, hM⟩ := exists_coatom hfl
  let τ := π'.quotient M.toSubmodule (fun g _ hv => M.apply_mem_toSubmodule g hv)
  have hmk : ∀ g v, M.toSubmodule.mkQ (π' g v) = τ g (M.toSubmodule.mkQ v) := fun _ _ => rfl
  have hτ : IsSmooth τ := (IsSubquotient.of_surjective (ρ := π') (σ := τ)
    ⟨M.toSubmodule.mkQ, fun g => LinearMap.ext (hmk g)⟩ M.toSubmodule.mkQ_surjective).isSmooth hπ'
  refine (?_ : ∃ F : V' →ₗ[ℂ] V' ⧸ M.toSubmodule, Function.Injective F ∧
    ∀ g v, F (π' g v) = τ g (F v)).elim fun F hF => isIrreducible_of_embed M hM F hF.1 hF.2
  have hnt : Nontrivial (V' ⧸ M.toSubmodule) := Submodule.Quotient.nontrivial_iff.2 fun h =>
    hM.1 (Subrepresentation.toSubmodule_injective h)
  have hsm : IsSmooth (lineRep (M := Two m (Fin 1)) τ (detChar (Fin 1) ξ)) :=
    isSmooth_twist (isSmooth_comp hτ _ (continuous_apply false))
      (hξ.detChar.comp _ (continuous_apply true))
  let P : (jac (two e) π).IntertwiningMap (lineRep (M := Two m (Fin 1)) τ (detChar (Fin 1) ξ)) :=
    ⟨M.toSubmodule.mkQ ∘ₗ (TensorProduct.rid ℂ V').toLinearMap ∘ₗ p, fun l => LinearMap.ext fun x => by
      obtain ⟨g, rfl⟩ := (leviTwo k m (Fin 1)).surjective l
      show M.toSubmodule.mkQ (TensorProduct.rid ℂ V' (p (jac₂ e π g x))) =
        (detChar (Fin 1) ξ g.2 : ℂ) • τ g.1 (M.toSubmodule.mkQ (TensorProduct.rid ℂ V' (p x)))
      rw [hp, hrid, map_smul, hmk]⟩
  have hP : Function.Surjective P :=
    M.toSubmodule.mkQ_surjective.comp ((TensorProduct.rid ℂ V').surjective.comp hps)
  obtain ⟨ι, hι⟩ := (Model.evalOne_bijective (two e) hπ _).2 P
  have hιi : Function.Injective ι := by
    refine (Representation.IsIrreducible.injective_or_eq_zero ι).resolve_right fun h => ?_
    obtain ⟨y, hy⟩ := exists_ne (0 : V' ⧸ M.toSubmodule)
    obtain ⟨x, rfl⟩ := hP y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine hy ?_
    rw [← hι, h]
    rfl
  have hJ := JacInj.jacMap_injective k _ _ _ (two e) _ _ _ _ ι (isSmooth_parInd _ _) hιi
  have hJi : ∀ g y, jacMap (two e) ι (σ (extTensor π' (detRep (Fin 1) ξ) g y)) =
      jac (two e) (parInd (two e) (lineRep (M := Two m (Fin 1)) τ (detChar (Fin 1) ξ)))
        (leviTwo k m (Fin 1) g) (jacMap (two e) ι (σ y)) := fun g y =>
    (congrArg (jacMap (two e) ι) (hσi g y)).trans
      ((jacMap (two e) ι).isIntertwining _ _ (leviTwo k m (Fin 1) g) (σ y))
  obtain ⟨N', b, hb⟩ := hG k Bool Bool n (Two m (Fin 1)) (Two m (Fin 1)) (two e) (two e)
  obtain ⟨T, -, h0', hN', hT⟩ := hb _ _ hsm
  have key := embed_of_cells τ (detChar (Fin 1) ξ) _ N' b T h0' hN' hT s rfl (ξ ϖ : ℂ)
    (fun d f hd => by
      let κ : ∀ j, Two (Fin (d false)) (Fin 1) j ≃ Fin (d j) := fun j => match j with
        | false => Equiv.refl _
        | true => finCongr hd.symm
      let e' : Fin (d false) ⊕ Fin 1 ≃ m :=
        (two (Equiv.refl _)).symm.trans ((Equiv.sigmaCongrRight κ).trans f)
      refine (hii _ e').imp fun q hq => ⟨hq.1, ?_⟩
      refine aeval_jac_eq_zero (two e') f κ (by rintro (_ | _) i <;> rfl) M.toSubmodule.mkQ hmk
        M.toSubmodule.mkQ_surjective s q ?_
      rw [← hzs]
      exact hq.2)
    ((jacMap (two e) ι).toLinearMap ∘ₗ σ) (hJ.comp hσj) _ hJi _ (hzs m) hσ
  refine key.elim fun F hF => ⟨F ∘ₗ (TensorProduct.rid ℂ V').symm.toLinearMap,
    hF.1.comp (TensorProduct.rid ℂ V').symm.injective, fun g v => ?_⟩
  have h1 : (TensorProduct.rid ℂ V').symm (π' g v) =
      extTensor π' (detRep (Fin 1) ξ) (g, 1) ((TensorProduct.rid ℂ V').symm v) := by simp
  have h2 := hF.2 (g, 1) ((TensorProduct.rid ℂ V').symm v)
  rw [← h1, lineRep_apply] at h2
  refine h2.trans ?_
  show ((detChar (Fin 1) ξ 1 : ℂˣ) : ℂ) • τ g _ = _
  rw [map_one, Units.val_one, one_smul]
  rfl
end GlobalTheory.RightEnd
