-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.pf_Glob2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:36:47.234333+00:00
-- url     : https://prove2.me/submissions/60977f63-640b-4e8b-a421-0b88db894c86

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_1d.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsClosedEmbeddingSlice
import Theorems.hex_3f.hex_cb.Thm_PositivityTheory_Rg_BcB_CV_Glob2Aux_exists_haar_map
import Theorems.hex_7b.hex_e7.Thm_PositivityTheory_Rg_BcB_CV_Glob2Aux_isClosedEmbedding_slice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 Glob2Aux
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.SplitAt2 → PositivityTheory.Rg.BcB.CV.LocTor → PositivityTheory.Rg.BcB.CV.QMap → PositivityTheory.Rg.BcB.CV.QProd → PositivityTheory.Rg.BcB.CV.TwoVanish → PositivityTheory.Rg.BcB.CV.Ploc → PositivityTheory.Rg.BcB.CV.FamAt → PositivityTheory.Rg.BcB.CV.AdTop → PositivityTheory.Rg.BcB.CV.Glob2 := by
  intro hS hLT hQM hQP hTV hPl hFA hAT
  intro E _ _ _ _ n m _ _ μ _ d ν _ _ Wof a V τ φ hm hP hV hVa hφ hVC
  obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne (InfinitePlace E)
  obtain ⟨G', iG, iT, iTG, iLC, iSC, iM, iB, iMGL, iBGL, e, μ₁, μ₂, θ', hμ₁, hμ₂, -, he1, hev1, hev2, heθ, hcent⟩ :=
    hS E n v₁ v₂ hv μ
  have := hμ₁
  have := hμ₂
  obtain ⟨hLCA, hT2A, hSCA, hθc, hdegm, -⟩ := hAT E n
  have := hLCA
  have := hT2A
  have := hSCA
  have hmem : ∀ g, g ∈ adCent d ↔ e g ∈ ((twCent (thC n) (locGL v₁ d)).prod (twCent (thC n) (locGL v₂ d))).prod
      (twCent θ' (e (ratGL E n d)).2) := by
    intro g
    rw [← hcent d, Subgroup.mem_map]
    constructor
    · intro h; exact ⟨g, h, rfl⟩
    · rintro ⟨x, hx, hxg⟩
      change e x = e g at hxg
      have : x = g := by rw [← e.symm_apply_apply x, hxg, e.symm_apply_apply]
      rwa [← this]
  have hE1 : ∀ t ∈ twCent (thC n) (locGL v₁ d), embInf n v₁ t ∈ adCent d := fun t ht =>
    (hmem _).2 (by rw [hev1]; exact Subgroup.mem_prod.2 ⟨Subgroup.mem_prod.2 ⟨ht, one_mem _⟩, one_mem _⟩)
  have hE2 : ∀ t ∈ twCent (thC n) (locGL v₂ d), embInf n v₂ t ∈ adCent d := fun t ht =>
    (hmem _).2 (by rw [hev2]; exact Subgroup.mem_prod.2 ⟨Subgroup.mem_prod.2 ⟨one_mem _, ht⟩, one_mem _⟩)
  obtain ⟨hsep₁, hL₁⟩ := hFA E n m d Wof a V v₁ hP hVa hE1
  obtain ⟨hsep₂, hL₂⟩ := hFA E n m d Wof a V v₂ hP hVa hE2
  obtain ⟨hcl₁, hcomm₁, -, hLC, hSC⟩ := hLT n _ hsep₁
  obtain ⟨hcl₂, hcomm₂, -, -, -⟩ := hLT n _ hsep₂
  have := hLC
  have := hSC
  have : T2Space ((GL (Fin n) ℂ × GL (Fin n) ℂ) × G') := e.symm.toHomeomorph.isEmbedding.t2Space
  have : T2Space G' := (isEmbedding_prodMkRight ((1 : GL (Fin n) ℂ × GL (Fin n) ℂ))).t2Space

  have hclP : IsClosed (((twCent (thC n) (locGL v₁ d)).prod (twCent (thC n) (locGL v₂ d)) : Subgroup _) :
      Set (GL (Fin n) ℂ × GL (Fin n) ℂ)) := by
    rw [Subgroup.coe_prod]; exact hcl₁.prod hcl₂
  have hcommP : ∀ s ∈ (twCent (thC n) (locGL v₁ d)).prod (twCent (thC n) (locGL v₂ d)),
      ∀ t ∈ (twCent (thC n) (locGL v₁ d)).prod (twCent (thC n) (locGL v₂ d)), s * t = t * s := by
    intro s hs t ht
    rw [Subgroup.mem_prod] at hs ht
    exact Prod.ext (hcomm₁ _ hs.1 _ ht.1) (hcomm₂ _ hs.2 _ ht.2)
  have hcl3 : IsClosed (twCent θ' (e (ratGL E n d)).2 : Set G') := by
    have hA : IsClosed ((((twCent (thC n) (locGL v₁ d)).prod (twCent (thC n) (locGL v₂ d))).prod
        (twCent θ' (e (ratGL E n d)).2) : Subgroup _) : Set ((GL (Fin n) ℂ × GL (Fin n) ℂ) × G')) := by
      rw [← hcent d, Subgroup.coe_map]
      exact e.toHomeomorph.isClosedMap _ hP.closed
    have h2 := hA.preimage (f := fun g : G' => ((1 : GL (Fin n) ℂ × GL (Fin n) ℂ), g))
      (continuous_const.prodMk continuous_id)
    convert h2 using 1
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_prod, one_mem, and_self, true_and]
  have hcomm3 : ∀ s ∈ twCent θ' (e (ratGL E n d)).2, ∀ t ∈ twCent θ' (e (ratGL E n d)).2, s * t = t * s := by
    intro s hs t ht
    have hs' : e.symm ((1, 1), s) ∈ adCent d := (hmem _).2 (by
      rw [e.apply_symm_apply]; exact Subgroup.mem_prod.2 ⟨Subgroup.mem_prod.2 ⟨one_mem _, one_mem _⟩, hs⟩)
    have ht' : e.symm ((1, 1), t) ∈ adCent d := (hmem _).2 (by
      rw [e.apply_symm_apply]; exact Subgroup.mem_prod.2 ⟨Subgroup.mem_prod.2 ⟨one_mem _, one_mem _⟩, ht⟩)
    have h := congrArg e (hP.comm _ hs' _ ht')
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h
    exact congrArg Prod.snd h
  have : SigmaFinite μ₁ := inferInstance
  have : SigmaFinite μ₂ := inferInstance
  have : (μ₁.prod μ₁).IsHaarMeasure := inferInstance
  have : ((μ₁.prod μ₁).prod μ₂).IsHaarMeasure := inferInstance
  obtain ⟨ν', hν'1, hν'2⟩ := exists_haar_map e (adCent d) ν _ (hcent d)
  have := hν'1
  have := hν'2

  have hFm : Measurable fun x => φ (twConj (thetaA E n) x (ratGL E n d)) * V (yOf τ Wof x) := by
    have h1 : Continuous fun x : GA E n => twConj (thetaA E n) x (ratGL E n d) :=
      (continuous_inv.mul continuous_const).mul hθc
    refine (hφ.cont.comp h1).measurable.mul (hV.meas.comp (measurable_pi_lambda _ fun e' => ?_))
    have := hdegm (Wof e')
    rw [← BorelSpace.measurable_eq] at this
    exact measurable_const.sub this
  have hFi : ∀ t ∈ adCent d, ∀ x, φ (twConj (thetaA E n) (t * x) (ratGL E n d)) * V (yOf τ Wof (t * x)) =
      φ (twConj (thetaA E n) x (ratGL E n d)) * V (yOf τ Wof x) := by
    intro t ht x
    have ht' : t⁻¹ * ratGL E n d * thetaA E n t = ratGL E n d := ht
    have h1 : twConj (thetaA E n) (t * x) (ratGL E n d) = twConj (thetaA E n) x (ratGL E n d) := by
      calc (t * x)⁻¹ * ratGL E n d * thetaA E n (t * x)
          = x⁻¹ * (t⁻¹ * ratGL E n d * thetaA E n t) * thetaA E n x := by rw [map_mul]; group
        _ = x⁻¹ * ratGL E n d * thetaA E n x := by rw [ht']
    have h2 : yOf τ Wof (t * x) = fun e' => yOf τ Wof x e' - sdot e' (a t) := by
      funext e'
      simp only [yOf, hP.degT t ht x e']
      ring
    rw [h1, h2, hVa t ht]
  refine hQM (GA E n) ((GL (Fin n) ℂ × GL (Fin n) ℂ) × G') e μ ((μ₁.prod μ₁).prod μ₂) (adCent d) _ ν ν'
    (fun x => φ (twConj (thetaA E n) x (ratGL E n d)) * V (yOf τ Wof x)) hP.closed (hcent d) hFm hFi ?_
  refine hQP (GL (Fin n) ℂ × GL (Fin n) ℂ) G' (μ₁.prod μ₁) μ₂ _ _ ν' _ hclP hcl3 hcommP hcomm3
    (hFm.comp e.symm.continuous.measurable) ?_ (Or.inl ?_)
  · intro t ht x
    show _ * _ = _ * _
    rw [map_mul]
    exact hFi _ ((hmem _).2 (by rw [e.apply_symm_apply]; exact ht)) _
  intro ν₁ _ _ x'

  have hPl7 : ∀ v, GeneralLinearGroup.map (cV v) (ratGL E n d) = locGL v d := fun v =>
    (hPl E n v ⊥).2.2.2.2.2.2.1 d
  have hδ : e (ratGL E n d) = ((locGL v₁ d, locGL v₂ d), (e (ratGL E n d)).2) := by
    have h := he1 (ratGL E n d)
    rw [hPl7 v₁, hPl7 v₂] at h
    exact Prod.ext h rfl
  have hproj : ∀ y : (GL (Fin n) ℂ × GL (Fin n) ℂ) × G',
      GeneralLinearGroup.map (cV v₁) (e.symm y) = y.1.1 ∧ GeneralLinearGroup.map (cV v₂) (e.symm y) = y.1.2 := by
    intro y
    have h := he1 (e.symm y)
    rw [e.apply_symm_apply] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  set g' := twConj θ' x' (e (ratGL E n d)).2 with hg'
  set g0 := e.symm (((1 : GL (Fin n) ℂ), (1 : GL (Fin n) ℂ)), x') with hg0
  set f : GL (Fin n) ℂ × GL (Fin n) ℂ → ℂ := fun g => φ (e.symm (g, g')) with hf
  set z : (Fin m → SignType) → ℝ := fun e' => yOf τ Wof g0 e' - pAt Wof v₁ 1 e' - pAt Wof v₂ 1 e' with hz
  have hsplit : ∀ x₁ x₂ : GL (Fin n) ℂ, e.symm ((x₁, x₂), x') = embInf n v₁ x₁ * (embInf n v₂ x₂ * g0) := by
    intro x₁ x₂
    rw [← e.symm_apply_apply (embInf n v₁ x₁ * (embInf n v₂ x₂ * g0))]
    congr 1
    rw [map_mul, map_mul, hev1, hev2, hg0, e.apply_symm_apply]
    simp
  have hφpart : ∀ x₁ x₂ : GL (Fin n) ℂ, twConj (thetaA E n) (e.symm ((x₁, x₂), x')) (ratGL E n d) =
      e.symm ((twConj (thC n) x₁ (locGL v₁ d), twConj (thC n) x₂ (locGL v₂ d)), g') := by
    intro x₁ x₂
    rw [← e.symm_apply_apply (twConj (thetaA E n) (e.symm ((x₁, x₂), x')) (ratGL E n d))]
    congr 1
    simp only [twConj, map_mul, map_inv, heθ, e.apply_symm_apply]
    rw [hδ, hg']
    rfl
  have hVpart : ∀ x₁ x₂ : GL (Fin n) ℂ, yOf τ Wof (e.symm ((x₁, x₂), x')) = pAt Wof v₁ x₁ + pAt Wof v₂ x₂ + z := by
    intro x₁ x₂
    funext e'
    have hh : e (embInf n v₂ x₂ * g0) = ((1, x₂), x') := by
      rw [map_mul, hev2, hg0, e.apply_symm_apply]; simp
    have hc1 : GeneralLinearGroup.map (cV v₁) (embInf n v₂ x₂ * g0) = 1 := by
      have h := (hproj (e (embInf n v₂ x₂ * g0))).1
      rw [e.symm_apply_apply, hh] at h
      exact h
    have hc0 : GeneralLinearGroup.map (cV v₂) g0 = 1 := (hproj _).2
    have h8a := (hPl E n v₁ (Wof e')).2.2.2.2.2.2.2 x₁ (embInf n v₂ x₂ * g0)
    have h8b := (hPl E n v₂ (Wof e')).2.2.2.2.2.2.2 x₂ g0
    rw [hc1, mul_one] at h8a
    rw [hc0, mul_one] at h8b
    rw [hsplit]
    simp only [yOf, pAt, Pi.add_apply, hz]
    linarith
  have hkey : (fun x₁ : GL (Fin n) ℂ × GL (Fin n) ℂ =>
      φ (twConj (thetaA E n) (e.symm (x₁, x')) (ratGL E n d)) * V (yOf τ Wof (e.symm (x₁, x')))) =
      fun x => f (twConj (thC n) x.1 (locGL v₁ d), twConj (thC n) x.2 (locGL v₂ d)) *
        V (pAt Wof v₁ x.1 + pAt Wof v₂ x.2 + z) := by
    funext x
    obtain ⟨x₁, x₂⟩ := x
    rw [hφpart, hVpart]
  have hz0 : z 0 = 0 := by
    have hr : Module.finrank E (Wof 0) = 0 := by rw [hP.zero]; exact finrank_bot E _
    have h1 := (hPl E n v₁ (Wof 0)).2.2.2.1 hP.zero
    have h2 := (hPl E n v₂ (Wof 0)).2.2.2.1 hP.zero
    simp only [hz, yOf, pAt, prof, hr, h1.1, h2.1, h1.2 g0]
    simp
  have hfc : Continuous f := hφ.cont.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hfs : HasCompactSupport f :=
    hφ.supp.comp_isClosedEmbedding (e.symm.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_slice g'))
  have hvc1 : ∀ g, VeryCusp fun x => f (x, g) := by
    intro g
    have h := hVC v₁ (e.symm ((1, g), g')) (hproj _).1
    have heq : (fun x => f (x, g)) = fun x => φ (embInf n v₁ x * e.symm ((1, g), g')) := by
      funext x
      simp only [hf]
      congr 1
      rw [← e.symm_apply_apply (embInf n v₁ x * e.symm ((1, g), g')), map_mul, hev1, e.apply_symm_apply]
      simp
    rw [heq]; exact h
  have hvc2 : ∀ g, VeryCusp fun x => f (g, x) := by
    intro g
    have h := hVC v₂ (e.symm ((g, 1), g')) (hproj _).2
    have heq : (fun x => f (g, x)) = fun x => φ (embInf n v₂ x * e.symm ((g, 1), g')) := by
      funext x
      simp only [hf]
      congr 1
      rw [← e.symm_apply_apply (embInf n v₂ x * e.symm ((g, 1), g')), map_mul, hev2, e.apply_symm_apply]
      simp
    rw [heq]; exact h
  exact (congrArg (quotIntegral (μ₁.prod μ₁) _ ν₁) hkey).trans
    (hTV n m μ₁ (locGL v₁ d) (locGL v₂ d) ν₁ f V (pAt Wof v₁) (pAt Wof v₂) z hm hsep₁ hsep₂ hfc hfs hvc1 hvc2 hV
      hL₁ hL₂ hz0)
end PositivityTheory.Rg.BcB.CV
