-- Prove2me | solution 1 for GlobalTheory.CxUnfoldGen.cls_eq_of_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:32.366807+00:00
-- url     : https://prove2.me/submissions/b7aab237-39bd-445c-960a-c56af7db8b48

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
import Theorems.hex_e7.hex_73.Thm_GlobalTheory_CxUnfoldGen_finsum_orbit_prod_line
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_CxUnfoldGen_cosetVal_smul
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_CxUnfoldGen_pointSum_centralizer_eq
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_CxUnfoldGen_finsum_mul_const_complex
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_72.hex_0a.Thm_GlobalTheory_LKCount_LeftCosets_mk_rep
import Theorems.hex_0a.hex_39.Thm_GlobalTheory_LKCx_fixL_conj_iff
import Theorems.hex_90.hex_c8.Thm_GlobalTheory_LKCx_pos_iff_smul_toV
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
namespace GlobalTheory.CxUnfoldGen
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (wt : Polynomial G.F → ℂ) (Kf : Subgroup G.GAf) (f : G.GAf → ℂ), (∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) → ∀ (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), (∀ k ∈ K', ∀ g, f' (k⁻¹ * g * k) = f' g) → ∀ (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t), (∀ (y₀ : grp G β) (h : G.GAf), f (h⁻¹ * toAfF G β x t hx y₀ * h) ≠ 0 → ∀ z z' : Fin G.n → ℂ, 0 < (star z ⬝ᵥ (herm G v β *ᵥ z)).re → 0 < (star z' ⬝ᵥ (herm G v β *ᵥ z')).re → FixL G v β y₀ z → FixL G v β y₀ z' → ∃ c : ℂ, z' = c • z) → ∀ y₀ : grp G β, ∑ᶠ o : MulAction.orbitRel.Quotient (Subgroup.centralizer {y₀}) (GlobalTheory.CxUnfold.Ys G v β x t hx Kf K'), ((Nat.card (MulAction.stabilizer (grp G β) (Quotient.out o) ⊓ Subgroup.centralizer {y₀} : Subgroup (grp G β)) : ℕ) : ℂ)⁻¹ * GlobalTheory.CxUnfold.cxF G v wt β x t hx Kf f K' f' (Quotient.out o) y₀ = if (∃ z : Fin G.n → ℂ, 0 < (star z ⬝ᵥ (herm G v β *ᵥ z)).re ∧ FixL G v β y₀ z) then wt (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) * pointSum ((toAfF G β x t hx).comp (Subgroup.centralizer {y₀}).subtype) ((toP1 G β).comp (Subgroup.centralizer {y₀}).subtype) (MonoidHom.id (Gr G 1)) Kf K' (toAfF G β x t hx y₀) (toP1 G β y₀) f f' else 0 := by
  intro p _ G v wt Kf f hf₁ K' f' hφ β x t hx huniq' y₀
  set Z := Subgroup.centralizer {y₀} with hZ
  have hcomm : ∀ η ∈ Z, η * y₀ = y₀ * η := by
    intro η hη
    exact ((Subgroup.mem_centralizer_iff.1 hη) y₀ (Set.mem_singleton _)).symm
  by_cases hpos : ∃ z : Fin G.n → ℂ, 0 < (star z ⬝ᵥ (herm G v β *ᵥ z)).re ∧ FixL G v β y₀ z
  swap
  · rw [if_neg hpos]
    refine finsum_eq_zero_of_forall_eq_zero fun o => ?_
    rw [cxF, if_neg (fun h => hpos ⟨_, h⟩), mul_zero]
  rw [if_pos hpos]
  obtain ⟨z₀, hz₀pos, hz₀fix⟩ := hpos
  by_cases hf0 : ∃ h, f (h⁻¹ * toAfF G β x t hx y₀ * h) ≠ 0
  swap
  · push_neg at hf0
    have hl : ∀ o : MulAction.orbitRel.Quotient Z (Ys G v β x t hx Kf K'),
        cxF G v wt β x t hx Kf f K' f' (Quotient.out o) y₀ = 0 := by
      intro o
      rw [cxF]
      split_ifs
      · rw [hf0, zero_mul, zero_mul]
      · rfl
    simp only [hl, mul_zero, finsum_zero, pointSum, hf0, zero_mul]
  obtain ⟨h₀, hh₀⟩ := hf0
  have huniq : ∀ z', 0 < (star z' ⬝ᵥ (herm G v β *ᵥ z')).re → FixL G v β y₀ z' → ∃ c : ℂ, z' = c • z₀ :=
    fun z' hp hfx => huniq' y₀ h₀ hh₀ z₀ z' hz₀pos hp hz₀fix hfx
  have hz₀ne : z₀ ≠ 0 := by
    rintro rfl; simp at hz₀pos
  let l₀ : PLv G v β := Projectivization.mk ℂ z₀ hz₀ne

  have hl₀ : ∀ ζ ∈ Z, ζ • l₀ = l₀ := by
    intro ζ hζ
    change Projectivization.map _ _ (Projectivization.mk ℂ z₀ hz₀ne) = Projectivization.mk ℂ z₀ hz₀ne
    rw [Projectivization.map_mk]
    have hp := (GlobalTheory.LKCx.pos_iff_smul_toV p G v β ζ z₀ 1 one_ne_zero).1 hz₀pos
    rw [one_smul] at hp
    have hfx := (GlobalTheory.LKCx.fixL_conj_iff p G v β y₀ ζ z₀).1 hz₀fix
    rw [hcomm ζ hζ, mul_inv_cancel_right] at hfx
    obtain ⟨c, hc⟩ := huniq _ hp hfx
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨c, by rw [Matrix.toLin'_apply]; exact hc.symm⟩

  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (Projectivization.rep_nonzero (l₀ : Projectivization ℂ (Fin G.n → ℂ))) hz₀ne).1
    (Projectivization.mk_rep (l₀ : Projectivization ℂ (Fin G.n → ℂ)))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact Projectivization.rep_nonzero (l₀ : Projectivization ℂ (Fin G.n → ℂ)) (by rw [← ha, zero_smul])
  set F : Ys G v β x t hx Kf K' → ℂ := fun b => cxF G v wt β x t hx Kf f K' f' b y₀ with hF
  set c : LeftCosets ((toAfF G β x t hx).prod (toP1 G β)) (Kf.prod K') → ℂ := fun u =>
    cosetVal (toAfF G β x t hx) (toP1 G β) Kf K' (toAfF G β x t hx y₀) (toP1 G β y₀) f f' u *
      wt (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) with hc
  have hF0 : ∀ u l, l ≠ l₀ → F (u, l) = 0 := by
    intro u l hl
    simp only [hF]
    rw [cxF, if_neg]
    rintro ⟨hp, hfx⟩
    obtain ⟨d, hd⟩ := huniq _ hp hfx
    apply hl
    exact (Projectivization.mk_rep (l : Projectivization ℂ (Fin G.n → ℂ))).symm.trans
      ((Projectivization.mk_eq_mk_iff' ℂ _ _ (Projectivization.rep_nonzero _) hz₀ne).2 ⟨d, hd.symm⟩)
  have hF1 : ∀ u, F (u, l₀) = c u := by
    intro u
    simp only [hF, hc]
    rw [cxF, if_pos]
    · rfl
    refine ⟨?_, ?_⟩
    · have hp := (GlobalTheory.LKCx.pos_iff_smul_toV p G v β 1 z₀ a ha0).1 hz₀pos
      have e : ((toV G v β 1 : GL (Fin G.n) ℂ) : Matrix (Fin G.n) (Fin G.n) ℂ) *ᵥ z₀ = z₀ := by simp
      rw [e, ha] at hp
      exact hp
    · obtain ⟨d, hd⟩ := hz₀fix
      refine ⟨d, ?_⟩
      rw [← ha, Matrix.mulVec_smul, hd, smul_comm]
  have hcinv : ∀ ζ ∈ Z, ∀ u, c (ζ • u) = c u := by
    intro ζ hζ u
    simp only [hc]
    rw [cosetVal_smul (toAfF G β x t hx) (toP1 G β) _ _ hf₁ hφ ζ
      (by rw [← map_mul, ← map_mul, hcomm ζ hζ]) (by rw [← map_mul, ← map_mul, hcomm ζ hζ])]
  refine (finsum_orbit_prod_line Z l₀ hl₀ F c hF0 hF1 hcinv).trans ?_
  rw [pointSum_centralizer_eq (toAfF G β x t hx) (toP1 G β) hf₁ hφ y₀, mul_comm, ← finsum_mul_const_complex]
  refine finsum_congr fun o => ?_
  simp only [hc]
  ring
end GlobalTheory.CxUnfoldGen
