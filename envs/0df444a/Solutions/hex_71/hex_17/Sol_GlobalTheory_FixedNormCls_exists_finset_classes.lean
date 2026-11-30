-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.exists_finset_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:58.149137+00:00
-- url     : https://prove2.me/submissions/1320d114-8ed5-490e-951f-d61ddbfd4eaa

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_bf.hex_64.Thm_GlobalTheory_FixedNormCls_ord_mul
import Theorems.hex_2f.hex_b5.Thm_GlobalTheory_FixedNormCls_ord_eq_zero_iff
import Theorems.hex_0d.hex_9e.Thm_GlobalTheory_FixedNormCls_exists_local
import Theorems.hex_8a.hex_da.Thm_GlobalTheory_FixedNormCls_exists_rat_of_divisor
import Theorems.hex_85.hex_ef.Thm_GlobalTheory_FixedNormCls_exists_finset_divisor_cover
import Theorems.hex_38.hex_4f.Thm_GlobalTheory_FixedNormCls_finite_valuation_ne_one
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_FixedNormCls_finite_under
import Theorems.hex_44.hex_92.Thm_GlobalTheory_FixedNormCls_under_conj
import Theorems.hex_12.hex_56.Thm_GlobalTheory_FixedNormCls_ord_conj
import Theorems.hex_43.hex_34.Thm_GlobalTheory_FixedNormCls_valuation_rat_eq
import Theorems.hex_60.hex_7a.Thm_GlobalTheory_FixedNormCls_log_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
import Theorems.hex_11.hex_0c.Thm_GlobalTheory_units_fixed_eq_mul_mul_conj
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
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
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls
namespace GlobalTheory.FixedNormCls
theorem _root_.solution (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L) (hc : ∀ x, c (c x) = x)
    (S : Finset (HeightOneSpectrum ℤ)) (X : Set L)
    (hX : ∀ a ∈ X, a ≠ 0 ∧ c a = a ∧ ∀ v ∉ S, ∃ (r : (v.adicCompletion ℚ)ˣ) (y : (v.adicCompletion ℚ ⊗[ℚ] L)ˣ),
          (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a =
            algebraMap (v.adicCompletion ℚ) (v.adicCompletion ℚ ⊗[ℚ] L) (r : v.adicCompletion ℚ) *
            ((y : v.adicCompletion ℚ ⊗[ℚ] L) * Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) c y)) :
    ∃ R : Finset L, ∀ a ∈ X, ∃ b ∈ R, ∃ (q : ℚ) (z : L), q ≠ 0 ∧ z ≠ 0 ∧
      a = algebraMap ℚ L q * b * (z * c z) := by
  classical
  let WS : Finset (HeightOneSpectrum (𝓞 L)) := (finite_under L S).toFinset
  obtain ⟨F, hF⟩ := exists_finset_divisor_cover L
  obtain ⟨S₆, hS₆⟩ := GlobalTheory.units_fixed_eq_mul_mul_conj L c hc
  let Φ : Finset (HeightOneSpectrum (𝓞 L) → ℤ) := (WS.powerset ×ˢ F).image
    (fun p w => (if w ∈ p.1 then 1 else 0) + p.2 w + p.2 (conjEquiv c hc • w))
  let P : (HeightOneSpectrum (𝓞 L) → ℤ) → L → Prop := fun φ b => b ≠ 0 ∧ c b = b ∧ ∀ w, ord w b = φ w
  let B : (HeightOneSpectrum (𝓞 L) → ℤ) → L := fun φ => if h : ∃ b, P φ b then h.choose else 1
  have hB : ∀ φ b, P φ b → P φ (B φ) := fun φ b hb => by
    have h : ∃ b, P φ b := ⟨b, hb⟩
    simp only [B, dif_pos h]
    exact h.choose_spec
  refine ⟨(Φ ×ˢ S₆).image (fun p => B p.1 * p.2), fun a ha => ?_⟩
  obtain ⟨ha0, hca, hloc⟩ := hX a ha
  have hl : ∀ v : HeightOneSpectrum ℤ, v ∉ S → ∃ (q : ℚ) (z : L), q ≠ 0 ∧ z ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        w.valuation L a = w.valuation L (algebraMap ℚ L q * (z * c z)) := by
    intro v hv
    obtain ⟨r, y, h⟩ := hloc v hv
    exact exists_local L c v a ha0 r y h
  choose! qv zv hqv hzv hval using hl
  have hTfin : ((fun w : HeightOneSpectrum (𝓞 L) => w.under ℤ) '' {w | w.valuation L a ≠ 1}).Finite :=
    (finite_valuation_ne_one L ha0).image _
  let T : Finset (HeightOneSpectrum ℤ) := hTfin.toFinset
  have hT : ∀ w : HeightOneSpectrum (𝓞 L), w.under ℤ ∉ T → w.valuation L a = 1 := by
    intro w hw
    by_contra h
    exact hw (hTfin.mem_toFinset.2 ⟨w, h, rfl⟩)
  let k : HeightOneSpectrum ℤ → ℤ := fun v =>
    if v ∈ T ∧ v ∉ S then -WithZero.log (v.valuation ℚ (qv v)) else 0
  have hk : ∀ᶠ v in Filter.cofinite, k v = 0 := by
    refine Filter.eventually_cofinite.2 ((T.finite_toSet).subset fun v hv => ?_)
    by_contra h
    exact hv (if_neg (fun h' => h h'.1))
  obtain ⟨Q, hQ0, hQ⟩ := exists_rat_of_divisor k hk
  let n : HeightOneSpectrum (𝓞 L) → ℤ := fun w =>
    if w.under ℤ ∈ S then ord w a / 2 else if w.under ℤ ∈ T then ord w (zv (w.under ℤ)) else 0
  have hn : ∀ᶠ w in Filter.cofinite, n w = 0 := by
    refine Filter.eventually_cofinite.2 ((finite_under L (S ∪ T)).subset fun w hw => ?_)
    simp only [Set.mem_setOf_eq, Finset.mem_union] at hw ⊢
    by_contra h
    push_neg at h
    exact hw (by simp only [n, if_neg h.1, if_neg h.2])
  obtain ⟨f, hfF, z₁, hz₁, hnf⟩ := hF n hn
  let Δ : Finset (HeightOneSpectrum (𝓞 L)) := WS.filter (fun w => ord w a % 2 = 1)
  let φ : HeightOneSpectrum (𝓞 L) → ℤ := fun w => (if w ∈ Δ then 1 else 0) + f w + f (conjEquiv c hc • w)
  have hφ : φ ∈ Φ := Finset.mem_image.2 ⟨(Δ, f), Finset.mem_product.2
    ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hfF⟩, rfl⟩
  have hQw : ∀ w : HeightOneSpectrum (𝓞 L), ord w (algebraMap ℚ L Q) =
      if w.under ℤ ∈ T ∧ w.under ℤ ∉ S then ord w (algebraMap ℚ L (qv (w.under ℤ))) else 0 := by
    intro w
    have h := hQ (w.under ℤ)
    simp only [k] at h
    split_ifs with hc'
    · rw [if_pos hc'] at h
      have hq0 := hqv _ hc'.2
      have e : (w.under ℤ).valuation ℚ Q = (w.under ℤ).valuation ℚ (qv (w.under ℤ)) :=
        log_injective ((Valuation.ne_zero_iff _).2 hQ0) ((Valuation.ne_zero_iff _).2 hq0) (by omega)
      simp only [ord, valuation_rat_eq L w e]
    · rw [if_neg hc'] at h
      have e : (w.under ℤ).valuation ℚ Q = (w.under ℤ).valuation ℚ 1 := by
        rw [map_one]
        exact log_injective ((Valuation.ne_zero_iff _).2 hQ0) one_ne_zero (by rw [WithZero.log_one]; omega)
      simp only [ord, valuation_rat_eq L w e, map_one, WithZero.log_one, neg_zero]
  have hQ0' : algebraMap ℚ L Q ≠ 0 := by simpa using hQ0
  have hkey : ∀ w : HeightOneSpectrum (𝓞 L), ord w a = ord w (algebraMap ℚ L Q) + n w +
      n (conjEquiv c hc • w) + (if w ∈ Δ then 1 else 0) := by
    intro w
    have hu := under_conj L c hc w
    have hσa : ord (conjEquiv c hc • w) a = ord w a := by rw [← ord_conj L c hc, hca]
    rw [hQw w]
    by_cases hS : w.under ℤ ∈ S
    · have hWS : w ∈ WS := (finite_under L S).mem_toFinset.2 hS
      rw [if_neg (fun h => h.2 hS)]
      simp only [n, hu, if_pos hS, hσa, Δ, Finset.mem_filter, hWS, true_and, not_true, and_false, if_false]
      split_ifs with h2 <;> omega
    · have hnWS : w ∉ Δ := fun h => hS ((finite_under L S).mem_toFinset.1 (Finset.mem_filter.1 h).1)
      by_cases hT' : w.under ℤ ∈ T
      · haveI : w.asIdeal.LiesOver (w.under ℤ).asIdeal := ⟨HeightOneSpectrum.under_asIdeal ℤ w⟩
        have hv := hval (w.under ℤ) hS w inferInstance
        have hq0 : algebraMap ℚ L (qv (w.under ℤ)) ≠ 0 := by simpa using hqv _ hS
        have hz0 := hzv _ hS
        have hcz0 : c (zv (w.under ℤ)) ≠ 0 := fun h => hz0 (by rw [← hc (zv _), h, map_zero])
        have e : ord w a = ord w (algebraMap ℚ L (qv (w.under ℤ))) + ord w (zv (w.under ℤ)) +
            ord w (c (zv (w.under ℤ))) := by
          simp only [ord] at *
          rw [hv, map_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hq0)
            (mul_ne_zero ((Valuation.ne_zero_iff _).2 hz0) ((Valuation.ne_zero_iff _).2 hcz0)),
            WithZero.log_mul ((Valuation.ne_zero_iff _).2 hz0) ((Valuation.ne_zero_iff _).2 hcz0)]
          ring
        rw [e, ord_conj L c hc, if_pos ⟨hT', hS⟩]
        simp only [n, hu, if_neg hS, if_pos hT', hnWS, if_false, hT', not_false_eq_true, and_self, if_true]
        ring
      · have h1 := hT w hT'
        have e : ord w a = 0 := (ord_eq_zero_iff w ha0).2 h1
        rw [if_neg (fun h => hT' h.1)]
        simp only [n, hu, if_neg hS, if_neg hT', hnWS, if_false, e]
        ring

  have hcz₁ : c z₁ ≠ 0 := fun h => hz₁ (by rw [← hc z₁, h, map_zero])
  have hden : algebraMap ℚ L Q * (z₁ * c z₁) ≠ 0 := mul_ne_zero hQ0' (mul_ne_zero hz₁ hcz₁)
  set b : L := a / (algebraMap ℚ L Q * (z₁ * c z₁)) with hbdef
  have hb0 : b ≠ 0 := div_ne_zero ha0 hden
  have hab : a = b * (algebraMap ℚ L Q * (z₁ * c z₁)) := by rw [hbdef, div_mul_cancel₀ _ hden]
  have hPb : P φ b := by
    refine ⟨hb0, ?_, fun w => ?_⟩
    · rw [hbdef, map_div₀, map_mul, map_mul, hca, hc, AlgHom.commutes, mul_comm (c z₁) z₁]
    · have e := hkey w
      rw [hab, ord_mul w hb0 hden, ord_mul w hQ0' (mul_ne_zero hz₁ hcz₁), ord_mul w hz₁ hcz₁,
        ord_conj L c hc, hnf w, hnf (conjEquiv c hc • w)] at e
      simp only [φ]
      linarith
  obtain ⟨hb₀0, hcb₀, hordb₀⟩ := hB φ b hPb

  set ε : L := b / B φ with hεdef
  have hε0 : ε ≠ 0 := div_ne_zero hb0 hb₀0
  have hεv : ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L ε = 1 := by
    intro w
    rw [← ord_eq_zero_iff w hε0]
    have e : b = ε * B φ := by rw [hεdef, div_mul_cancel₀ _ hb₀0]
    have e2 := congrArg (ord w) e
    rw [ord_mul w hε0 hb₀0, hPb.2.2 w, hordb₀ w] at e2
    linarith
  let εu : Lˣ := Units.mk0 ε hε0
  have hint : ∀ x : L, (∀ w : HeightOneSpectrum (𝓞 L), w.valuation L x = 1) → IsIntegral ℤ x := by
    intro x hx
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L x (fun w => (hx w).le)
    rw [← hy]
    exact y.isIntegral_coe
  have hε1 : IsIntegral ℤ (εu : L) := hint ε hεv
  have hε2 : IsIntegral ℤ ((εu⁻¹ : Lˣ) : L) := by
    refine hint _ fun w => ?_
    simp only [εu, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, hεv w, inv_one]
  have hεc : c (εu : L) = εu := by
    simp only [εu, Units.val_mk0, hεdef, map_div₀, hPb.2.1, hcb₀]
  obtain ⟨f₆, hf₆, η, -, -, hεf⟩ := hS₆ εu hε1 hε2 hεc
  refine ⟨B φ * f₆, Finset.mem_image.2 ⟨(φ, f₆), Finset.mem_product.2 ⟨hφ, hf₆⟩, rfl⟩, Q, z₁ * η, hQ0,
    mul_ne_zero hz₁ η.ne_zero, ?_⟩
  have hε' : ε = f₆ * ((η : L) * c η) := hεf
  have hb' : b = ε * B φ := by rw [hεdef, div_mul_cancel₀ _ hb₀0]
  rw [hab, hb', hε', map_mul]
  ring
end GlobalTheory.FixedNormCls
