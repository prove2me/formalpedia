-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.tate_exp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:44.72203+00:00
-- url     : https://prove2.me/submissions/c2f2599c-06f4-4b80-ae1f-bcfd2821c456

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Theorems.hex_dd.hex_35.Thm_DiscreteGroups_sglob_DzType_valuation_le_iff_ord_le
import Theorems.hex_f8.hex_ff.Thm_DiscreteGroups_sglob_DzType_ord_inv_eq_neg_ord
import Theorems.hex_c5.hex_dc.Thm_DiscreteGroups_sglob_DzType_exists_uniformizer_valuation
import Theorems.hex_c9.hex_22.Thm_DiscreteGroups_sglob_DzType_exists_hasConductor_of_continuous_ne_one
import Theorems.hex_30.hex_e6.Thm_DiscreteGroups_sglob_DzType_hasConductor_valuation_eq
import Theorems.hex_10.hex_93.Thm_DiscreteGroups_sglob_DzType_residue_eq_iff_valuation_lt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_SmGL_ord_eq_one
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.style.haveILetI false
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) :
    ∃ (c : kˣ) (ψb : AddChar 𝓀[k] Circle), ψb ≠ 1 ∧
      ∀ (ζ : kˣ →* ℂˣ) (ζb : 𝓀[k]ˣ →* ℂˣ), HasExponent ζ 1 →
        (∀ x : 𝒪[k]ˣ, ζ (Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) x) =
          ζb (Units.map (IsLocalRing.residue 𝒪[k] : 𝒪[k] →* 𝓀[k]) x)) →
        ∀ e : ℂ, IsTateEps ψ ζ e →
          e = (resCard k : ℂ) ^ (-(1 : ℂ) / 2) * (((ζ c)⁻¹ : ℂˣ) : ℂ) *
            ∑ᶠ z : 𝓀[k]ˣ, (((ζb z)⁻¹ : ℂˣ) : ℂ) * (ψb (z : 𝓀[k]) : ℂ) := by
  obtain ⟨c0, hc0⟩ := exists_hasConductor_of_continuous_ne_one ψ hψ hψ1
  obtain ⟨t, ht⟩ := exists_uniformizer_valuation (k := k)
  have htriv : ∀ y : k, valuation k y ≤ valuation k (c0 : k) → ψ y = 1 := (hc0 c0).2 le_rfl
  let c : kˣ := c0 * t⁻¹
  have hcc : c * t = c0 := by simp only [c]; rw [inv_mul_cancel_right]
  have hct : c⁻¹ * c0 = t := by simp only [c]; rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hvc : valuation k (c : k) * uniformizer k = valuation k (c0 : k) := by
    rw [← ht, ← map_mul, ← Units.val_mul, hcc]
  have hoc : ord k c = ord k c0 - 1 := by
    simp only [c]
    rw [ord_mul, ord_inv_eq_neg_ord, ord_eq_one ht]
    ring
  have key : ∀ r : kˣ, c * (r * c⁻¹) = r := fun r => by rw [mul_comm, inv_mul_cancel_right]
  have keyk : ∀ r : kˣ, (r : k) = (c : k) * ((r * c⁻¹ : kˣ) : k) := fun r => by
    rw [← Units.val_mul, key]
  have hwd : ∀ a b : 𝒪[k], IsLocalRing.residue 𝒪[k] a = IsLocalRing.residue 𝒪[k] b →
      ψ ((c : k) * a) = ψ ((c : k) * b) := by
    intro a b hab
    have h1 := (residue_eq_iff_valuation_lt a b).1 hab
    have h2 : valuation k ((c : k) * ((a : k) - b)) ≤ valuation k (c0 : k) := by
      rw [map_mul, ← hvc]
      have h1' := le_uniformizer_iff.2 h1
      gcongr
    have h3 := htriv _ h2
    have h4 : (c : k) * a = (c : k) * b + (c : k) * ((a : k) - b) := by ring
    rw [h4, AddChar.map_add_eq_mul, h3, mul_one]
  have hsurj : Function.Surjective (IsLocalRing.residue 𝒪[k]) := IsLocalRing.residue_surjective
  let lift : 𝓀[k] → 𝒪[k] := Function.surjInv hsurj
  have hlift : ∀ z, IsLocalRing.residue 𝒪[k] (lift z) = z := Function.surjInv_eq hsurj
  let ψb : AddChar 𝓀[k] Circle :=
    { toFun := fun z => ψ ((c : k) * lift z)
      map_zero_eq_one' := by
        rw [hwd (lift 0) 0 (by rw [hlift, map_zero])]
        simp
      map_add_eq_mul' := fun z w => by
        rw [hwd (lift (z + w)) (lift z + lift w) (by rw [map_add, hlift, hlift, hlift])]
        push_cast
        rw [mul_add, AddChar.map_add_eq_mul] }
  have hψb : ∀ a : 𝒪[k], ψb (IsLocalRing.residue 𝒪[k] a) = ψ ((c : k) * a) := fun a =>
    hwd _ _ (hlift _)
  have hψbne : ψb ≠ 1 := by
    intro h1
    have hc_gt : ¬ valuation k (c : k) ≤ valuation k (c0 : k) := by
      rw [valuation_le_iff_ord_le]
      omega
    obtain ⟨y, hy, hy1⟩ : ∃ y, valuation k y ≤ valuation k (c : k) ∧ ψ y ≠ 1 := by
      by_contra hno
      simp only [not_exists, not_and, ne_eq, not_not] at hno
      exact hc_gt ((hc0 c).1 hno)
    have ha : y / (c : k) ∈ 𝒪[k] := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp))]
      exact hy
    apply hy1
    have h2 := hψb ⟨_, ha⟩
    rw [h1, AddChar.one_apply] at h2
    have h3 : (c : k) * (y / (c : k)) = y := by field_simp
    exact (h3 ▸ h2).symm
  refine ⟨c, ψb, hψbne, fun ζ ζb hζ hred e he => ?_⟩
  obtain ⟨c', a, R, hc', ha, hR, rfl⟩ := he
  obtain rfl : a = 1 := ha.unique hζ
  have hvc' : valuation k (c' : k) = valuation k (c0 : k) := hasConductor_valuation_eq hc' hc0
  have hoc' : ord k c' = ord k c0 := by
    have h1 := (valuation_le_iff_ord_le c' c0).1 hvc'.le
    have h2 := (valuation_le_iff_ord_le c0 c').1 hvc'.ge
    omega
  have hRv : ∀ r ∈ R, valuation k ((r * c⁻¹ : kˣ) : k) = 1 := by
    intro r hr
    rw [← ord_eq_zero_iff, ord_mul, ord_inv_eq_neg_ord]
    have := hR.1 r hr
    push_cast at this
    omega
  have hres_ne : ∀ (r : kˣ) (hr : r ∈ R), IsLocalRing.residue 𝒪[k]
      ⟨((r * c⁻¹ : kˣ) : k), (Valuation.mem_integer_iff _ _).2 (hRv r hr).le⟩ ≠ 0 := by
    intro r hr h0
    rw [← map_zero (IsLocalRing.residue 𝒪[k]), residue_eq_iff_valuation_lt] at h0
    have h1 : valuation k ((r * c⁻¹ : kˣ) : k) < 1 := by simpa using h0
    rw [hRv r hr] at h1
    exact lt_irrefl _ h1
  let i : ∀ r ∈ R, 𝓀[k]ˣ := fun r hr => Units.mk0 _ (hres_ne r hr)
  have : Finite 𝓀[k]ˣ := Finite.of_injective (fun u : 𝓀[k]ˣ => (u : 𝓀[k])) fun _ _ h => Units.ext h
  letI : Fintype 𝓀[k]ˣ := Fintype.ofFinite _
  rw [Nat.cast_one, mul_assoc]
  congr 1
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_bij i (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r1 hr1 r2 hr2 h
    have h' := congrArg Units.val h
    simp only [i, Units.val_mk0] at h'
    rw [residue_eq_iff_valuation_lt] at h'
    have h5 : valuation k ((r1 : k) - r2) ≤ valuation k (c' : k) := by
      have hcalc : (r1 : k) - r2 = (c : k) * (((r1 * c⁻¹ : kˣ) : k) - ((r2 * c⁻¹ : kˣ) : k)) := by
        rw [mul_sub, ← keyk, ← keyk]
      rw [hcalc, map_mul, hvc', ← hvc]
      have h'' := le_uniformizer_iff.2 h'
      gcongr
    obtain ⟨r0, -, huniq⟩ := hR.2 r1 (hR.1 r1 hr1)
    have e1 := huniq r1 ⟨hr1, by simp⟩
    have e2 := huniq r2 ⟨hr2, h5⟩
    exact e1.trans e2.symm
  · intro z _
    have hza : IsLocalRing.residue 𝒪[k] (lift (z : 𝓀[k])) = z := hlift _
    have hva : valuation k ((lift (z : 𝓀[k]) : 𝒪[k]) : k) = 1 := by
      have h1 : valuation k ((lift (z : 𝓀[k]) : 𝒪[k]) : k) ≤ 1 :=
        (Valuation.mem_integer_iff _ _).1 (lift (z : 𝓀[k])).2
      refine le_antisymm h1 (not_lt.1 fun h => z.ne_zero ?_)
      rw [← hza, ← map_zero (IsLocalRing.residue 𝒪[k]), residue_eq_iff_valuation_lt]
      simpa using h
    have ha0 : ((lift (z : 𝓀[k]) : 𝒪[k]) : k) ≠ 0 := by
      intro h
      rw [h, map_zero] at hva
      exact zero_ne_one hva
    let y : kˣ := c * Units.mk0 _ ha0
    have hoy : ord k y = ord k c' - ((1 : ℕ) : ℤ) := by
      simp only [y]
      rw [ord_mul, ord_eq_zero (x := Units.mk0 _ ha0) (by rw [Units.val_mk0]; exact hva), hoc, hoc']
      push_cast
      ring
    obtain ⟨r, ⟨hr, hyr⟩, -⟩ := hR.2 y hoy
    refine ⟨r, hr, Units.ext ?_⟩
    simp only [i, Units.val_mk0]
    rw [← hza, residue_eq_iff_valuation_lt]
    show valuation k (((r * c⁻¹ : kˣ) : k) - ((lift (z : 𝓀[k]) : 𝒪[k]) : k)) < 1
    have hcalc : ((r * c⁻¹ : kˣ) : k) - ((lift (z : 𝓀[k]) : 𝒪[k]) : k) =
        ((c⁻¹ : kˣ) : k) * ((r : k) - y) := by
      simp only [y, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
    rw [hcalc, map_mul]
    have h4 : valuation k ((r : k) - y) ≤ valuation k (c0 : k) := by
      rw [Valuation.map_sub_swap, ← hvc']
      exact hyr
    calc valuation k ((c⁻¹ : kˣ) : k) * valuation k ((r : k) - y)
        ≤ valuation k ((c⁻¹ : kˣ) : k) * valuation k (c0 : k) := by gcongr
      _ = uniformizer k := by rw [← map_mul, ← Units.val_mul, hct, ht]
      _ < 1 := uniformizer_lt_one
  · intro r hr
    have hmem : ((r * c⁻¹ : kˣ) : k) ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 (hRv r hr).le
    have hunit : IsUnit (⟨_, hmem⟩ : 𝒪[k]) :=
      (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one.2 (hRv r hr)
    have h1 : ζ (r * c⁻¹) = ζb (i r hr) := by
      have := hred hunit.unit
      convert this using 2 <;> ext <;> rfl
    have h2 : ψb ((i r hr : 𝓀[k]ˣ) : 𝓀[k]) = ψ (r : k) := by
      show ψb (IsLocalRing.residue 𝒪[k] ⟨_, hmem⟩) = ψ (r : k)
      rw [hψb]
      show ψ ((c : k) * ((r * c⁻¹ : kˣ) : k)) = ψ (r : k)
      rw [← keyk]
    have h3 : ζ r = ζ c * ζ (r * c⁻¹) := by rw [← map_mul, key]
    rw [h2, ← h1, h3, mul_inv, Units.val_mul, mul_assoc]
end DiscreteGroups.sglob.DzType
