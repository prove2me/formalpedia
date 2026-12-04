-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.mem_Wm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:14:58.582487+00:00
-- url     : https://prove2.me/submissions/8769b050-cbd0-4be4-8f09-fe347f74002e

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
import Theorems.hex_80.hex_b7.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_actL_apply
import Theorems.hex_17.hex_01.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_actL_comm
import Theorems.hex_3d.hex_fa.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_SS_weight
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_Wm_le
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_Wm_stab
import Theorems.hex_0b.hex_2b.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_mat_sum
import Theorems.hex_e8.hex_b1.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_dz_mono
import Theorems.hex_42.hex_b1.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_Ym_weight
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.RgExhDec.DegreeP
theorem _root_.solution (F : Filt X A) (B : GradBasis A) (c : ℝ) {φ : Module.Dual ℂ X.V} (hφ : φ ∈ SS F c)
    (hn : ∀ p q, bl B p < bl B q → φ ∘ₗ Eb X B p q ∈ Wm F c) : φ ∈ Wm F c := by
  set Cl : Set (Submodule ℂ (Module.Dual ℂ X.V)) := {M | Wm F c ≤ M ∧ φ ∈ M ∧
    ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℤ), 0 ≤ k → A * Y - Y * A = (k : ℂ) • Y → ∀ ψ ∈ M, ψ ∘ₗ actM X.E Y ∈ M} with hCl
  set T := sInf Cl with hT
  have hTmem : ∀ M ∈ Cl, T ≤ M := fun M hM => sInf_le hM
  have hTW : Wm F c ≤ T := le_sInf fun M hM => hM.1
  have hTφ : φ ∈ T := (Submodule.mem_sInf).2 fun M hM => hM.2.1
  have hTY : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℤ), 0 ≤ k → A * Y - Y * A = (k : ℂ) • Y →
      ∀ ψ ∈ T, ψ ∘ₗ actM X.E Y ∈ T := fun Y k hk hw ψ hψ =>
    (Submodule.mem_sInf).2 fun M hM => hM.2.2 Y k hk hw ψ ((Submodule.mem_sInf).1 hψ M hM)
  have hTS : T ≤ SS F c := hTmem _ ⟨Wm_le F c, hφ, fun Y k hk hw ψ hψ => SS_weight F c hk hw hψ⟩

  let R : Submodule ℂ (Module.Dual ℂ X.V) :=
    { carrier := {ψ | ψ ∈ T ∧ ∀ Y : Matrix (Fin n) (Fin n) ℂ, ψ ∘ₗ actM X.E Y ∈ T}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun Y => by
        rw [LinearMap.add_comp]; exact add_mem (ha.2 Y) (hb.2 Y)⟩
      zero_mem' := ⟨zero_mem _, fun Y => by rw [LinearMap.zero_comp]; exact zero_mem _⟩
      smul_mem' := fun a ψ h => ⟨Submodule.smul_mem _ a h.1, fun Y => by
        rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ a (h.2 Y)⟩ }
  have hRW : Wm F c ≤ R := fun ψ hψ => ⟨hTW hψ, fun Y => hTW (Wm_stab F c Y ψ hψ)⟩
  have hRφ : φ ∈ R := by
    refine ⟨hTφ, fun Y => ?_⟩
    have e : actM X.E Y = ∑ p, ∑ q, (B.Ui * Y * B.U) p q • Eb X B p q := by
      conv_lhs => rw [mat_sum B Y]
      rw [← actL_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul]
      rfl
    have e2 : φ ∘ₗ actM X.E Y = ∑ p, ∑ q, (B.Ui * Y * B.U) p q • (φ ∘ₗ Eb X B p q) := by
      refine LinearMap.ext fun v => ?_
      simp [e, LinearMap.sum_apply, map_sum]
    rw [e2]
    refine sum_mem fun p _ => sum_mem fun q _ => Submodule.smul_mem _ _ ?_
    by_cases h : bl B p < bl B q
    · exact hTW (hn p q h)
    · exact hTY (Ym B p q) (dz (bl B p) - dz (bl B q)) (sub_nonneg.2 (dz_mono (not_lt.1 h))) (Ym_weight B p q) φ hTφ
  have hRY : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (k : ℤ), 0 ≤ k → A * Z - Z * A = (k : ℂ) • Z →
      ∀ ψ ∈ R, ψ ∘ₗ actM X.E Z ∈ R := by
    intro Z k hk hw ψ hψ
    refine ⟨hTY Z k hk hw ψ hψ.1, fun Y => ?_⟩
    have e : actM X.E Z * actM X.E Y = actM X.E Y * actM X.E Z + actM X.E (Z * Y - Y * Z) := by
      have := actL_comm X.gl Z Y
      simp only [actL_apply] at this
      rw [← this]
      abel
    have e2 : (ψ ∘ₗ actM X.E Z) ∘ₗ actM X.E Y =
        (ψ ∘ₗ actM X.E Y) ∘ₗ actM X.E Z + ψ ∘ₗ actM X.E (Z * Y - Y * Z) := by
      refine LinearMap.ext fun v => ?_
      have := LinearMap.congr_fun e v
      simp only [Module.End.mul_apply, LinearMap.add_apply] at this
      simp [this]
    rw [e2]
    exact add_mem (hTY Z k hk hw _ (hψ.2 Y)) (hψ.2 _)
  have hTR : T ≤ R := hTmem _ ⟨hRW, hRφ, hRY⟩
  have hst : Stab T := fun Y ψ hψ => (hTR hψ).2 Y
  have hle : T ≤ Wm F c := le_sSup ⟨hTS, hst⟩
  exact hle hTφ
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
