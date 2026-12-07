-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTRead.component_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:30:46.468092+00:00
-- url     : https://prove2.me/submissions/530071c2-326d-4621-aeee-9b2207a87b61

import Mathlib
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Definitions.hex_6f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine
import Theorems.hex_35.hex_fa.Thm_GlobalTheory_CompanionTheory_LTRead_om_mul_mem
import Theorems.hex_be.hex_7b.Thm_GlobalTheory_CompanionTheory_LTRead_act_mem
import Theorems.hex_72.hex_10.Thm_GlobalTheory_CompanionTheory_LTRead_inv_fil
import Theorems.hex_d2.hex_c9.Thm_GlobalTheory_CompanionTheory_LTRead_mem_filV_iff
import Theorems.hex_a9.hex_0c.Thm_GlobalTheory_CompanionTheory_LTRead_ev_mulVdR
import Theorems.hex_10.hex_78.Thm_GlobalTheory_CompanionTheory_LTRead_gc_apply
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_CompanionTheory_LTRead_gc_mul
import Theorems.hex_72.hex_24.Thm_GlobalTheory_CompanionTheory_LTRead_gc_one
import Theorems.hex_a7.hex_0d.Thm_GlobalTheory_CompanionTheory_LTRead_ev_act
import Theorems.hex_36.hex_33.Thm_GlobalTheory_CompanionTheory_LTRead_exists_conj
import Theorems.hex_e9.hex_a6.Thm_GlobalTheory_CompanionTheory_LTRead_act_om_mul
import Theorems.hex_49.hex_bc.Thm_GlobalTheory_CompanionTheory_LTRead_genCoord_orbit
import Theorems.hex_06.hex_58.Thm_GlobalTheory_CompanionTheory_LTRead_genCoord_law
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_80.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_coordInv
import Theorems.hex_f9.hex_b4.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_injective
import Theorems.hex_23.hex_04.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_smul
import Theorems.hex_5b.hex_83.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_tmul
import Theorems.hex_be.hex_03.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_DdRE_iff
import Theorems.hex_39.hex_4e.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_DdR_iff
import Theorems.hex_3f.hex_32.Thm_GlobalTheory_DeRhamSymbol_act_mem
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_8f.hex_49.Thm_PositivityTheory_LocInh_tied_field
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.CompanionTheory.DeRhamChar.ev_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


attribute [local simp] GlobalTheory.CompanionTheory.LTRead.gc_apply

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTRead
open Module TensorProduct GlobalTheory.CompanionTheory.DeRhamChar
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {K LL : FinExt l}
set_option maxHeartbeats 1600000
namespace GlobalTheory.CompanionTheory.LTRead
theorem _root_.solution {AI : LocAinf l P} (T : LocTied6 l P AI) (ψ : ↥(GK K) →* (↥LL.1)ˣ)
    (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (σ₀ : ↥LL.1 →ₐ[ℚ_[l]] Om l) (h₀ : ∀ c : ↥K.1, σ₀ (τ' c) = c)
    (y : P.R.BdR)
    (hact : ∀ g : ↥(GK K), gc g σ₀ = σ₀ →
      P.actQdR (g : GQ l) y = algebraMap (Om l) P.R.BdR (σ₀ ((ψ g : (↥LL.1)ˣ) : ↥LL.1)) * y)
    (d : ℤ) (hd1 : y ∈ (P.PD K).Fil d) (hd2 : y ∉ (P.PD K).Fil (d + 1)) :
    ∃ z ∈ DdRE (P.PD K) (lineRep ψ) τ', (∀ w ∈ DdRE (P.PD K) (lineRep ψ) τ', ∃ c : ↥LL.1, w = c • z) ∧
      z ∈ FilV (P.PD K) (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) (-d) ∧
      z ∉ FilV (P.PD K) (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) (-d + 1) := by
  haveI := LL.2
  have hF := (PositivityTheory.LocInh.tied_field l P AI T).1
  haveI : IsDomain P.R.BdR := hF.isDomain
  have hy0 : y ≠ 0 := fun h => hd2 (h ▸ Submodule.zero_mem _)
  obtain ⟨u, hyu⟩ := hF.mul_inv_cancel hy0
  obtain ⟨hu1, hu2⟩ := inv_fil T K d hd1 hd2 hyu
  have hlaw : ∀ g : ↥(GK K), gc g σ₀ = σ₀ →
      algebraMap (Om l) P.R.BdR (σ₀ ((ψ g : (↥LL.1)ˣ) : ↥LL.1)) * P.actQdR (g : GQ l) u = u := by
    intro g hg
    have h1 : P.actQdR (g : GQ l) y * P.actQdR (g : GQ l) u = 1 := by
      rw [← map_mul, hyu, map_one]
    rw [hact g hg] at h1
    calc _ = (y * u) * (algebraMap (Om l) P.R.BdR (σ₀ ((ψ g : (↥LL.1)ˣ) : ↥LL.1)) * P.actQdR (g : GQ l) u) := by
            rw [hyu, one_mul]
      _ = (algebraMap (Om l) P.R.BdR (σ₀ ((ψ g : (↥LL.1)ˣ) : ↥LL.1)) * y * P.actQdR (g : GQ l) u) * u := by ring
      _ = u := by rw [h1, one_mul]
  set f := genCoord P ψ σ₀ u with hf
  set z : (Fin 1 → ↥LL.1) ⊗[ℚ_[l]] P.R.BdR := coordInv (Om := Om l) f with hzdef
  have hz : ∀ σ : ↥LL.1 →ₐ[ℚ_[l]] Om l, ev σ z = f σ := fun σ => ev_coordInv f σ
  have hoff : ∀ σ : ↥LL.1 →ₐ[ℚ_[l]] Om l, (¬ ∃ g : ↥(GK K), gc g σ₀ = σ) → f σ = 0 :=
    fun σ h => dif_neg h
  have hinv : ∀ g, actVdR (P.PD K) (lineRep ψ) g z = z := fun g => ev_injective (Om := Om l) fun σ => by
    obtain ⟨σ', rfl⟩ : ∃ σ', gc g σ' = σ := ⟨gc g⁻¹ σ, by rw [← gc_mul, mul_inv_cancel, gc_one]⟩
    rw [ev_act, hz, hz, hf, genCoord_law P ψ hlaw]
  have hS : ∀ σ : ↥LL.1 →ₐ[ℚ_[l]] Om l, (∀ c : ↥K.1, σ (τ' c) = c) ↔ ∃ g : ↥(GK K), gc g σ₀ = σ := fun σ =>
    ⟨fun h => exists_conj τ' h₀ h, by
      rintro ⟨g, rfl⟩ c
      rw [gc_apply, h₀]
      exact g.2 c⟩
  have hzE : z ∈ DdRE (P.PD K) (lineRep ψ) τ' := by
    rw [mem_DdRE_iff]
    refine ⟨(mem_DdR_iff _ _ _).2 hinv, fun c => ev_injective (Om := Om l) fun σ => ?_⟩
    rw [ev_mulVdR, ev_smul, hz]
    by_cases h : ∃ g : ↥(GK K), gc g σ₀ = σ
    · rw [(hS σ).2 h c]
    · rw [hoff σ h, mul_zero, mul_zero]
  refine ⟨z, hzE, fun w hw => ?_, (mem_filV_iff P K LL _ _).2 fun σ => ?_, fun hmem => ?_⟩
  · obtain ⟨hwD, hwc⟩ := (mem_DdRE_iff _ _ _ _).1 hw
    have hwi := (mem_DdR_iff _ _ _).1 hwD
    have hlaww : ∀ (g : ↥(GK K)) (σ : ↥LL.1 →ₐ[ℚ_[l]] Om l), ev (gc g σ) w =
        algebraMap (Om l) P.R.BdR (gc g σ ((ψ g : (↥LL.1)ˣ) : ↥LL.1)) * P.actQdR (g : GQ l) (ev σ w) :=
      fun g σ => by rw [← ev_act P ψ g σ w, hwi g]
    have hzero : ∀ σ : ↥LL.1 →ₐ[ℚ_[l]] Om l, (¬ ∃ g : ↥(GK K), gc g σ₀ = σ) → ev σ w = 0 := by
      intro σ h
      by_contra hne
      refine h ((hS σ).1 fun c => ?_)
      have h1 : algebraMap (Om l) P.R.BdR (c : Om l) * ev σ w =
          algebraMap (Om l) P.R.BdR (σ (τ' c)) * ev σ w := by
        rw [← ev_mulVdR P K LL c σ w, ← ev_smul σ (τ' c) w]
        exact congrArg (ev σ) (hwc c)
      exact ((algebraMap (Om l) P.R.BdR).injective (mul_right_cancel₀ hne h1)).symm
    have hfin : FiniteDimensional ℚ_[l] σ₀.fieldRange :=
      LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ₀).toLinearEquiv
    obtain ⟨L, hL⟩ : ∃ L : FinExt l, L.1 = σ₀.fieldRange := ⟨⟨_, hfin⟩, rfl⟩
    have hLm : ∀ x : ↥LL.1, σ₀ x ∈ L.1 := fun x => hL ▸ ⟨x, rfl⟩
    obtain ⟨c₀, hc₀⟩ := (P.PD L).invdR (ev σ₀ w * y) (fun g => by
      have hgK : (g : GQ l) ∈ GK K := fun c => by
        have hc : (c : Om l) ∈ L.1 := h₀ c ▸ hLm (τ' c)
        exact g.2 ⟨_, hc⟩
      obtain ⟨g', hg'⟩ : ∃ g' : ↥(GK K), (g' : GQ l) = g := ⟨⟨g, hgK⟩, rfl⟩
      have hs : gc g' σ₀ = σ₀ := AlgHom.ext fun x => by
        rw [gc_apply, hg']
        exact g.2 ⟨σ₀ x, hLm x⟩
      have h1 := hlaww g' σ₀
      rw [hs] at h1
      rw [P.PD_actdR, ← hg', map_mul, hact g' hs]
      conv_rhs => rw [h1]
      ring)
    have hLr : ∀ x ∈ L.1, ∃ c' : ↥LL.1, σ₀ c' = x := fun x hx => by
      rw [hL] at hx
      exact hx
    obtain ⟨c', hc'⟩ := hLr _ c₀.2
    have hb0 : ev σ₀ w = algebraMap (Om l) P.R.BdR (σ₀ c') * u := by
      have h1 : algebraMap (Om l) P.R.BdR (σ₀ c') = ev σ₀ w * y := by
        rw [hc']
        exact hc₀
      rw [h1, mul_assoc, hyu, mul_one]
    refine ⟨c', ev_injective (Om := Om l) fun σ => ?_⟩
    rw [ev_smul, hz]
    by_cases h : ∃ g : ↥(GK K), gc g σ₀ = σ
    · obtain ⟨g, rfl⟩ := h
      rw [hlaww, hb0, hf, genCoord_orbit P ψ hlaw, act_om_mul]
      simp only [gc_apply]
      ring
    · rw [hzero σ h, hoff σ h, mul_zero]
  · rw [hz]
    by_cases h : ∃ g : ↥(GK K), gc g σ₀ = σ
    · obtain ⟨g, rfl⟩ := h
      rw [hf, genCoord_orbit P ψ hlaw]
      exact om_mul_mem P K _ _ (act_mem P K _ _ hu1)
    · rw [hoff σ h]
      exact Submodule.zero_mem _
  · have h1 := (mem_filV_iff P K LL _ _).1 hmem σ₀
    rw [hz] at h1
    have e : f σ₀ = u := by
      have h2 := genCoord_orbit P ψ hlaw (1 : ↥(GK K))
      rw [gc_one] at h2
      rw [hf, h2]
      simp
    exact hu2 (e ▸ h1)
end GlobalTheory.CompanionTheory.LTRead
