-- Prove2me | solution 1 for GlobalTheory.NL.IntegralScalarUnits.occ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:59.961121+00:00
-- url     : https://prove2.me/submissions/9009522b-16fe-45d2-89b7-a7d0e20bcc9d

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Definitions.hex_d4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConvXPowMul
import Definitions.hex_31.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansion
import Definitions.hex_a3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStable
import Definitions.hex_83.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeHodgeTateJumpsFinite
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineLetterOfHodgeJump
import Definitions.hex_76.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurent
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_41.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaEigenvalueOnWachLatticeQPowerQuotient
import Theorems.hex_ba.hex_5a.Thm_GlobalTheory_NL_IntegralScalarUnits_algebraMap_units_zpow
import Theorems.hex_ad.hex_ed.Thm_GlobalTheory_NL_IntegralScalarUnits_algebraMap_units_ne_zero
import Theorems.hex_bb.hex_a6.Thm_GlobalTheory_NL_IntegralScalarUnits_ex_smul_O
import Theorems.hex_5f.hex_5c.Thm_GlobalTheory_NL_IntegralScalarUnits_goodP_prod
import Theorems.hex_b8.hex_82.Thm_GlobalTheory_NL_IntegralScalarUnits_ex_sub
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_c8.hex_fe.Thm_GlobalTheory_FrobInt_approx
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_49.hex_4f.Thm_GlobalTheory_MemLoc_PhiImage_approx
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_29.hex_56.Thm_GlobalTheory_NL_Approx_approx
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_NL_FullDown_conv_one
import Theorems.hex_c3.hex_53.Thm_GlobalTheory_NL_GamQ_gam_Q_pow
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_a6.hex_84.Thm_GlobalTheory_NL_JumpVec_exists_letter_of_jump
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_NL_JumpsFinite_jumps_finite
import Theorems.hex_02.hex_50.Thm_GlobalTheory_NL_KillLevels_annihilate
import Theorems.hex_90.hex_91.Thm_GlobalTheory_NL_LatFil_conv_one
import Theorems.hex_70.hex_69.Thm_GlobalTheory_NL_LatFil_lat_eq_fil
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_NL_Model_conv_one
import Theorems.hex_0f.hex_57.Thm_GlobalTheory_NL_PerS_image
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_33.hex_2e.Thm_GlobalTheory_NL_WachModulePoleQuotient_mem_N_iff_expansion
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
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
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IntegralScalarUnits
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 20000000
namespace GlobalTheory.NL.IntegralScalarUnits
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ y : ℕ, 1 ≤ y → ∀ a ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j : ℕ, 1 ≤ j → j ≤ y → ∃ x ∈ invN W T (W.Q ^ y), x ∉ W.N T ∧ W.γ T x - (((uU W ^ (-(a + j)) : (↥(OL LL))ˣ) : ↥(OL LL))) • x ∈ W.N T := by
  intro D HW F Cm l _ K s LL h W T hT y hy a ha j hj1 hjy
  classical
  obtain ⟨τ, hτ⟩ := ha
  have hpts := GlobalTheory.NL.Points.points D HW l K s LL h
  obtain ⟨i, ζ, hPt⟩ := hpts.2.2.1 τ
  have hprim : IsPrimitiveRoot ζ (l ^ s) := (hpts.2.1 i ζ τ hPt).1
  obtain ⟨d, hdD, hdA, hdA1⟩ := GlobalTheory.NL.JumpVec.exists_letter_of_jump D HW l K s LL h T hT i ζ τ hPt a hτ
  have hQ := ((GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.2.2.2.2.2 0).2
  simp only [pow_zero, AlgHom.one_apply] at hQ
  have hJ := GlobalTheory.NL.JumpsFinite.jumps_finite D HW l K s LL h T hT
  let Fs : Finset (↥(OL LL))ˣ := (hJ.toFinset ×ˢ Finset.Icc 1 y).image
    (fun p : ℤ × ℕ => uU W ^ (-(p.1 + (p.2 : ℤ))))
  have hFs : ∀ a' ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j' : ℕ, 1 ≤ j' → j' ≤ y → uU W ^ (-(a' + j')) ∈ Fs := by
    intro a' ha' j' h1 h2
    simp only [Fs, Finset.mem_image, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_Icc, Prod.exists]
    exact ⟨a', j', ⟨ha', h1, h2⟩, rfl⟩
  have hmemInv : ∀ x : W.DD T, x ∈ invN W T (W.Q ^ y) ↔ W.Q ^ y • x ∈ W.N T := by
    intro x
    simp [invN, smulA]
  have hγst := (GlobalTheory.NL.GamQ.gam_Q_pow D HW F Cm l K s LL h T hT y).1
  have hstab : ∀ (S : Finset (↥(OL LL))ˣ) (x : W.DD T), x ∈ invN W T (W.Q ^ y) →
      Polynomial.aeval (W.γ T) (∏ c ∈ S, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x
        ∈ invN W T (W.Q ^ y) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro x hx; simpa using hx
    | insert c S hc ih =>
      intro x hx
      rw [Finset.prod_insert hc, map_mul, Module.End.mul_apply]
      have h1 := ih x hx
      set v := Polynomial.aeval (W.γ T) (∏ c ∈ S, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_of_tower_mem _ _ h1)
      exact (hmemInv _).2 (hγst v ((hmemInv v).1 h1))
  have hFA : ∀ b : ℤ, FilAt ((D.loc l).PD K) T τ (b + 1) ≤ FilAt ((D.loc l).PD K) T τ b := by
    intro b
    apply sup_le_sup_right
    apply inf_le_inf_left
    rintro _ ⟨x, rfl⟩
    have hle : (((D.loc l).PD K).Fil (b + 1)).restrictScalars ℚ_[l] ≤
        (((D.loc l).PD K).Fil b).restrictScalars ℚ_[l] := ((D.loc l).PD K).Fil_anti b
    refine ⟨AlgebraTensorModule.map (LinearMap.id : T.V →ₗ[↥LL.1] T.V) (Submodule.inclusion hle) x, ?_⟩
    rw [← LinearMap.comp_apply, ← AlgebraTensorModule.map_comp]
    rfl
  have hFAnti : Antitone (FilAt ((D.loc l).PD K) T τ) := antitone_int_of_succ_le hFA
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (y : ℤ) - a - j := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B, g = Pi.single k d := ⟨_, rfl⟩
  have hlat := GlobalTheory.NL.LatFil.lat_eq_fil D HW F Cm l K s LL h T hT i ζ τ hPt
  have hg : g ∈ Lat (Cm l) h T i ζ := by
    refine (hlat g).2 ⟨⟨k, fun j' hj' => by rw [hgdef]; exact Pi.single_eq_of_ne hj'.ne _⟩, fun j' => ?_⟩
    by_cases hj' : j' = k
    · rw [hj', hgdef, Pi.single_eq_same]
      exact ⟨hdD, hFAnti (show -k ≤ a by omega) hdA⟩
    · simp only [hgdef, Pi.single_eq_of_ne hj', map_zero]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  obtain ⟨n, c, hc, f, hf, hfe⟩ := GlobalTheory.NL.Approx.approx D HW F Cm l K s LL h T hT i ζ hprim g hg y
  obtain ⟨e, he⟩ : ∃ e : W.EE, algebraMap (AA K LL) W.EE (W.Q ^ y) * e = 1 := by
    rw [map_pow]; exact (hQ.pow y).exists_right_inv
  obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : W.DD T, x₀ = e • (n : W.DD T) := ⟨_, rfl⟩
  have hx₀Q : W.Q ^ y • x₀ = (n : W.DD T) := by
    rw [hx₀def, ← smul_assoc, Algebra.smul_def, he, one_smul]
  have hx₀ : x₀ ∈ invN W T (W.Q ^ y) := by rw [hmemInv, hx₀Q]; exact n.2
  have hc₀ : uU W ^ (-(a + j)) ∈ Fs := hFs a ⟨τ, hτ⟩ j hj1 hjy
  obtain ⟨z, hzdef⟩ : ∃ z, z = Polynomial.aeval (W.γ T) (∏ c ∈ Fs.erase (uU W ^ (-(a + j))), ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x₀ := ⟨_, rfl⟩
  have hz : z ∈ invN W T (W.Q ^ y) := hzdef ▸ hstab _ x₀ hx₀
  refine ⟨z, hz, ?_, ?_⟩
  swap
  · have := GlobalTheory.NL.KillLevels.annihilate D HW F Cm l K s LL h T hT y hy Fs hFs x₀ hx₀
    rw [← Finset.mul_prod_erase Fs _ hc₀, map_mul, Module.End.mul_apply, ← hzdef] at this
    simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply] using this
  intro hzN
  have hzQ : W.Q ^ y • z ∈ W.N T := (hmemInv _).1 hz
  obtain ⟨w, hw0, hwE⟩ := (GlobalTheory.NL.GamQ.gam_Q_pow D HW F Cm l K s LL h T hT y).2 i ζ hprim
  have hexsmul := ex_smul_O D HW F Cm l K s LL h T hT i ζ hprim
  obtain ⟨Sub, hSub⟩ : ∃ Sub : ℤ → Submodule ↥LL.1 (T.V ⊗[ℚ_[l]] (D.loc l).R.B),
      Sub = fun m => Di (HW l) h T i ⊓
        (FilAt ((D.loc l).PD K) T τ (-m)).comap (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)) := ⟨_, rfl⟩
  have hSubMono : Monotone Sub := by
    intro m m' hmm
    rw [hSub]
    exact inf_le_inf_left _ (Submodule.comap_mono (hFAnti (neg_le_neg hmm)))
  have hLatSub : ∀ f ∈ Lat (Cm l) h T i ζ, (∃ m : ℤ, ∀ j < m, f j = 0) ∧ ∀ j, f j ∈ Sub j := by
    intro f hf
    obtain ⟨hb, hj⟩ := (hlat f).1 hf
    refine ⟨hb, fun j => ?_⟩
    rw [hSub]
    exact ⟨(hj j).1, (hj j).2⟩
  have hn := hLatSub _ (Submodule.subset_span ⟨1, n, (GlobalTheory.NL.LatFil.conv_one _).symm⟩)
  have hfS := hLatSub f hf
  have hbase_below : ∀ j' < k, ex (Cm l) h T i ζ n j' ∈ Sub (j' - y) := by
    intro j' hj'
    have e := hfe j'
    rw [hgdef, Pi.single_eq_of_ne hj'.ne, smul_zero, sub_zero] at e
    rw [e]
    exact hfS.2 _
  have hbase_k : ex (Cm l) h T i ζ n k - c • d ∈ Sub (k - y) := by
    have e := hfe k
    rw [hgdef, Pi.single_eq_same] at e
    rw [e]
    exact hfS.2 _
  obtain ⟨E, hEdef⟩ : ∃ E : W.DD T → ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B,
      E = fun x => if hx : W.Q ^ y • x ∈ W.N T then ex (Cm l) h T i ζ ⟨_, hx⟩ else 0 := ⟨_, rfl⟩
  have hEval : ∀ (x : W.DD T) (hx : W.Q ^ y • x ∈ W.N T), E x = ex (Cm l) h T i ζ ⟨_, hx⟩ := by
    intro x hx
    rw [hEdef]
    exact dif_pos hx
  have hE : ∀ x ∈ (invN W T (W.Q ^ y)).restrictScalars ↥(OL LL), ∀ c' : ↥(OL LL),
      E (W.γ T x - c' • x) = conv w (fun m => (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) ^ m • E x m) -
        algebraMap ↥(OL LL) ↥LL.1 c' • E x := by
    intro x hx c'
    have hx' : W.Q ^ y • x ∈ W.N T := (hmemInv x).1 hx
    have hγ := hγst x hx'
    have h3 : W.Q ^ y • (W.γ T x - c' • x) ∈ W.N T :=
      (hmemInv _).1 (Submodule.sub_mem _ ((hmemInv _).2 hγ) (Submodule.smul_of_tower_mem _ c' hx))
    have e1 : (⟨_, h3⟩ : ↥(W.N T)) = ⟨_, hγ⟩ - c' • ⟨_, hx'⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, smul_sub]
      rw [smul_comm]
    rw [hEval _ h3, hEval _ hx']
    refine (congrArg (ex (Cm l) h T i ζ) e1).trans ((ex_sub (Cm l) h T i ζ _ _).trans ?_)
    exact congrArg₂ (· - ·) (funext fun m => hwE _ hx' hγ m) (hexsmul c' ⟨_, hx'⟩)
  have hP : ∀ x ∈ (invN W T (W.Q ^ y)).restrictScalars ↥(OL LL), W.γ T x ∈ (invN W T (W.Q ^ y)).restrictScalars ↥(OL LL) :=
    fun x hx => (hmemInv _).2 (hγst x ((hmemInv x).1 hx))
  have hbase : GoodP Sub y k d (E x₀) c := by
    rw [hEval x₀ ((hmemInv _).1 hx₀)]
    have e : (⟨_, (hmemInv _).1 hx₀⟩ : ↥(W.N T)) = n := Subtype.ext hx₀Q
    rw [e]
    exact ⟨hn.1, hn.2, hbase_below, hbase_k⟩
  obtain ⟨-, hzG⟩ := goodP_prod (W.γ T) ((invN W T (W.Q ^ y)).restrictScalars ↥(OL LL)) hP E w
    (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) hE Sub hSubMono y k d x₀ hx₀ c hbase
    (Fs.erase (uU W ^ (-(a + j))))
  rw [← hzdef, hEval z hzQ] at hzG
  obtain ⟨f2, hf2, hf2e⟩ := (GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion D HW F Cm l K s LL h T hT y z hzQ).1 hzN i ζ hprim
  have hkmem : ex (Cm l) h T i ζ ⟨_, hzQ⟩ k ∈ Sub (k - y) := by
    rw [hf2e k]
    exact (hLatSub f2 hf2).2 _
  have hune := algebraMap_units_ne_zero (O := ↥(OL LL)) (LL := ↥LL.1) (W.χΓ W.gam)
  have hu0 : PowerSeries.constantCoeff w * (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) ^ k =
      algebraMap ↥(OL LL) ↥LL.1 ((uU W ^ (-(a + j)) : (↥(OL LL))ˣ) : ↥(OL LL)) := by
    rw [hw0, algebraMap_units_zpow, ← zpow_add₀ hune]
    show _ = (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) ^ (-(a + (j : ℤ)))
    congr 1
    omega
  have hlam : (c * ∏ c' ∈ Fs.erase (uU W ^ (-(a + j))), (PowerSeries.constantCoeff w *
          (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) ^ k -
          algebraMap ↥(OL LL) ↥LL.1 (c' : ↥(OL LL)))) ≠ 0 := by
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun c' hc' => ?_)
    rw [hu0, sub_ne_zero]
    intro he
    exact (Finset.ne_of_mem_erase hc') (Units.ext (Subtype.val_injective he)).symm
  have hlamd := Submodule.sub_mem _ hkmem hzG.2.2.2
  rw [sub_sub_cancel] at hlamd
  have hdS := Submodule.smul_mem _ (c * ∏ c' ∈ Fs.erase (uU W ^ (-(a + j))), (PowerSeries.constantCoeff w *
          (algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL))) ^ k -
          algebraMap ↥(OL LL) ↥LL.1 (c' : ↥(OL LL))))⁻¹ hlamd
  rw [inv_smul_smul₀ hlam, hSub] at hdS
  exact hdA1 (hFAnti (show a + 1 ≤ -(k - (y : ℤ)) by omega) (Submodule.mem_inf.1 hdS).2)
end GlobalTheory.NL.IntegralScalarUnits
