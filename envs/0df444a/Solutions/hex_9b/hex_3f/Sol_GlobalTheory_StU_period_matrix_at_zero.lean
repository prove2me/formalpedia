-- Prove2me | solution 1 for GlobalTheory.StU.period_matrix_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:04:43.829681+00:00
-- url     : https://prove2.me/submissions/56161e0a-32cb-4047-8bac-a29ea6605052

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistablePeriodMatrixOfIsSemistable
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWitt
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulUnramifiedEqWittBcris
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_b5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodMatrixAtLogZero
import Theorems.hex_4c.hex_e5.Thm_GlobalTheory_StU_mmap_mul
import Theorems.hex_05.hex_55.Thm_GlobalTheory_StU_mmap_one
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_StU_mmap_pow
import Theorems.hex_c4.hex_25.Thm_GlobalTheory_StU_mmap_sum_smul
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_StU_pow_eq_zero_field
import Theorems.hex_65.hex_93.Thm_GlobalTheory_StU_eval_kur
import Theorems.hex_3e.hex_88.Thm_GlobalTheory_StU_M_fixed
import Theorems.hex_9d.hex_c2.Thm_GlobalTheory_StU_Phi_fixed
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_StU_const_of_fixed
import Theorems.hex_2f.hex_ef.Thm_GlobalTheory_StU_iter_deriv
import Theorems.hex_4d.hex_91.Thm_GlobalTheory_StU_ev_actSt
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_StU_ev_phiSt
import Theorems.hex_83.hex_c7.Thm_GlobalTheory_StU_taylor_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_b8.hex_cc.Thm_GlobalTheory_FrobInj_clear_den
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_MemLoc_fits_inv
import Theorems.hex_dc.hex_65.Thm_GlobalTheory_PMon_exists_periodMatrix_of_isSst
import Theorems.hex_18.hex_17.Thm_GlobalTheory_Pst_NoLog_kummer_not_coboundary
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_Pst_nontrivial_B
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_88.hex_93.Thm_GlobalTheory_SeedF_aw_injective
import Theorems.hex_fc.hex_ab.Thm_GlobalTheory_SeedF_clear_den
import Theorems.hex_be.hex_50.Thm_GlobalTheory_TeichmullerPowerUnit_exists_pow_mul_u_eq_aB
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.StU
open Polynomial
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {d : ℕ}
namespace GlobalTheory.StU
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (C : Core l), Fits T C → ∀ (d : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (b : P.R.B) (c : ↥(GK K) → ℤ_[l]), ((∀ g : ↥(GK K), actSt P (g : GQ l) (Polynomial.X + Polynomial.C b) = Polynomial.X + Polynomial.C b + Polynomial.C ((c g : ℚ_[l]) • P.tB)) ∧ phiSt P (Polynomial.X + Polynomial.C b) = (l : Bst P) * (Polynomial.X + Polynomial.C b)) → IsSst P (qRep ρ) → ∃ (U U' : Matrix (Fin d) (Fin d) (Per.Bcris l)) (c₁ c₃ k : ℕ) (F F' Mn : Matrix (Fin d) (Fin d) (Wq l bk.a)), U * U' = 1 ∧ F * F' = (l : Wq l bk.a) ^ c₃ • (1 : Matrix (Fin d) (Fin d) (Wq l bk.a)) ∧ (l : Per.Bcris l) ^ c₁ • U.map (Per.φB l) = U * F.map ((Per.aB l).comp (wA l bk.a).toRingHom) ∧ Mn ^ d = 0 ∧ ∀ g : ↥(GK K), (ρ g).val.map (Per.zB l) * U.map (Per.σB (g : GQ l)) = U * ∑ i ∈ Finset.range d, (C.qB (((i.factorial : ℚ_[l]) * (l : ℚ_[l]) ^ (k * i))⁻¹) * (Per.zB l (c g) * C.tB) ^ i) • (Mn.map ((Per.aB l).comp (wA l bk.a).toRingHom)) ^ i := by
  intro l _ K bk P AI T C hF d ρ b c ⟨hact, hphi⟩ hS
  obtain ⟨Q, hQ⟩ := GlobalTheory.PMon.exists_periodMatrix_of_isSst l P AI T (Fin d) K _ (Pi.basisFun ℚ_[l] (Fin d)) (qRep ρ) hS
  set R : ↥(GK K) → Matrix (Fin d) (Fin d) ℚ_[l] := fun g => (ρ g).val.map (fun z => (z : ℚ_[l])) with hRdef
  have hR : ∀ g, LinearMap.toMatrix (Pi.basisFun ℚ_[l] (Fin d)) (Pi.basisFun ℚ_[l] (Fin d)) (qRep ρ g) = R g := by
    intro g; ext i j; simp [qRep, R, LinearMap.toMatrix_eq_toMatrix']
  set Qm : Matrix (Fin d) (Fin d) (Bst P) := (Q : Matrix (Fin d) (Fin d) (Bst P)) with hQmdef
  set Qi : Matrix (Fin d) (Fin d) (Bst P) := ((Q⁻¹ : GL (Fin d) (Bst P)) : Matrix (Fin d) (Fin d) (Bst P)) with hQidef
  have hQQ : Qm * Qi = 1 := by simp [Qm, Qi]
  have hQ' : ∀ g : ↥(GK K), (R g).map (algebraMap ℚ_[l] (Bst P)) * Qm.map (actSt P (g : GQ l)) = Qm :=
    fun g => by rw [← hR]; exact hQ g
  have hK := GlobalTheory.Pst.NoLog.kummer_not_coboundary l P AI T K
  obtain ⟨y, hy, hyfix⟩ := const_of_fixed P hK _ (M_fixed P R Qm Qi hQQ hQ')
  obtain ⟨yF, hyF, hyFfix⟩ := const_of_fixed P hK _ (fun g => (Phi_fixed P R Qm Qi hQQ hQ' g).1)
  obtain ⟨yF', hyF', hyF'fix⟩ := const_of_fixed P hK _ (fun g => (Phi_fixed P R Qm Qi hQQ hQ' g).2)
  set N := max d (Finset.univ.sup (fun p : Fin d × Fin d => (Qm p.1 p.2).natDegree) + 1) with hNdef
  have hN : ∀ i j, (Qm i j).natDegree < N := fun i j =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin d × Fin d => (Qm p.1 p.2).natDegree)
      (Finset.mem_univ (i, j)))) (le_max_right _ _)
  have hdN : d ≤ N := le_max_left _ _
  set ev0 : Bst P →+* P.R.B := Polynomial.evalRingHom (-b) with hev0
  set U₀ := Qm.map ev0 with hU₀
  set U₀' := Qi.map ev0 with hU₀'
  set m := y.map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) with hm
  have hU : U₀ * U₀' = 1 := by rw [← mmap_mul, hQQ, mmap_one]
  have hU' : U₀' * U₀ = 1 := mul_eq_one_comm.1 hU
  have hym : (y.map (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P))).map ev0 = m := by
    ext i j; simp only [Matrix.map_apply, hev0, Polynomial.coe_evalRingHom, eval_kur, hm]
  have hdk : ∀ k, (Qm.map (derivative^[k])).map ev0 = U₀ * m ^ k := fun k => by
    rw [iter_deriv P Qm Qi hQQ y hy k, mmap_mul, mmap_pow, hym]
  have hmN : m ^ N = 0 := by
    have h0 : Qm.map (derivative^[N]) = 0 := by
      ext i j; simp [Polynomial.iterate_derivative_eq_zero (hN i j)]
    have h1 := hdk N
    rw [h0, Matrix.map_zero _ (map_zero _)] at h1
    calc m ^ N = U₀' * (U₀ * m ^ N) := by rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
      _ = 0 := by rw [← h1, Matrix.mul_zero]

  have hgal : ∀ g : ↥(GK K), (R g).map (algebraMap ℚ_[l] P.R.B) * U₀.map (P.actQ (g : GQ l)) =
      ∑ k ∈ Finset.range N, ((-((c g : ℚ_[l]) • P.tB)) ^ k * algebraMap ℚ_[l] P.R.B ((k.factorial : ℚ_[l])⁻¹)) •
        (U₀ * m ^ k) := by
    intro g
    set eg : Bst P →+* P.R.B := Polynomial.evalRingHom (-((c g : ℚ_[l]) • P.tB) + -b) with heg
    have h1 := congrArg (fun A => Matrix.map A eg) (hQ' g)
    simp only [mmap_mul] at h1
    have e1 : ((R g).map (algebraMap ℚ_[l] (Bst P))).map eg = (R g).map (algebraMap ℚ_[l] P.R.B) := by
      ext i j; simp [heg]
    have e2 : (Qm.map (actSt P (g : GQ l))).map eg = U₀.map (P.actQ (g : GQ l)) := by
      ext i j
      simp only [Matrix.map_apply, heg, Polynomial.coe_evalRingHom, hU₀, hev0]
      exact ev_actSt P b _ _ (hact g) _
    rw [e1, e2] at h1
    rw [h1]
    ext i j
    simp only [Matrix.map_apply, heg, Polynomial.coe_evalRingHom, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [taylor_sum P (-b) _ _ N (hN i j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have := congrFun (congrFun (hdk k) i) j
    simpa only [Matrix.map_apply, hev0, Polynomial.coe_evalRingHom] using this

  set f := yF.map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) with hf
  set f' := yF'.map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) with hf'
  have hevk : ∀ z : Matrix (Fin d) (Fin d) ↥(MaximalUnramifiedExtension l),
      (z.map (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P))).map ev0 = z.map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
    intro z; ext i j; simp only [Matrix.map_apply, hev0, Polynomial.coe_evalRingHom, eval_kur]
  have hevφ : ∀ A : Matrix (Fin d) (Fin d) (Bst P), (A.map (phiSt P)).map ev0 = (A.map ev0).map P.φB := by
    intro A; ext i j
    simp only [Matrix.map_apply, hev0, Polynomial.coe_evalRingHom]
    exact ev_phiSt P b hphi _
  have hφ : U₀.map P.φB = U₀ * f := by
    have e : Qm.map (phiSt P) = Qm * (Qi * Qm.map (phiSt P)) := by rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
    have := congrArg (fun A => Matrix.map A ev0) e
    rw [hevφ, hyF, mmap_mul, hevk] at this
    exact this
  have hφ' : U₀'.map P.φB * U₀ = f' := by
    have := congrArg (fun A => Matrix.map A ev0) hyF'
    rw [mmap_mul, hevφ, hevk] at this
    exact this
  have hff : f * f' = 1 := by
    have e : f = U₀' * U₀.map P.φB := by rw [hφ, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [e, ← hφ']
    calc U₀' * U₀.map P.φB * (U₀'.map P.φB * U₀) = U₀' * (U₀ * U₀').map P.φB * U₀ := by
          rw [mmap_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, mmap_one, Matrix.mul_one, hU']

  have hC := (GlobalTheory.MemLoc.fits_inv l P AI T C hF).1
  set e : P.R.B →+* Per.Bcris l := T.eB.toRingHom with he
  set aw : Wq l bk.a →+* Per.Bcris l := (Per.aB l).comp (wA l bk.a).toRingHom with haw
  have hent : ∀ G : Matrix (Fin d) (Fin d) P.R.B, (∀ g : ↥(GK K), G.map (P.actQ (g : GQ l)) = G) →
      ∀ i j, ∃ (n : ℕ) (w : Wq l bk.a), ((l : ℕ) : Per.Bcris l) ^ n * (G.map e) i j = aw w := by
    intro G hG i j
    obtain ⟨x, hxK, hx⟩ := hC K (e (G i j)) fun g hg => by
      have h1 := congrFun (congrFun (hG ⟨g, hg⟩) i) j
      simp only [Matrix.map_apply] at h1
      simp only [he, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [← T.actB, h1]
    obtain ⟨n, w, hw⟩ := GlobalTheory.TeichmullerPowerUnit.exists_pow_mul_u_eq_aB l K bk C x hxK
    exact ⟨n, w, by rw [Matrix.map_apply, ← hx, hw]; rfl⟩
  obtain ⟨k₁, F, hF1⟩ := GlobalTheory.SeedF.clear_den aw _ (hent f hyFfix)
  obtain ⟨k₂, F', hF2⟩ := GlobalTheory.SeedF.clear_den aw _ (hent f' hyF'fix)
  obtain ⟨k, Fm, hFm⟩ := GlobalTheory.SeedF.clear_den aw _ (hent m hyfix)
  have hinj : Function.Injective (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
    haveI := nontrivial_B P; exact (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).injective
  have hyN : y ^ N = 0 := by
    apply Matrix.map_injective hinj
    show (y ^ N).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) = (0 : Matrix (Fin d) (Fin d) ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)
    rw [mmap_pow, Matrix.map_zero _ (map_zero _)]
    exact hmN
  have hyd : y ^ d = 0 := pow_eq_zero_field y ⟨N, hyN⟩
  have hmd : (m.map e) ^ d = 0 := by
    rw [← mmap_pow, hm, ← mmap_pow, hyd, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
  have hFmd : Fm ^ d = 0 := by
    apply Matrix.map_injective (GlobalTheory.SeedF.aw_injective C bk.a)
    change (Fm ^ d).map aw = (0 : Matrix (Fin d) (Fin d) (Wq l bk.a)).map aw
    rw [mmap_pow, ← hFm, _root_.smul_pow, hmd, smul_zero, Matrix.map_zero _ (map_zero _)]
  set Mn := -Fm with hMn
  have hMnd : Mn ^ d = 0 := by rw [hMn, neg_pow, hFmd, mul_zero]
  refine ⟨U₀.map e, U₀'.map e, k₁, k₁ + k₂, k, F, F', Mn, ?_, ?_, ?_, hMnd, ?_⟩
  · rw [← mmap_mul, hU, mmap_one]
  · apply Matrix.map_injective (GlobalTheory.SeedF.aw_injective C bk.a)
    change (F * F').map aw = (((l : ℕ) : Wq l bk.a) ^ (k₁ + k₂) • (1 : Matrix (Fin d) (Fin d) (Wq l bk.a))).map aw
    rw [mmap_mul, ← hF1, ← hF2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← mmap_mul, hff, mmap_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  · have hφe : (U₀.map e).map (Per.φB l) = (U₀.map P.φB).map e := by
      ext i j
      simp only [Matrix.map_apply, he, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      exact (T.frob _).symm
    rw [hφe, hφ, mmap_mul, ← hF1, Matrix.mul_smul]
  · intro g

    have hz : (ρ g).val.map (Per.zB l) = ((R g).map (algebraMap ℚ_[l] P.R.B)).map e := by
      ext i j
      simp only [Matrix.map_apply, hRdef, he, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      exact (T.zB _).symm
    have hσ : (U₀.map e).map (Per.σB (g : GQ l)) = (U₀.map (P.actQ (g : GQ l))).map e := by
      ext i j
      simp only [Matrix.map_apply, he, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      exact (T.actB _ _).symm
    have hMa : Mn.map aw = -(((l : ℕ) : Per.Bcris l) ^ k • m.map e) := by
      rw [hFm]; ext i j; simp [hMn]
    have hl0 : ((l : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have he1 : e ((c g : ℚ_[l]) • P.tB) = Per.zB l (c g) * C.tB := by
      rw [Algebra.smul_def, map_mul, ← hF.t]
      simp only [he, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [T.zB]
    have hterm : ∀ i : ℕ, e ((-((c g : ℚ_[l]) • P.tB)) ^ i * algebraMap ℚ_[l] P.R.B ((i.factorial : ℚ_[l])⁻¹)) •
        (U₀.map e * (m.map e) ^ i) = U₀.map e * ((C.qB (((i.factorial : ℚ_[l]) * (l : ℚ_[l]) ^ (k * i))⁻¹) *
          (Per.zB l (c g) * C.tB) ^ i) • (Mn.map aw) ^ i) := by
      intro i
      have hn : ((i.factorial : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
      have hinv : e (algebraMap ℚ_[l] P.R.B ((i.factorial : ℚ_[l])⁻¹)) = C.qB ((i.factorial : ℚ_[l])⁻¹) := by
        have h1 : e (algebraMap ℚ_[l] P.R.B ((i.factorial : ℚ_[l])⁻¹)) * ((i.factorial : ℕ) : Per.Bcris l) = 1 := by
          rw [← map_natCast e, ← map_natCast (algebraMap ℚ_[l] P.R.B), ← map_mul, ← map_mul, inv_mul_cancel₀ hn,
            map_one, map_one]
        have h2 : ((i.factorial : ℕ) : Per.Bcris l) * C.qB ((i.factorial : ℚ_[l])⁻¹) = 1 := by
          rw [← map_natCast C.qB, ← map_mul, mul_inv_cancel₀ hn, map_one]
        exact left_inv_eq_right_inv h1 h2
      have hq : C.qB (((i.factorial : ℚ_[l]) * (l : ℚ_[l]) ^ (k * i))⁻¹) * ((l : ℕ) : Per.Bcris l) ^ (k * i) =
          C.qB ((i.factorial : ℚ_[l])⁻¹) := by
        rw [← map_natCast C.qB l, ← map_pow, ← map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0),
          mul_one]
      rw [hMa, ← neg_smul (((l : ℕ) : Per.Bcris l) ^ k) (m.map e), _root_.smul_pow (-(((l : ℕ) : Per.Bcris l) ^ k)) (m.map e) i,
        smul_smul, Matrix.mul_smul]
      congr 1
      rw [map_mul, map_pow, map_neg, he1, hinv, ← hq, neg_pow, neg_pow (((l : ℕ) : Per.Bcris l) ^ k), ← pow_mul]
      ring
    rw [hz, hσ, ← mmap_mul, hgal g, mmap_sum_smul]
    simp only [mmap_mul, mmap_pow]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_range_add_sum_Ico _ hdN, Finset.sum_eq_zero (s := Finset.Ico d N), add_zero]
    intro i hi
    rw [← mmap_pow, pow_eq_zero_of_le (Finset.mem_Ico.1 hi).1 hMnd, Matrix.map_zero _ (map_zero _), smul_zero]
end GlobalTheory.StU
