-- Prove2me | solution 1 for GlobalTheory.CrisToDR.exists_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:42.848478+00:00
-- url     : https://prove2.me/submissions/4bde52ae-d048-45bb-92a2-d35c82cf3f03

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateDcrisFrobeniusEigen
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedWittElementEq
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Theorems.hex_eb.hex_a7.Thm_GlobalTheory_CrisToDR_psiA_inA
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_CrisToDR_psiA_inO
import Theorems.hex_fd.hex_16.Thm_GlobalTheory_CrisToDR_thetaD_psiA
import Theorems.hex_fe.hex_71.Thm_GlobalTheory_CrisToDR_mem_sq_of_psiA
import Theorems.hex_39.hex_31.Thm_DeRhamFiltrationZero_Bridge_alg_mem_FilD_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_38.Thm_GlobalTheory_AcrisK_exists_pow_mul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_AcrisK_galB_inK
import Theorems.hex_0b.hex_65.Thm_GlobalTheory_AcrisK_galB_toB
import Theorems.hex_78.hex_56.Thm_GlobalTheory_AcrisK_galC_inC
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_AcrisK_ofA_inO
import Theorems.hex_9b.hex_31.Thm_GlobalTheory_BKGal_TaylorFil_alg_mem_FilD_iff
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_d4.hex_f3.Thm_GlobalTheory_MemLoc_TiedUnif_alg_mem_FilD_zero
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_c9.hex_0e.Thm_GlobalTheory_PZ_ColmezVec_act_acris
import Theorems.hex_e5.hex_a8.Thm_GlobalTheory_PZ_ColmezVec_ext_BK
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_45.hex_4a.Thm_GlobalTheory_RingIface_alg_mem_FilD_zero
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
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
import Theorems.hex_76.hex_fa.Thm_GlobalTheory_WittCompat_exists_unramified_witt_element
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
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


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.MemLoc GlobalTheory.BKReal GlobalTheory.Prism
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.CrisToDR
variable {l : ℕ} [Fact l.Prime]
private theorem aB_eq_aC_pt (a : Ainf l) :
    Per.aB l a = algebraMap (Per.Acris l) (Per.Bcris l) (aC l a) := GlobalTheory.RingIface.aB_eq_alg l a
private theorem j_aC_pt (C : Core l) (a : Ainf l) : C.j (aC l a) = aDp l a :=
  (congrArg C.j (GlobalTheory.RingIface.tower l a)).trans
    (C.j_cris.on0 (algebraMap (Per.Ainf l) (Per.Acris0 l) a))
end GlobalTheory.CrisToDR
end
end

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.MemLoc GlobalTheory.BKReal GlobalTheory.Prism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisToDR
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisToDR
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ K : FinExt l, ∃ Ψ : BK K →+* P.R.BdR,
      (∀ c : ↥K.1, Ψ (inK K c) = algebraMap ↥K.1 P.R.BdR c) ∧
      (∀ (g : ↥(GK K)) (b : BK K), (P.PD K).actdR g (Ψ b) = Ψ (galB g b)) ∧
      (∀ b, Ψ b ∈ (P.PD K).Fil 0) ∧
      (∀ x : AK K, thetaK K x = 0 → Ψ (toB K (ofA K x)) ∈ (P.PD K).Fil 1) ∧
      (∀ x : AK K, thetaK K x = 0 → x ∉ RingHom.ker (thetaK K) ^ 2 → Ψ (toB K (ofA K x)) ∉ (P.PD K).Fil 2) := by
  intro l _ P AI ⟨T⟩ K
  obtain ⟨C, hC⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI T
  let j : Per.Acris l →+* P.R.B := T.eB.symm.toRingHom.comp (algebraMap (Per.Acris l) (Per.Bcris l))
  let u : Per.Acris l →+* P.R.BdR := (P.PD K).ι.toRingHom.comp j
  have hu : ∀ a, u a = (P.PD K).ι (T.eB.symm (algebraMap (Per.Acris l) (Per.Bcris l) a)) := fun _ => rfl
  have huv : ∀ w : W0 K, u (aC l (wA l (fK K) w)) = algebraMap ↥K.1 P.R.BdR (oK K (thetaW (fK K) K w)) := fun w =>
    (GlobalTheory.WittCompat.exists_unramified_witt_element l P AI T K w).elim fun c hc =>
      (((congrArg (fun b => (P.PD K).ι (T.eB.symm b)) (aB_eq_aC_pt _).symm).trans
        (congrArg (P.PD K).ι hc.2).symm).trans ((P.PD K).ι.commutes c)).trans
        ((IsScalarTower.algebraMap_apply ↥(K0 K) ↥K.1 P.R.BdR c).trans (congrArg _ hc.1))
  have h1 := liftB_inK u (algebraMap ↥K.1 P.R.BdR) huv
  have h2 := liftB_inC u (algebraMap ↥K.1 P.R.BdR) huv
  generalize liftB u (algebraMap ↥K.1 P.R.BdR) huv = Ψ at h1 h2
  have hD : ∀ a, T.eD (u a) = algebraMap (Per.BdRp l) (Per.BdR l) (C.j a) := fun a => by
    rw [hu, P.PD_ι, hC.ι, RingEquiv.apply_symm_apply, C.ι_j]
  have hA : ∀ x : AK K, T.eD (Ψ (toB K (ofA K x))) = algebraMap (Per.BdRp l) (Per.BdR l) (psiA C K x) := fun x =>
    GlobalTheory.AinfK.induction_on x (fun a c => by
      simp only [map_mul]
      rw [ofA_inA, ofA_inO, ← inK_oK, h1, h2, hD, psiA_inA, psiA_inO]
      congr 1
      · exact congrArg _ (j_aC_pt C a)
      · exact hC.o _)
      fun x y hx hy => by simp only [map_add, hx, hy]
  have hfil : ∀ (n : ℕ) (x : AK K), Ψ (toB K (ofA K x)) ∈ (P.PD K).Fil n ↔ psiA C K x ∈ Per.FilP l n := fun n x => by
    rw [T.fil, hA, GlobalTheory.BKGal.TaylorFil.alg_mem_FilD_iff]
  have hsm : ∀ (c : ↥K.1) (b : BK K), Ψ (inK K c * b) = c • Ψ b := fun c b => by
    rw [map_mul, h1, Algebra.smul_def]
  refine ⟨Ψ, h1, fun g b => ?_, fun b => ?_, fun x hx => ?_, fun x hx hx2 h => ?_⟩
  · refine RingHom.congr_fun (GlobalTheory.PZ.ColmezVec.ext_BK (((P.PD K).actdR g).toAlgHom.toRingHom.comp Ψ)
      (Ψ.comp (galB g)) (fun c => ?_) fun a => ?_) b
    · rw [RingHom.comp_apply, RingHom.comp_apply, galB_inK, h1]
      exact ((P.PD K).actdR g).commutes c
    · rw [RingHom.comp_apply, RingHom.comp_apply, galB_toB, galC_inC, h2, h2, hu, hu,
        ← GlobalTheory.PZ.ColmezVec.act_acris T K g, (P.PD K).ι_comm]
      rfl
  · obtain ⟨D, z, hz⟩ := exists_pow_mul b
    have hz0 : Ψ (toB K z) ∈ (P.PD K).Fil 0 := GlobalTheory.AcrisK.induction_on z (fun a c => by
      rw [map_mul, ← inK_oK, mul_comm, hsm, h2]
      refine Submodule.smul_mem _ _ ?_
      rw [T.fil, hD]
      exact GlobalTheory.MemLoc.TiedUnif.alg_mem_FilD_zero _)
      fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy
    have hl : ((l : ↥K.1) ^ D) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    rw [← hz, ← map_natCast (inK K), ← map_pow, hsm] at hz0
    exact (Submodule.smul_mem_iff _ hl).1 hz0
  · refine (hfil 1 x).2 (((thetaD_props l).2.1 _).1 ?_)
    rw [thetaD_psiA, hx]
    rfl
  · exact hx2 (mem_sq_of_psiA C K x hx ((hfil 2 x).1 h))
end GlobalTheory.CrisToDR
