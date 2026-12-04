-- Prove2me | solution 1 for GlobalTheory.PMon.exists_rep_of_fixed_frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:39:03.367843+00:00
-- url     : https://prove2.me/submissions/3827bfd6-ae29-4091-ac7d-d1eb8a540489

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
import Theorems.hex_37.hex_92.Thm_GlobalTheory_PMon_FrameChange_cont_of_frame
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_PMon_FrameChange_act_tz
import Theorems.hex_6b.hex_61.Thm_GlobalTheory_PMon_FrameChange_phi_iter_act
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_48.Thm_GlobalTheory_CrisPerFix_nontrivial_B
import Theorems.hex_e5.hex_b7.Thm_GlobalTheory_PMon_Fil_act
import Theorems.hex_94.hex_d6.Thm_GlobalTheory_PMon_Fil_sum
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_PMon_act_kur
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_PMon_evHom_apply
import Theorems.hex_82.hex_81.Thm_GlobalTheory_PMon_ev_act
import Theorems.hex_4d.hex_b2.Thm_GlobalTheory_PMon_ev_kur
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_PMon_phi_iter_kur
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_PMon_q_mem_Fil
import Theorems.hex_9a.hex_c4.Thm_GlobalTheory_PMon_tz_add
import Theorems.hex_4b.hex_c6.Thm_GlobalTheory_PMon_tz_zero
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_Pst_nontrivial_B
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_6d.hex_15.Thm_GlobalTheory_T_unramified_of_frobeniusIterate_fixed_filZero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
open FrameChange
namespace GlobalTheory.PMon
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) (w e : Fin r → n → ℤ) (U : Fin r → GL n P.R.BdR) (A : GL n P.R.B), IsRat r ρ → (∀ (m : Fin r) (g : ↥(GK K)), matD P ρ m g * (U m : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) = (U m : Matrix n n P.R.BdR) * Matrix.diagonal fun j => algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ w m j : ℚ_[l]ˣ) : ℚ_[l])) → (∀ i j, P.φB^[r] ((A : Matrix n n P.R.B) i j) = (A : Matrix n n P.R.B) i j) → (∀ m : Fin r, ∃ W : GL n P.R.BdR, UnitM P W ∧ (A : Matrix n n P.R.B).map (ev P m) = (U m : Matrix n n P.R.BdR) * Matrix.diagonal (fun j => tz P (e m j)) * (W : Matrix n n P.R.BdR)) → ∃ ρ' : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l), IsRat r ρ' ∧ Framed P ρ' (fun m j => w m j + e m j) ∧ (AdmSt P ρ' → AdmSt P ρ) := by
  intro l _ P AI T n _ _ K r ρ w e U A hρ hU hA hfr
  choose W hWu hAW using hfr
  haveI := nontrivial_B P
  have alg_inj : Function.Injective (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).injective
  let φr : P.R.B →+* P.R.B := ((P.φB ^ r : P.R.B →ₐ[ℚ_[l]] P.R.B) : P.R.B →+* P.R.B)
  have hφr : ∀ b, φr b = P.φB^[r] b := fun b => by simp [φr, AlgHom.coe_pow]
  let X : ↥(GK K) → Matrix n n P.R.B := fun g =>
    ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B) * (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) *
      (A : Matrix n n P.R.B).map (P.actQ (g : GQ l))
  have hXA : ∀ g, (A : Matrix n n P.R.B) * X g =
      (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) * (A : Matrix n n P.R.B).map (P.actQ (g : GQ l)) := by
    intro g
    simp only [X, ← mul_assoc, Units.mul_inv, one_mul]

  have h1 : (A : Matrix n n P.R.B).map φr = A := by
    ext i j; rw [Matrix.map_apply, hφr, hA]
  have h2 : ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B).map φr = ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B) := by
    have h3 : ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B).map φr * (A : Matrix n n P.R.B) = 1 := by
      conv_lhs => rw [← h1]
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    calc _ = ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B).map φr *
          ((A : Matrix n n P.R.B) * ((A⁻¹ : GL n P.R.B) : Matrix n n P.R.B)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  have hXfix : ∀ g i j, P.φB^[r] (X g i j) = X g i j := by
    intro g i j
    have eR : ((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)).map φr =
        (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
      ext a b; rw [Matrix.map_apply, Matrix.map_apply, hφr, phi_iter_kur, hρ.rat]
    have eA : ((A : Matrix n n P.R.B).map (P.actQ (g : GQ l))).map φr = (A : Matrix n n P.R.B).map (P.actQ (g : GQ l)) := by
      ext a b; rw [Matrix.map_apply, Matrix.map_apply, hφr, phi_iter_act, hA]
    have e : (X g).map φr = X g := by
      simp only [X, Matrix.map_mul, h2, eR, eA]
    rw [← hφr]; exact congrFun (congrFun e i) j

  have hev : ∀ (m : Fin r) g, (X g).map (ev P m) = (((W m)⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR) *
      Matrix.diagonal (fun j => algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ (w m j + e m j) : ℚ_[l]ˣ) : ℚ_[l])) *
      (W m : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) := by
    intro m g
    have hE : ∀ M : Matrix n n P.R.B, M.map (ev P m) = M.map (evHom P m) := fun M => by
      ext; simp [evHom_apply]
    have key := congrArg (fun M => M.map (evHom P m)) (hXA g)
    simp only [Matrix.map_mul] at key
    have k2 : ((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)).map (evHom P m) = matD P ρ m g := by
      ext i j; simp [matD, evHom_apply, ev_kur]
    have k3 : ((A : Matrix n n P.R.B).map (P.actQ (g : GQ l))).map (evHom P m) =
        ((A : Matrix n n P.R.B).map (evHom P m)).map (P.actQdR (g : GQ l)) := by
      ext i j; simp [evHom_apply, ev_act]
    rw [k2, k3, ← hE, hAW m, ← hE] at key
    set D := Matrix.diagonal (fun j => tz P (e m j))
    set Q' := Matrix.diagonal (fun j => algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ (w m j + e m j) : ℚ_[l]ˣ) : ℚ_[l]))
    have hD : Matrix.diagonal (fun j => tz P (-e m j)) * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j; rw [← tz_add, neg_add_cancel, tz_zero]
    have hDg : D.map (P.actQdR (g : GQ l)) = Matrix.diagonal (fun j =>
        algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ (e m j) : ℚ_[l]ˣ) : ℚ_[l])) * D := by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact FrameChange.act_tz P _ _
    have hcomm : Matrix.diagonal (fun j => algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ w m j : ℚ_[l]ˣ) : ℚ_[l])) *
        (Matrix.diagonal (fun j => algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ (e m j) : ℚ_[l]ˣ) : ℚ_[l])) * D) =
        D * Q' := by
      simp only [D, Q', Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      rw [zpow_add, Units.val_mul, map_mul]; ring
    rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, hU m g, hDg, mul_assoc _ _ (Matrix.diagonal _ * D),
      hcomm] at key

    have key2 : (W m : Matrix n n P.R.BdR) * (X g).map (ev P m) = Q' * (W m : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) := by
      have k4 : (U m : Matrix n n P.R.BdR) * (D * ((W m : Matrix n n P.R.BdR) * (X g).map (ev P m))) =
          (U m : Matrix n n P.R.BdR) * (D * (Q' * (W m : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)))) := by
        simpa only [mul_assoc] using key
      have k5 := (Units.mul_right_inj (U m)).mp k4
      have k6 := congrArg (fun M => Matrix.diagonal (fun j => tz P (-e m j)) * M) k5
      simpa only [← mul_assoc, hD, one_mul] using k6
    calc _ = (((W m)⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR) * ((W m : Matrix n n P.R.BdR) * (X g).map (ev P m)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [key2, mul_assoc]
  have hFil : ∀ (m : Fin r) g i j, ev P m (X g i j) ∈ Fil P 0 := by
    intro m g i j
    have := congrFun (congrFun (hev m g) i) j
    rw [Matrix.map_apply] at this
    rw [this, Matrix.mul_apply]
    refine Fil_sum fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.map_apply]
    exact Fil_mul_left (Fil_mul_left ((hWu m).2 i k) (q_mem_Fil P _)) (Fil_act _ ((hWu m).1 k j))
  have hpz := fun g i j => GlobalTheory.T.unramified_of_frobeniusIterate_fixed_filZero l P AI T r hρ.pos (X g i j) (hXfix g i j)
    (fun k hk => hFil ⟨k, hk⟩ g i j)
  choose N hNfr hNeq using hpz
  have hNmap : ∀ g, (Matrix.of (N g)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) = X g := fun g => by
    ext i j; rw [Matrix.map_apply, Matrix.of_apply, ← hNeq]
  have hNK : ∀ g i j, ((N g i j : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1 := fun g i j => hρ.le _ (hNfr g i j)
  have hρK : ∀ g i j, (((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1 := fun g i j => hρ.le _ (hρ.rat g i j)
  have hXact : ∀ g h : ↥(GK K), (X h).map (P.actQ (g : GQ l)) = X h := by
    intro g h; ext i j; rw [Matrix.map_apply, hNeq, act_kur P g (hNK h i j)]
  have hRact : ∀ g h : ↥(GK K), ((ρ h : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)).map (P.actQ (g : GQ l)) =
      (ρ h : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
    intro g h; ext i j; rw [Matrix.map_apply, Matrix.map_apply, act_kur P g (hρK h i j)]
  have hX1 : X 1 = 1 := by
    have hm1 : (A : Matrix n n P.R.B).map (P.actQ ((1 : ↥(GK K)) : GQ l)) = A := by
      ext i j; simp
    simp only [X, hm1, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one, Units.inv_mul]
  have hXmul : ∀ g h, X (g * h) = X g * X h := by
    intro g h
    apply (Units.mul_right_inj A).mp
    have hAgh : (A : Matrix n n P.R.B).map (P.actQ ((g * h : ↥(GK K)) : GQ l)) =
        ((A : Matrix n n P.R.B).map (P.actQ (h : GQ l))).map (P.actQ (g : GQ l)) := by
      ext i j; simp [AlgEquiv.mul_apply]
    rw [hXA, ← mul_assoc, hXA, mul_assoc, ← hXact g h, ← Matrix.map_mul, hXA, Matrix.map_mul, hRact, ← mul_assoc,
      map_mul ρ, Units.val_mul, Matrix.map_mul, hAgh]
  let ρ'' : ↥(GK K) →* Matrix n n ↥(MaximalUnramifiedExtension l) :=
    { toFun := fun g => Matrix.of (N g)
      map_one' := by
        have h : (Matrix.of (N 1)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) = (1 : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
          rw [hNmap, hX1, Matrix.map_one _ (map_zero _) (map_one _)]
        exact Matrix.map_injective alg_inj h
      map_mul' := fun g h => by
        have h' : (Matrix.of (N (g * h))).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) =
            (Matrix.of (N g) * Matrix.of (N h)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) := by
          rw [Matrix.map_mul, hNmap, hNmap, hNmap, hXmul]
        exact Matrix.map_injective alg_inj h' }
  have hρ' : ∀ g, ((ρ''.toHomUnits g : GL n ↥(MaximalUnramifiedExtension l)) : Matrix n n ↥(MaximalUnramifiedExtension l)) = Matrix.of (N g) := fun g => rfl
  have hmatD : ∀ (m : Fin r) g, matD P ρ''.toHomUnits m g = (X g).map (ev P m) := by
    intro m g; ext i j
    rw [matD, hρ', Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, hNeq, ev_kur]
  refine ⟨ρ''.toHomUnits, ?_, ?_, ?_⟩
  · refine { pos := hρ.pos, le := hρ.le, rat := fun g i j => hNfr g i j, cont := fun i j => ?_ }
    let m0 : Fin r := ⟨0, hρ.pos⟩
    refine FrameChange.cont_of_frame l P AI T n K (fun g => Matrix.of (N g)) (W m0) (fun j => w m0 j + e m0 j) (hWu m0)
      (fun g => ?_) i j
    rw [← hev m0 g]
    ext a b
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, hNeq, ev_kur]
    rfl
  · intro m
    refine ⟨(W m)⁻¹, ⟨fun i j => (hWu m).2 i j, fun i j => ?_⟩, fun g => ?_⟩
    · rw [inv_inv]; exact (hWu m).1 i j
    · rw [hmatD, hev, mul_assoc _ _ (Matrix.map _ _), ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · rintro ⟨K', hK, Q', hQ'⟩
    refine ⟨K', hK, Matrix.GeneralLinearGroup.map (Polynomial.C : P.R.B →+* Bst P) A * Q', fun g => ?_⟩
    have hQg := hQ' g
    have e1 : ((Matrix.GeneralLinearGroup.map (Polynomial.C : P.R.B →+* Bst P) A : GL n (Bst P)) : Matrix n n (Bst P)) =
        (A : Matrix n n P.R.B).map (Polynomial.C : P.R.B →+* Bst P) := rfl
    have e2 : ((A : Matrix n n P.R.B).map (Polynomial.C : P.R.B →+* Bst P)).map (actSt P (g : GQ l)) =
        ((A : Matrix n n P.R.B).map (P.actQ (g : GQ l))).map (Polynomial.C : P.R.B →+* Bst P) := by
      ext i j; simp [actSt_C]
    have e3 : ∀ M : Matrix n n ↥(MaximalUnramifiedExtension l), M.map (ks P) = (M.map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)).map
        (Polynomial.C : P.R.B →+* Bst P) := fun M => by ext; rfl
    rw [Units.val_mul, Matrix.map_mul, e1, e2, e3, ← mul_assoc, ← Matrix.map_mul, ← hXA, Matrix.map_mul, mul_assoc,
      ← hNmap, ← e3]
    exact congrArg _ hQg
end GlobalTheory.PMon
