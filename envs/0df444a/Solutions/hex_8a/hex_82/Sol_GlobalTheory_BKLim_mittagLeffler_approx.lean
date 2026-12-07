-- Prove2me | solution 1 for GlobalTheory.BKLim.mittagLeffler_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:11.70378+00:00
-- url     : https://prove2.me/submissions/28dcae5d-aec6-4713-9528-f56d22d06d65

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_39.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimitStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_33.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZeroStatement
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEStabilityPropertiesStatement
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatPowDvdPerPowMod
import Definitions.hex_83.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisLimitLatticeTowerStatement
import Definitions.hex_ce.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LimitBreuilKisinBasisInvariantEtaleStatement
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapBreuilKisinMatrixStatement
import Definitions.hex_58.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MittagLefflerImageBreuilKisinModPowStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentCoefficientsAinfModPowStatement
import Definitions.hex_99.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfPrincipalIdealSaturatedClosedStatement
import Definitions.hex_12.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisOfEtaleInvariantBoundedPolesStatement
import Definitions.hex_fa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescendRightInverseStatement
import Definitions.hex_98.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeApproximationMittagLeffler
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_73.hex_1d.Thm_GlobalTheory_BKLim_EtaleLimit_mul_mem
import Theorems.hex_5d.hex_63.Thm_GlobalTheory_BKLim_flatPow_dvd_perPow_mod
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_b4.hex_93.Thm_GlobalTheory_T_breuilKisinPreframe_bounded_poles
import Theorems.hex_58.hex_64.Thm_GlobalTheory_T_breuilKisin_descent_coefficients_ainf_mod_pow
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_T_breuilKisin_period_isUnit_wittTilt_and_ne_zero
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim
set_option maxHeartbeats 1000000
namespace GlobalTheory.BKLim
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d N : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (tw : Tower ρ) (F : ∀ n, Pre bk N (tw.d' n) fun g => (tw.ρ' n g).val) (T0 : Matrix (Fin d) (Fin d) (WCb l)) (R : ∀ n, Matrix (Fin d) (Fin (tw.d' n)) (WCb l)), IsUnit T0 → (∀ n i j, R n i j ∈ bk.OE) → (∀ n i j, (l : WCb l) ^ n ∣ (zW (tw.Pi n) * (F n).T - T0 * R n) i j) → ∀ n, ∃ c : ℕ, ∀ m, n ≤ m → ∀ s : Fin (tw.d' n) → bk.S, ∃ s' : Fin (tw.d' m) → bk.S, ∀ i, (l : WCb l) ^ n ∣ ((R n *ᵥ fun j => bk.evW (X ^ c * s j)) - R m *ᵥ fun j => bk.evW (s' j)) i := by
  intro l _ K bk τ hτ d N ρ tw F T0 R hT0 hR hRF n
  set I : Ideal (WCb l) := Ideal.span {(l : WCb l) ^ n} with hI
  let q : WCb l →+* WCb l ⧸ I := Ideal.Quotient.mk I
  have hq : ∀ w, (l : WCb l) ^ n ∣ w ↔ q w = 0 := fun w => by
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
  have hmat : ∀ {a b : ℕ} (A B : Matrix (Fin a) (Fin b) (WCb l)), (∀ i j, (l : WCb l) ^ n ∣ (A - B) i j) →
      A.map q = B.map q := by
    intro a b A B h
    ext i j
    simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub]
    exact (hq _).1 (h i j)
  have hvec : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) (WCb l)) (v : Fin b → WCb l),
      (fun i => q ((M *ᵥ v) i)) = M.map q *ᵥ fun j => q (v j) := fun M v => funext fun i => RingHom.map_mulVec q M v i
  obtain ⟨c, y, hcy⟩ := GlobalTheory.BKLim.flatPow_dvd_perPow_mod l K bk τ hτ (2 * N) n
  refine ⟨c, fun m hnm s => ?_⟩

  obtain ⟨Yn, Y'n, hYn, -⟩ := GlobalTheory.T.breuilKisinPreframe_bounded_poles l K bk τ hτ N (tw.d' n) _ (F n)
  obtain ⟨Ym, Y'm, hYm, hYYm⟩ := GlobalTheory.T.breuilKisinPreframe_bounded_poles l K bk τ hτ N (tw.d' m) _ (F m)
  obtain ⟨Sm, hSm⟩ := (tw.onto m).surj
  have hu : IsUnit (inclW l τ ^ N) := (GlobalTheory.T.breuilKisin_period_isUnit_wittTilt_and_ne_zero l K bk τ hτ).1.pow N

  have hTY : (F m).T * Y'm.map (inclW l) = inclW l τ ^ N • (1 : Matrix _ _ (WCb l)) := by
    have h1 : (Ym * Y'm).map (inclW l) = (τ ^ (2 * N) • (1 : Matrix _ _ (Ainf l))).map (inclW l) := by rw [hYYm]
    rw [Matrix.map_mul, hYm] at h1
    have h2 : (τ ^ (2 * N) • (1 : Matrix (Fin (tw.d' m)) (Fin (tw.d' m)) (Ainf l))).map (inclW l) =
        inclW l τ ^ N • (inclW l τ ^ N • (1 : Matrix (Fin (tw.d' m)) (Fin (tw.d' m)) (WCb l))) := by
      rw [smul_smul, ← pow_add, ← two_mul, ← map_pow]
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [← hu.smul_left_cancel, ← Matrix.smul_mul, h1, h2]
  let qi : Ainf l →+* WCb l ⧸ I := q.comp (inclW l)
  have hv : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Ainf l)) (v : Fin b → Ainf l),
      (fun i => qi ((M *ᵥ v) i)) = M.map qi *ᵥ fun j => qi (v j) := fun M v => funext fun i => RingHom.map_mulVec qi M v i
  have hzq : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ_[l]),
      (M.map (algebraMap ℤ_[l] (Ainf l))).map qi = (zW M).map q := fun M => by
    ext i j
    show q (inclW l (algebraMap ℤ_[l] (Ainf l) (M i j))) = q (algebraMap ℤ_[l] (WCb l) (M i j))
    congr 1
    exact (inclWA l).commutes _

  have F1 : T0.map q * (R n).map q = (zW (tw.Pi n)).map q * (F n).T.map q := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    exact (hmat _ _ fun i j => by rw [Matrix.sub_apply, dvd_sub_comm, ← Matrix.sub_apply]; exact hRF n i j)
  have F2 : T0.map q * (R m).map q = (zW (tw.Pi m)).map q * (F m).T.map q := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    exact (hmat _ _ fun i j => by
      rw [Matrix.sub_apply, dvd_sub_comm, ← Matrix.sub_apply]; exact dvd_trans (pow_dvd_pow _ hnm) (hRF m i j))
  have F3 : (zW (tw.Pi m)).map q * (zW Sm).map q = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_one q (map_zero q) (map_one q)]
    refine hmat _ _ fun i j => dvd_trans (pow_dvd_pow _ hnm) ?_
    have h := map_dvd (algebraMap ℤ_[l] (WCb l)) (hSm i j)
    rw [map_pow, map_natCast] at h
    convert h using 1
    rw [← Matrix.map_mul, Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have F4 : Yn.map qi = qi τ ^ N • (F n).T.map q := by
    have : Yn.map qi = (Yn.map (inclW l)).map q := by ext i j; rfl
    rw [this, hYn]; ext i j; simp [qi]
  have F5 : (F m).T.map q * Y'm.map qi = qi τ ^ N • (1 : Matrix _ _ (WCb l ⧸ I)) := by
    have : Y'm.map qi = (Y'm.map (inclW l)).map q := by ext i j; rfl
    rw [this, ← Matrix.map_mul, hTY]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [qi]
  have hXc : q (inclW l (bk.ev X ^ c)) = qi τ ^ (2 * N) * qi y := by
    have h0 : (l : WCb l) ^ n ∣ inclW l (bk.ev X ^ c - τ ^ (2 * N) * y) := by
      have := map_dvd (inclW l) hcy
      rwa [map_pow, map_natCast] at this
    have h := (hq _).1 h0
    rw [map_sub, map_sub, sub_eq_zero] at h
    rw [h]
    simp [qi]
  have F6 : (fun j => q (bk.evW (X ^ c * s j))) = (qi τ ^ (2 * N) * qi y) • fun j => qi (bk.ev (s j)) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← hXc]
    show q (inclW l (bk.ev (X ^ c * s j))) = q (inclW l (bk.ev X ^ c)) * q (inclW l (bk.ev (s j)))
    rw [map_mul, map_pow, map_mul, map_mul]

  set e : Fin (tw.d' n) → WCb l ⧸ I := fun j => qi (bk.ev (s j)) with he
  set zA := algebraMap ℤ_[l] (Ainf l) with hzA
  set w1 : Fin (tw.d' m) → Ainf l := (Sm.map zA) *ᵥ ((tw.Pi n).map zA *ᵥ (Yn *ᵥ fun j => bk.ev (s j))) with hw1
  set a : Fin (tw.d' m) → Ainf l := y • (Y'm *ᵥ w1) with ha
  have hqa : (fun j => q (inclW l (a j))) =
      qi y • (Y'm.map qi *ᵥ ((zW Sm).map q *ᵥ ((zW (tw.Pi n)).map q *ᵥ (Yn.map qi *ᵥ e)))) := by
    have h0 : (fun j => q (inclW l (a j))) = qi y • fun j => qi ((Y'm *ᵥ w1) j) := by
      funext j
      simp only [ha, Pi.smul_apply, smul_eq_mul, map_mul]
      rfl
    rw [h0, hv, hw1, hv, hv, hv, hzq, hzq]
  obtain ⟨T0i, hT0i⟩ := (hT0.map (RingHom.mapMatrix q)).exists_left_inv
  have hT0i' : T0i * T0.map q = 1 := hT0i
  have G : (R n).map q *ᵥ ((qi τ ^ (2 * N) * qi y) • e) =
      (R m).map q *ᵥ (qi y • (Y'm.map qi *ᵥ ((zW Sm).map q *ᵥ ((zW (tw.Pi n)).map q *ᵥ (Yn.map qi *ᵥ e))))) := by
    have canc : ∀ u v : Fin d → WCb l ⧸ I, T0.map q *ᵥ u = T0.map q *ᵥ v → u = v := fun u v h => by
      have := congrArg (fun x => T0i *ᵥ x) h
      simpa only [Matrix.mulVec_mulVec, hT0i', Matrix.one_mulVec] using this
    apply canc
    have L : T0.map q *ᵥ ((R n).map q *ᵥ ((qi τ ^ (2 * N) * qi y) • e)) =
        (qi τ ^ (2 * N) * qi y) • (((zW (tw.Pi n)).map q * (F n).T.map q) *ᵥ e) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, F1]
    have Rr : T0.map q *ᵥ ((R m).map q *ᵥ (qi y • (Y'm.map qi *ᵥ ((zW Sm).map q *ᵥ ((zW (tw.Pi n)).map q *ᵥ (Yn.map qi *ᵥ e)))))) =
        (qi y * qi τ ^ N * qi τ ^ N) • (((zW (tw.Pi n)).map q * (F n).T.map q) *ᵥ e) := by
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [F2, Matrix.mul_assoc ((zW (tw.Pi m)).map q), F5, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.smul_mul, F3, Matrix.one_mul, F4]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, smul_smul]
      first | rfl | (congr 1; ring)
    rw [L, Rr]
    congr 1
    ring
  have hev : ∀ t : bk.S, bk.evW t ∈ bk.OE := fun t => by
    intro k
    exact ⟨0, t, 0, by simp⟩
  have hxOE : ∀ i, (R n *ᵥ fun j => bk.evW (X ^ c * s j)) i ∈ bk.OE := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hR n i j) (hev _)
  obtain ⟨s', hs'⟩ := GlobalTheory.T.breuilKisin_descent_coefficients_ainf_mod_pow l K bk d (tw.d' m) n (R m) (R n *ᵥ fun j => bk.evW (X ^ c * s j)) a (hR m) hxOE
    (fun i => by
      rw [hq, Pi.sub_apply, map_sub, sub_eq_zero]
      have h1 : q ((R n *ᵥ fun j => bk.evW (X ^ c * s j)) i) =
          ((R n).map q *ᵥ fun j => q (bk.evW (X ^ c * s j))) i := congrFun (hvec (R n) fun j => bk.evW (X ^ c * s j)) i
      have h2 : q ((R m *ᵥ fun j => inclW l (a j)) i) = ((R m).map q *ᵥ fun j => q (inclW l (a j))) i :=
        congrFun (hvec (R m) fun j => inclW l (a j)) i
      rw [h1, h2, F6, hqa, G])
  exact ⟨s', hs'⟩
end GlobalTheory.BKLim
