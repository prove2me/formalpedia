-- Prove2me | solution 1 for GlobalTheory.WeilReal.QuadAlg.fock_eq_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:39.713852+00:00
-- url     : https://prove2.me/submissions/0b94e4fd-f73b-4b86-9b76-d29be5d82b68

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
import Theorems.hex_0b.hex_b6.Thm_GlobalTheory_WeilReal_QuadAlg_sum_eq
import Theorems.hex_a1.hex_3b.Thm_GlobalTheory_WeilReal_QuadAlg_sgn_sq
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_WeilReal_QuadAlg_onb_facts
import Theorems.hex_3d.hex_c1.Thm_P2M_GlobalTheory_WeilReal_QuadAlg_lie_entry__d0f9be41e208
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_WeilReal_QuadAlg_aK_apply
import Theorems.hex_b9.hex_d2.Thm_GlobalTheory_WeilReal_QuadAlg_aK_conj
import Theorems.hex_16.hex_e1.Thm_GlobalTheory_WeilReal_QuadAlg_mCoef_eq
import Theorems.hex_f6.hex_cd.Thm_GlobalTheory_WeilReal_QuadAlg_nCoef_eq
import Theorems.hex_99.hex_ef.Thm_GlobalTheory_WeilReal_QuadAlg_eV_inj
import Theorems.hex_40.hex_35.Thm_GlobalTheory_WeilReal_QuadAlg_fockT_apply
import Theorems.hex_9f.hex_52.Thm_GlobalTheory_WeilReal_QuadAlg_fockS_apply
import Theorems.hex_e3.hex_c3.Thm_GlobalTheory_WeilReal_QuadAlg_sum_aK
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {m n : ℕ}
variable {D : D7} (τ : D.what₂.Tau) {sS BS XS GS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT GT : Matrix (Fin m) (Fin m) ℂ}
  (pS pT : ℕ)
namespace GlobalTheory.WeilReal.QuadAlg
theorem _root_.solution (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT) (hX : XSᴴ * GS + GS * XS = 0)
    (hY : XTᴴ * GT + GT * XT = 0) (P : MvPolynomial (FVar D m n) ℂ) :
    fockS τ (sgB pS) (sgB pT) ((BS⁻¹ * XS * BS).map (starRingEnd ℂ)) P + fockT τ (sgB pS) (sgB pT) (BT⁻¹ * XT * BT) P =
      quadOp τ sS BS XS sT BT XT pS pT P + halfTrJ sS BS XS sT BT XT pS pT • P := by
  classical
  obtain ⟨uS, nS, cS⟩ := onb_facts hS
  obtain ⟨uT, nT, cT⟩ := onb_facts hT
  set Xf := BS⁻¹ * XS * BS with hXf
  set Yf := BT⁻¹ * XT * BT with hYf
  have lX : ∀ a b, conj (Xf a b) = -(sgn (sgB pS a) * sgn (sgB pS b)) * Xf b a := lie_entry' uS nS hX
  have lY : ∀ a b, conj (Yf a b) = -(sgn (sgB pT a) * sgn (sgB pT b)) * Yf b a := lie_entry' uT nT hY
  have hA := aK_conj lX lY
  have q1 : quadOp τ sS BS XS sT BT XT pS pT P = ∑ k, ∑ l, gT (eV τ) (pp pS pT) (aK Xf Yf) P k l := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mCoef_eq uS uT cS cT, nCoef_eq uS uT cS cT]
    rfl
  have q2 := sum_eq (eV τ) (eV_inj τ) (pp pS pT) (aK Xf Yf) hA P
  have q3 := sum_aK (C : ℂ →+* MvPolynomial (FVar D m n) ℂ) Xf Yf (tT τ pS pT P)
  have q4 : ∑ j, ∑ k, ∑ i, C (Xf.map (starRingEnd ℂ) j k * (sgn (sgB pS j) * sgn (sgB pS k))) * tT τ pS pT P (i, j) (i, k) =
      -∑ j, ∑ k, ∑ i, (C (Xf k j) : MvPolynomial (FVar D m n) ℂ) * tT τ pS pT P (i, j) (i, k) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have e : Xf.map (starRingEnd ℂ) j k * (sgn (sgB pS j) * sgn (sgB pS k)) = -Xf k j := by
      rw [Matrix.map_apply, lX j k]
      linear_combination (-(Xf k j) * sgn (sgB pS k) * sgn (sgB pS k)) * sgn_sq (sgB pS j) - Xf k j * sgn_sq (sgB pS k)
    rw [e, C_neg, neg_mul]
  have tr1 : (Xf.map (starRingEnd ℂ)).trace = -Xf.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, lX, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sgn_sq]
    ring
  have tr2 : ∑ k : Fin m × Fin n, aK Xf Yf k k = (n : ℂ) * Yf.trace - (m : ℂ) * Xf.trace := by
    simp only [Fintype.sum_prod_type, aK_apply, if_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]
  have sc : halfTrJ sS BS XS sT BT XT pS pT = (1 / 2 : ℂ) * ∑ k, aK Xf Yf k k - ∑ k, (if pp pS pT k then 0 else aK Xf Yf k k) := by
    rw [halfTrJ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mCoef_eq uS uT cS cT, mA, if_pos Iff.rfl, fc]
    by_cases h : pp pS pT k
    · simp only [if_pos h]
      ring
    · have e := hA k k
      rw [if_pos Iff.rfl] at e
      rw [if_neg h, if_neg h, e]
      ring
  have hR : ∑ k, (if pp pS pT k then 0 else C (aK Xf Yf k k) * P) =
      (∑ k, (if pp pS pT k then 0 else aK Xf Yf k k)) • P := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp
    · rw [C_mul']
  have hq : ∑ i, ∑ l, ∑ j, C (Yf i l) * tT τ pS pT P (i, j) (l, j) =
      quadOp τ sS BS XS sT BT XT pS pT P - (∑ k, (if pp pS pT k then 0 else aK Xf Yf k k)) • P +
        ∑ j, ∑ k, ∑ i, C (Xf k j) * tT τ pS pT P (i, j) (i, k) := by
    refine eq_add_of_sub_eq ?_
    rw [q1, ← hR, ← q2, ← q3]
    rfl
  rw [fockS_apply, fockT_apply, q4, sc, tr1, tr2, hq]
  module
end GlobalTheory.WeilReal.QuadAlg
