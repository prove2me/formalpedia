-- Prove2me | solution 1 for GlobalTheory.IsotropicPartner.exists_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:50.907739+00:00
-- url     : https://prove2.me/submissions/96c5dabb-6f97-45cb-80b9-629ce15d2ae3

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasis
import Theorems.hex_59.hex_8d.Thm_GlobalTheory_IsotropicPartner_hf_symm
import Theorems.hex_d0.hex_0c.Thm_GlobalTheory_IsotropicPartner_hf_sub
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.IsotropicPartner
open scoped ComplexOrder
namespace GlobalTheory.IsotropicPartner
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) (e : Fin n → ℂ) (he : e ≠ 0)
    (hiso : star e ⬝ᵥ (Jm ε *ᵥ e) = 0) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) (c : ℂ), IsUnit P ∧ p ≠ q ∧
      P *ᵥ Pi.single p 1 = e ∧ P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ e) ∧
      ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
        (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0 := by
  set d : Fin n → ℂ := fun a => if ε a then 1 else -1 with hd_def
  have hJ : Jm ε = diagonal d := rfl
  have hd : ∀ i, star (d i) = d i := by intro i; simp only [d]; split_ifs <;> simp
  have hd2 : ∀ i, d i * d i = 1 := by intro i; simp only [d]; split_ifs <;> norm_num
  set s : ℂ := ∑ i, star (e i) * e i with hs_def
  have hs : s ≠ 0 := by
    have := (dotProduct_star_self_eq_zero (v := e)).not.mpr he
    exact fun h0 => this h0
  set c : ℂ := s⁻¹ with hc_def
  set e' : Fin n → ℂ := fun i => c * (d i * e i) with he'_def
  have hee : hf d e e = 0 := by
    simpa [hJ, hf, dotProduct, mulVec_diagonal, mul_assoc] using hiso
  have hee' : hf d e e' = 1 := by
    have : hf d e e' = c * s := by
      simp only [hf, e', s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (c * star (e i) * e i) * hd2 i
    rw [this, hc_def, inv_mul_cancel₀ hs]
  have he'e' : hf d e' e' = 0 := by
    have : hf d e' e' = star c * c * hf d e e := by
      simp only [hf, e', Finset.mul_sum, star_mul', hd]
      exact Finset.sum_congr rfl fun i _ => by
        linear_combination (star c * c * star (e i) * d i * e i) * hd2 i
    rw [this, hee, mul_zero]
  have he'e : hf d e' e = 1 := by rw [hf_symm d hd, hee', star_one]
  obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra h; push_neg at h; exact he (funext h)
  set f : Fin n → ℂ := fun i => e' i - (e' p / e p) * e i with hf_def
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by
    by_contra h; push_neg at h
    have : hf d e e' = (e' p / e p) * hf d e e := by
      simp only [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h i; simp only [f] at this
      linear_combination (star (e i) * d i) * this
    rw [hee', hee, mul_zero] at this; exact one_ne_zero this
  have hpq : p ≠ q := by
    rintro rfl; apply hq; simp only [f]; field_simp; ring
  let pr : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => y i - hf d e' y * e i - hf d e y * e' i
  have hpre : ∀ y, hf d e (pr y) = 0 := by
    intro y; simp only [pr]; rw [hf_sub, hee, hee']; ring
  have hpre' : ∀ y, hf d e' (pr y) = 0 := by
    intro y; simp only [pr]; rw [hf_sub, he'e, he'e']; ring
  have hpre_l : ∀ y, hf d (pr y) e = 0 := by intro y; rw [hf_symm d hd, hpre, star_zero]
  have hpre'_l : ∀ y, hf d (pr y) e' = 0 := by intro y; rw [hf_symm d hd, hpre', star_zero]
  let col : Fin n → Fin n → ℂ := fun j => if j = p then e else if j = q then e' else pr (Pi.single j 1)
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => col j i
  have hPcol : ∀ j, P *ᵥ Pi.single j 1 = col j := by
    intro j; ext i; simp [P, mulVec_single_one]
  have hgram : ∀ a b, (Pᴴ * Jm ε * P) a b = hf d (col a) (col b) := by
    intro a b
    rw [hJ, Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    simp [hf, P, Matrix.conjTranspose_apply]
  have hcolp : col p = e := by simp [col]
  have hcolq : col q = e' := by simp [col, hpq.symm]
  have hcolr : ∀ r, r ≠ p → r ≠ q → col r = pr (Pi.single r 1) := by
    intro r h1 h2; simp [col, h1, h2]
  have hGram : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      hf d (col a) (col b) = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0 := by
    intro a b hab
    rcases eq_or_ne a p with rfl | hap
    · rcases eq_or_ne b a with rfl | hba
      · simp [hcolp, hee, hpq]
      rcases eq_or_ne b q with rfl | hbq
      · simp [hcolp, hcolq, hee']
      · simp [hcolp, hcolr b hba hbq, hpre, hba, hbq]
    rcases eq_or_ne a q with rfl | haq
    · rcases eq_or_ne b p with rfl | hbp
      · simp [hcolp, hcolq, he'e]
      rcases eq_or_ne b a with rfl | hbq
      · simp [hcolq, he'e', hap]
      · simp [hcolq, hcolr b hbp hbq, hpre', hbp, hbq]
    · rcases hab with h | h | rfl | rfl
      · exact absurd h hap
      · exact absurd h haq
      · simp [hcolp, hcolr a hap haq, hpre_l, hap, haq]
      · simp [hcolq, hcolr a hap haq, hpre'_l, hap, haq]
  have key : ∀ x v, hf d x (P *ᵥ v) = ∑ j, v j * hf d x (col j) := by
    intro x v
    simp only [hf, mulVec, dotProduct, P, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hecol : ∀ j, hf d e (col j) = if j = q then 1 else 0 := by
    intro j
    rcases eq_or_ne j p with rfl | hjp
    · simp [hcolp, hee, hpq]
    rcases eq_or_ne j q with rfl | hjq
    · simp [hcolq, hee']
    · simp [hcolr j hjp hjq, hpre, hjq]
  have he'col : ∀ j, hf d e' (col j) = if j = p then 1 else 0 := by
    intro j
    rcases eq_or_ne j p with rfl | hjp
    · simp [hcolp, he'e]
    rcases eq_or_ne j q with rfl | hjq
    · simp [hcolq, he'e', hjp]
    · simp [hcolr j hjp hjq, hpre', hjp]
  have hsingle : ∀ x j, hf d x (Pi.single j 1) = star (x j) * d j := by
    intro x j; simp [hf, Pi.single_apply]
  have h0 : ∀ x, hf d x 0 = 0 := by intro x; simp [hf]
  have hker : ∀ v, P *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hvq : v q = 0 := by
      have := key e v
      rw [hv, h0] at this
      simp only [hecol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact this.symm
    have hvp : v p = 0 := by
      have := key e' v
      rw [hv, h0] at this
      simp only [he'col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact this.symm
    have hPv : P *ᵥ v = pr v := by
      ext i
      have hterm : ∀ j, col j i * v j = pr (Pi.single j 1) i * v j := by
        intro j
        rcases eq_or_ne j p with rfl | hjp
        · simp [hvp]
        rcases eq_or_ne j q with rfl | hjq
        · simp [hvq]
        rw [hcolr j hjp hjq]
      simp only [mulVec, dotProduct, P, of_apply]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp only [pr, hsingle]
      have h1 : ∑ j, (Pi.single j (1:ℂ) : Fin n → ℂ) i * v j = v i := by simp [Pi.single_apply]
      simp only [sub_mul, Finset.sum_sub_distrib, h1]
      rw [sub_sub, sub_sub]
      congr 1
      simp only [hf, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hPv] at hv
    have hvi : ∀ i, v i = hf d e' v * e i + hf d e v * e' i := by
      intro i; have := congrFun hv i; simp only [pr, Pi.zero_apply] at this
      linear_combination this
    have hp0 : hf d e' v * e p + hf d e v * e' p = 0 := by rw [← hvi p, hvp]
    have hq0 : hf d e' v * e q + hf d e v * e' q = 0 := by rw [← hvi q, hvq]
    have hβ : hf d e v = 0 := by
      have : hf d e v * f q = 0 := by
        simp only [f]; field_simp; linear_combination e p * hq0 - e q * hp0
      exact (mul_eq_zero.mp this).resolve_right hq
    have hα : hf d e' v = 0 := by
      rw [hβ, zero_mul, add_zero] at hp0; exact (mul_eq_zero.mp hp0).resolve_right hp
    ext i; rw [hvi, hα, hβ]; simp
  have hunit : IsUnit P := by
    refine (Matrix.mulVec_injective_iff_isUnit).mp fun v w h => ?_
    have := hker (v - w) (by rw [Matrix.mulVec_sub, h, sub_self])
    exact sub_eq_zero.mp this
  refine ⟨P, p, q, c, hunit, hpq, by rw [hPcol, hcolp], ?_, fun a b hab => by rw [hgram]; exact hGram a b hab⟩
  rw [hPcol, hcolq]; ext i; simp [e', hJ, mulVec_diagonal]
end GlobalTheory.IsotropicPartner
