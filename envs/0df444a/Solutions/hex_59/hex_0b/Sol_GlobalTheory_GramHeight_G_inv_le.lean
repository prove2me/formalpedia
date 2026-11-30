-- Prove2me | solution 1 for GlobalTheory.GramHeight.G_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:30.204136+00:00
-- url     : https://prove2.me/submissions/0072304c-61c1-4c75-a60d-2ac2d24f001e

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_b6.hex_ac.Thm_GlobalTheory_GramHeight_max_mul_le
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_GramHeight_prod_subset_le
import Theorems.hex_42.hex_6b.Thm_GlobalTheory_GramHeight_one_le_PP
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_GramHeight_PP_inv_le
import Theorems.hex_e1.hex_8f.Thm_GlobalTheory_GramHeight_lead_integral
import Theorems.hex_15.hex_05.Thm_GlobalTheory_GramHeight_frameExp_le
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_GramHeight_frameExp_succ
import Theorems.hex_f7.hex_96.Thm_GlobalTheory_GramHeight_absDl_eq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_68.hex_54.Thm_GlobalTheory_LoopC_CovTerm_frameExp_le
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_LoopV_Cong_AllInt_mul
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_RealPlaces_one_le_rdE
import Theorems.hex_fa.hex_49.Thm_GlobalTheory_SA_IsComp_sub
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution (Z : GramM D) (h : ∀ a b, IsIntegral ℤ (Z a b)) (hr : 1 ≤ D.R.rS) {T T' : ℕ} (hT : 1 ≤ T)
    (hT' : 1 ≤ T') {Y : ℝ} (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ Y) :
    ∏ τ, max 1 (Gz D T T' Z τ)⁻¹ ≤ (Y ^ 2 * (2 * T * T')) ^ D.R.f * QQ D Z ^ 2 := by
  have hrd : 1 ≤ D.host.rdE := GlobalTheory.RealPlaces.one_le_rdE D
  have hcard : Fintype.card D.what₂.Tau = D.R.f := (GlobalTheory.real_places_facts D).1
  have hstar : ∀ τ (a : D.host.E), embS D τ (star a) = starRingEnd ℂ (embS D τ a) :=
    (GlobalTheory.real_places_facts D).2.2.2.2.2.1
  have hint : ∀ l, IsIntegral ℤ (leadMinorE Z l) := fun l => lead_integral D Z h l
  have hstarint : ∀ x : D.host.E, IsIntegral ℤ x → IsIntegral ℤ (star x) :=
    fun x hx => hx.map (starRingEnd D.host.E).toIntAlgHom
  have hnat : ∀ k : ℕ, IsIntegral ℤ (k : D.host.E) :=
    fun k => (integralClosure ℤ D.host.E).natCast_mem k
  have hGint : IsIntegral ℤ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS))) :=
    IsIntegral.sub (IsIntegral.mul (hint _) (hstarint _ (hint _)))
      (IsIntegral.mul (IsIntegral.mul (hnat T) (hnat T')) (IsIntegral.mul (hint _) (hstarint _ (hint _))))
  have hτG : ∀ τ, ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖ = |(‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2)| := by
    intro τ
    have : embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS))) = (((‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2) : ℝ) : ℂ) := by
      simp only [map_sub, map_mul, map_natCast, hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      try ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hρY : D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS) ≤ Y := by
    refine le_trans (pow_le_pow_right₀ hrd ?_) hY
    have := frameExp_le D.R.rS D.R.rS (by omega)
    omega
  have hρ1 : 1 ≤ D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS) := one_le_pow₀ hrd
  have key : ∀ τ, max 1 (Gz D T T' Z τ)⁻¹ ≤ Y ^ 2 * max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖⁻¹ := by
    intro τ
    have hGz : Gz D T T' Z τ = (‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2) * ((D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS)) ^ 2)⁻¹ := by
      simp only [Gz, absDl_eq, frameExp_succ]
      ring
    rw [hGz, hτG τ]
    have hρ0 : 0 < D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS) := by linarith
    calc max 1 ((‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2) * ((D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS)) ^ 2)⁻¹)⁻¹ ≤ max 1 ((D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS)) ^ 2 * |(‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2)|⁻¹) := by
          apply max_le_max le_rfl
          rw [mul_inv, inv_inv, mul_comm]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_inv _).le) (by positivity)
      _ ≤ (D.host.rdE ^ (2 * frameExp D.R.rS D.R.rS)) ^ 2 * max 1 |(‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2)|⁻¹ := max_mul_le (one_le_pow₀ hρ1)
      _ ≤ Y ^ 2 * max 1 |(‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 - (T : ℝ) * (T' : ℝ) * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2)|⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0.le hρY 2) (le_trans zero_le_one (le_max_left _ _))
  have hsub : PP D (leadMinorE Z (D.R.rS + 1)) * PP D (leadMinorE Z D.R.rS) ≤ QQ D Z := by
    have := prod_subset_le (s := {D.R.rS + 1, D.R.rS}) (t := Finset.Icc 1 (D.R.rS + 1))
      (by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl; simp only [Finset.mem_Icc]; omega)
      (fun l => PP D (leadMinorE Z l)) (fun l => one_le_PP D _)
    rw [Finset.prod_pair (by omega)] at this
    exact this
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1' : (1 : ℝ) ≤ T' := by exact_mod_cast hT'
  have hTT : (1 : ℝ) ≤ (T : ℝ) * T' := one_le_mul_of_one_le_of_one_le hT1 hT1'
  have hPPG : PP D (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS))) ≤ (2 * T * T') ^ D.R.f * QQ D Z ^ 2 := by
    have hτ : ∀ τ, max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖ ≤
        (2 * T * T') * ((max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 * (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2) := by
      intro τ
      rw [hτG τ]
      have a1 := le_max_left 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖
      have a2 := le_max_right 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖
      have b1 := le_max_left 1 ‖embS D τ (leadMinorE Z D.R.rS)‖
      have b2 := le_max_right 1 ‖embS D τ (leadMinorE Z D.R.rS)‖
      have n1 := norm_nonneg (embS D τ (leadMinorE Z (D.R.rS + 1)))
      have n0 := norm_nonneg (embS D τ (leadMinorE Z D.R.rS))
      have hx2 : ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ ^ 2 ≤ (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 := pow_le_pow_left₀ n1 a2 2
      have hy2 : ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2 ≤ (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 := pow_le_pow_left₀ n0 b2 2
      have hx1 : 1 ≤ (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 := one_le_pow₀ a1
      have hy1 : 1 ≤ (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 := one_le_pow₀ b1
      have hP1 : 1 ≤ (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 * (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hx1 hy1
      have hxP : (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 ≤ (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 * (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hy1
      have hyP : (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 ≤ (max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 * (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2 :=
        le_mul_of_one_le_left (by positivity) hx1
      have hTP := mul_le_mul_of_nonneg_left (hy2.trans hyP) (by positivity : (0:ℝ) ≤ (T : ℝ) * T')
      have hTP' := mul_le_mul_of_nonneg_left hP1 (by positivity : (0:ℝ) ≤ (T : ℝ) * T')
      have hn0' : 0 ≤ (T : ℝ) * T' * ‖embS D τ (leadMinorE Z D.R.rS)‖ ^ 2 := by positivity
      refine max_le (by nlinarith) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    calc PP D (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS))) = ∏ τ, max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖ := rfl
      _ ≤ ∏ τ, ((2 * T * T') * ((max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖) ^ 2 * (max 1 ‖embS D τ (leadMinorE Z D.R.rS)‖) ^ 2)) :=
          Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => hτ τ)
      _ = (2 * T * T') ^ D.R.f * ((PP D (leadMinorE Z (D.R.rS + 1)) * PP D (leadMinorE Z D.R.rS)) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, Finset.prod_mul_distrib,
            Finset.prod_pow, Finset.prod_pow]
          simp only [PP]
          ring
      _ ≤ (2 * T * T') ^ D.R.f * QQ D Z ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (le_trans zero_le_one (one_le_PP D _)) (le_trans zero_le_one (one_le_PP D _))) hsub 2)
            (by positivity)
  calc ∏ τ, max 1 (Gz D T T' Z τ)⁻¹ ≤ ∏ τ, (Y ^ 2 * max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖⁻¹) :=
        Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => key τ)
    _ = (Y ^ 2) ^ D.R.f * ∏ τ, max 1 ‖embS D τ (leadMinorE Z (D.R.rS + 1) * star (leadMinorE Z (D.R.rS + 1)) - ((T : D.host.E) * (T' : D.host.E)) * (leadMinorE Z D.R.rS * star (leadMinorE Z D.R.rS)))‖⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
    _ ≤ (Y ^ 2) ^ D.R.f * ((2 * T * T') ^ D.R.f * QQ D Z ^ 2) :=
        mul_le_mul_of_nonneg_left ((PP_inv_le D hGint).trans hPPG) (by positivity)
    _ = (Y ^ 2 * (2 * T * T')) ^ D.R.f * QQ D Z ^ 2 := by rw [mul_pow]; ring
end GlobalTheory.GramHeight
