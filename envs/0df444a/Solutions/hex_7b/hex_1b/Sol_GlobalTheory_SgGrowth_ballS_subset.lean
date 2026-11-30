-- Prove2me | solution 1 for GlobalTheory.SgGrowth.ballS_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:28:49.260575+00:00
-- url     : https://prove2.me/submissions/984190db-c8b0-4dd2-ba97-d8fe13e9db72

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_SgGrowth_opn_add_le
import Theorems.hex_d8.hex_7d.Thm_GlobalTheory_SgGrowth_opn_sub_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_SgInf_opn_mul_le
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_SgInf_opn_one
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
attribute [local instance] isAddHaarMeasure_volume_Mt
namespace GlobalTheory.SgGrowth
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {R : ℝ} {F : Finset (Mat k r)}
    (hF : Pack S R F) (hmax : ∀ G, Pack S R G → G.card ≤ F.card) :
    ballS S R ⊆ ⋃ h ∈ F, lmulM h ⁻¹' ballS S 2 := by
  have N := GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r
  rintro x ⟨hxS, hxR⟩
  set s : Mat k r := Matrix.of x with hsdef
  have hsG := hS.1 hxS
  have hsu : IsUnit s.det := isUnit_det_of_mem_GG hsG
  have htS : s⁻¹ ∈ S := hS.2.2.2.2 s hxS
  have htR : opn s⁻¹ ≤ R := by rw [(N.1 s hsG).1]; exact hxR
  simp only [Set.mem_iUnion]
  by_cases ht : s⁻¹ ∈ F
  · refine ⟨s⁻¹, ht, ?_⟩
    show s⁻¹ * s ∈ S ∧ opn (s⁻¹ * s) ≤ 2
    rw [Matrix.nonsing_inv_mul _ hsu, opn_one]
    exact ⟨hS.2.2.1, by norm_num⟩
  · have hnot : ¬ Pack S R (insert s⁻¹ F) := by
      intro hG
      have := hmax _ hG
      rw [Finset.card_insert_of_notMem ht] at this
      omega
    have hex : ∃ h ∈ F, ¬ Disjoint (trU s⁻¹) (trU h) := by
      by_contra hcon
      push_neg at hcon
      apply hnot
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ⟨htS, htR⟩
        · exact hF.1 g hg
      · rw [Finset.coe_insert]
        exact hF.2.insert fun j hj _ => hcon j hj
    obtain ⟨h, hhF, hdis⟩ := hex
    obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.1 hdis
    have hhS := (hF.1 h hhF).1
    have hhu : IsUnit h.det := isUnit_det_of_mem_GG (hS.1 hhS)
    refine ⟨h, hhF, ?_⟩
    show h * s ∈ S ∧ opn (h * s) ≤ 2
    refine ⟨hS.2.2.2.1 h hhS s hxS, ?_⟩
    have hy1' : opn (Matrix.of y * s - 1) < 1 / 4 := by
      have : opn (Matrix.of y * s⁻¹⁻¹ - 1) < 1 / 4 := hy1
      rwa [Matrix.nonsing_inv_nonsing_inv _ hsu] at this
    have hy2' : opn (Matrix.of y * h⁻¹ - 1) < 1 / 4 := hy2
    set u : Mat k r := Matrix.of y * s with hudef
    set u' : Mat k r := Matrix.of y * h⁻¹ with hu'def
    have huv : u' * (h * s) = u := by
      rw [hu'def, hudef, Matrix.mul_assoc, ← Matrix.mul_assoc h⁻¹, Matrix.nonsing_inv_mul _ hhu,
        Matrix.one_mul]
    have hu : opn u ≤ 5 / 4 := by
      have := opn_add_le (u - 1) 1
      rw [sub_add_cancel, opn_one] at this; linarith
    have hv : h * s = u - (u' - 1) * (h * s) := by rw [sub_mul, one_mul, huv]; abel
    have h1 : opn (h * s) ≤ opn u + opn ((u' - 1) * (h * s)) :=
      calc opn (h * s) = opn (u - (u' - 1) * (h * s)) := congrArg opn hv
        _ ≤ _ := opn_sub_le _ _
    have h2 := opn_mul_le (u' - 1) (h * s)
    have h3 := opn_nonneg (h * s)
    nlinarith [mul_le_mul_of_nonneg_right hy2'.le h3]
end GlobalTheory.SgGrowth
