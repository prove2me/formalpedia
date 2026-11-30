-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.lm_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:01:25.90816+00:00
-- url     : https://prove2.me/submissions/9a70953d-1d98-4b04-9eee-735107a606db

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_3e.hex_bd.Thm_Formalism_L2_SG_Pf_BH_Sw_longestWeylElementGL_conj_apply_rev
import Theorems.hex_2d.hex_42.Thm_Formalism_L2_SG_Pf_BH_Sw_mid_iff
import Theorems.hex_17.hex_66.Thm_Formalism_L2_SG_Pf_BH_Sw_dg_inj
import Theorems.hex_2a.hex_93.Thm_Formalism_L2_SG_Pf_BH_Sw_tD_apply
import Theorems.hex_67.hex_64.Thm_Formalism_L2_SG_Pf_BH_Sw_RL_sq
import Theorems.hex_08.hex_5c.Thm_Formalism_L2_SG_Pf_BH_Sw_tD_sq_sum
import Theorems.hex_e6.hex_f6.Thm_Formalism_L2_SG_Pf_BH_Sw_conj_sq_sum
import Theorems.hex_df.hex_62.Thm_Formalism_FourierDecayAlt_P_B2x2_mid_iff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_75.hex_9f.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mid_iff
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution {v : Mat k r × (Fin r → ℂ) × Mat k r × Mat k r} (hv : v ∈ Vs k r) :
    ‖RL (Lm k r v)‖ ^ 2 = ‖RL v.1‖ ^ 2 + 2 * ∑ a, ‖v.2.1 a‖ ^ 2 + ‖RL v.2.2.1‖ ^ 2 + ‖RL v.2.2.2‖ ^ 2 := by
  obtain ⟨h1, -, h3, h4⟩ : v.1 ∈ lieNS k r ∧ v.2.1 ∈ (⊤ : Submodule ℝ (Fin r → ℂ)) ∧ v.2.2.1 ∈ uWb k r ∧
      v.2.2.2 ∈ lieNS k r := by
    simp only [Vs, Submodule.mem_prod] at hv; exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  have f1 : Fil 1 v.1 := h1.1
  have f4 : Fil 1 v.2.2.2 := h4.1
  have hpt : ∀ i j, ‖(Lm k r v) i j‖ ^ 2 = ‖(w0B k r * v.1 * w0B k r) i j‖ ^ 2 + ‖tD k r v.2.1 i j‖ ^ 2 +
      ‖v.2.2.1 i j‖ ^ 2 + ‖v.2.2.2 i j‖ ^ 2 := by
    intro i j
    show ‖(w0B k r * v.1 * w0B k r + tD k r v.2.1 + v.2.2.1 - v.2.2.2) i j‖ ^ 2 = _
    simp only [Matrix.sub_apply, Matrix.add_apply, longestWeylElementGL_conj_apply_rev, tD_apply]
    have hi := dg_le (k := k) (r := r) i
    have hj := dg_le (k := k) (r := r) j
    rcases lt_trichotomy (dg k r i) (dg k r j) with h | h | h
    · have a0 : v.1 (tau k r i) (tau k r j) = 0 := f1 _ _ (by rw [dg_tau, dg_tau]; omega)
      have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      have c0 : v.2.2.1 i j = 0 := h3.2 i j (fun hm => by rw [mid_iff, mid_iff] at hm; omega)
      rw [a0, if_neg hne, c0]; simp
    · have a0 : v.1 (tau k r i) (tau k r j) = 0 := f1 _ _ (by rw [dg_tau, dg_tau]; omega)
      have d0 : v.2.2.2 i j = 0 := f4 _ _ (by omega)
      rw [a0, d0]
      by_cases hm : Mid k r i
      · by_cases hij : i = j
        · subst hij
          have h0 : dv k r v.2.1 i = 0 := by
            have hm2 : r ≤ i.val ∧ i.val ≤ r + k := hm
            unfold dv; rw [dif_neg (by omega), dif_pos hm2.2]
          rw [if_pos rfl, h0]; simp
        · rw [if_neg hij]; simp
      · have hij : i = j := dg_inj h hm
        subst hij
        have c0 : v.2.2.1 i i = 0 := h3.2 i i (fun h' => hm h'.1)
        rw [c0]; simp
    · have d0 : v.2.2.2 i j = 0 := f4 _ _ (by omega)
      have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      have c0 : v.2.2.1 i j = 0 := h3.2 i j (fun hm => by rw [mid_iff, mid_iff] at hm; omega)
      rw [d0, if_neg hne, c0]; simp
  rw [RL_sq, RL_sq, RL_sq, RL_sq]
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib]
  rw [conj_sq_sum, tD_sq_sum]
end Formalism.L2.SG.Pf.BH.Sw
