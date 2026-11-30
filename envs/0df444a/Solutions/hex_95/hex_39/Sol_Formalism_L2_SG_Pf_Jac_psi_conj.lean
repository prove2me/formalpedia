-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.psi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:51:59.697998+00:00
-- url     : https://prove2.me/submissions/be1a726a-762f-4928-912b-44b8a970868b

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_4e.hex_54.Thm_Formalism_L2_SG_Pf_Jac_meas_PQinv
import Theorems.hex_f2.hex_d9.Thm_Formalism_L2_SG_Pf_Jac_unit_of_UH
import Theorems.hex_8f.hex_af.Thm_Formalism_L2_SG_Pf_Jac_conj_int
import Theorems.hex_b1.hex_b6.Thm_Formalism_L2_SG_Pf_Jac_mat_id
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_1b.hex_10.Thm_Formalism_FourierDecayAlt_P_bruhat_big_cell_factorization
import Theorems.hex_f3.hex_63.Thm_Formalism_FourierDecayAlt_P_unipotent_weyl_properties
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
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
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution {φ : Mt k r → ℝ≥0∞} (hφ : Measurable φ) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z') {H H' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hH : H ∈ UWset k r z) (hH' : H' ∈ UWset k r z') (c : Fin r → ℂ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    ∫⁻ n, ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 * (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) *
      (Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) =
    ∫⁻ n, ∫⁻ n', φ (fun i j => (H * Matrix.of n * bigCell k r c M * (H' * Matrix.of n')⁻¹) i j) ∂(N1 k r) ∂(N1 k r) := by
  have hd := unit_of_UH hH.1
  have hd' := unit_of_UH hH'.1
  have hc : bigCell k r c 1 * H = H * bigCell k r c 1 :=
    ((Formalism.FourierDecayAlt.P.unipotent_weyl_properties k r).2.2 c H ((Formalism.FourierDecayAlt.P.unipotent_weyl_properties k r).2.1 z hH)).symm
  have hbig : bigCell k r c M = bigCell k r c 1 * Formalism.FourierDecayAlt.B2.embWb k r M :=
    (Formalism.FourierDecayAlt.P.bruhat_big_cell_factorization k r c M).1
  have hG : Measurable fun n : Mt k r => ∫⁻ n', φ (fun i j => (Matrix.of n * bigCell k r c 1 *
      (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) * (Matrix.of n')⁻¹) i j) ∂(N1 k r) := by
    have : Measurable fun p : Mt k r × Mt k r => φ (fun i j => (Matrix.of p.1 * bigCell k r c 1 *
        (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) * (Matrix.of p.2)⁻¹) i j) :=
      hφ.comp (meas_PQinv (fun p : Mt k r × Mt k r => Matrix.of p.1 * bigCell k r c 1 *
        (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹)) (fun p => Matrix.of p.2) (by fun_prop) (by fun_prop))
    exact this.lintegral_prod_right'
  rw [conj_int hz hT hH hG]
  refine lintegral_congr fun n => ?_
  have hG' : Measurable fun n' : Mt k r => φ (fun i j => (Matrix.of (conjM H n) * bigCell k r c 1 *
      (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) * (Matrix.of n')⁻¹) i j) :=
    hφ.comp (meas_PQinv (fun _ : Mt k r => Matrix.of (conjM H n) * bigCell k r c 1 *
        (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹)) (fun n' => Matrix.of n') (by fun_prop) (by fun_prop))
  rw [conj_int hz' hT' hH' hG']
  refine lintegral_congr fun n' => ?_
  have e : Matrix.of (conjM H n) * bigCell k r c 1 * (H * Formalism.FourierDecayAlt.B2.embWb k r M * H'⁻¹) *
      (Matrix.of (conjM H' n'))⁻¹ = H * Matrix.of n * bigCell k r c M * (H' * Matrix.of n')⁻¹ := by
    rw [hbig]
    exact mat_id H H' (Matrix.of n) (Matrix.of n') (bigCell k r c 1) (Formalism.FourierDecayAlt.B2.embWb k r M) hd hd' hc
  simp only [e]
end Formalism.L2.SG.Pf.Jac
