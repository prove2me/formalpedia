-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.s3dx1S_quot_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:42.279501+00:00
-- url     : https://prove2.me/submissions/944927ce-8a18-495f-9517-2c209a95e08a

import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Theorems.hex_e6.hex_b1.Thm_Formalism_FourierDecayAlt_P_s3dx1S_mulc
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_3f.hex_78.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_inv
import Theorems.hex_68.hex_b4.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_mul
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_74.hex_8e.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UH_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_56.hex_48.Thm_Formalism_MainNotions_BridgeCSB_isClosed_UH
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_85.hex_a0.Thm_PI_WUN_UH_det
import Theorems.hex_76.hex_24.Thm_PI_WUN_UH_inv
import Theorems.hex_fe.hex_61.Thm_PI_WUN_UH_mul
import Theorems.hex_cd.hex_d7.Thm_PI_WUN_continuous_of
import Theorems.hex_ce.hex_2d.Thm_PI_WUN_isClosed_UH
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
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μW μN μG νq : Measure (Mt k r)}
    (hG : PI.BesselPeriodGGP.IsHaarOn (UH (Hpk k r)) μG)
    (hq : PI.BesselPeriodGGP.IsQuotMeas μG (Formalism.FourierDecayAlt.ThreeDimData.muSof μW μN) νq)
    (hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r) :
    νq {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} ≠ 0 := by
  have hGsm : MeasurableSet {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} :=
    ((PI.WUN.isClosed_UH k r).preimage PI.WUN.continuous_of).measurableSet
  have hSnull : Formalism.FourierDecayAlt.ThreeDimData.muSof μW μN {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ = 0 := by
    unfold Formalism.FourierDecayAlt.ThreeDimData.muSof
    rw [Measure.map_apply s3dx1S_mulc.measurable hGsm.compl]
    exact ae_iff.1 (hae.mono fun p hp => PI.WUN.UH_mul hp.1.1 hp.2.1)
  intro h0
  have hnot : ∀ᵐ x ∂νq, x ∉ {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} := by
    rw [ae_iff]
    simp only [not_not]
    exact h0
  have hin : ∀ x ∉ {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)},
      (∫⁻ s, {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}.indicator 1
        (fun i j => (Matrix.of s * Matrix.of x) i j) ∂(Formalism.FourierDecayAlt.ThreeDimData.muSof μW μN)) = 0 := by
    intro x hx
    refine le_antisymm ?_ (zero_le)
    calc _ ≤ ∫⁻ s, {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ.indicator 1 s ∂(Formalism.FourierDecayAlt.ThreeDimData.muSof μW μN) := by
          refine lintegral_mono fun s => ?_
          by_cases hs : s ∈ {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}
          · have hsx : (fun i j => (Matrix.of s * Matrix.of x) i j : Mt k r) ∉
                {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} := by
              intro hsx
              apply hx
              have hs' : Matrix.of s ∈ UH (Hpk k r) := hs
              have hsx' : Matrix.of s * Matrix.of x ∈ UH (Hpk k r) := hsx
              have hu : IsUnit (Matrix.of s).det := PI.WUN.UH_det hs'
              have e : Matrix.of x = (Matrix.of s)⁻¹ * (Matrix.of s * Matrix.of x) := by
                rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
              show Matrix.of x ∈ UH (Hpk k r)
              rw [e]
              exact PI.WUN.UH_mul (PI.WUN.UH_inv hs') hsx'
            rw [Set.indicator_of_notMem hsx]
            exact zero_le
          · rw [Set.indicator_of_mem (show s ∈ {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ from hs)]
            exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
      _ = Formalism.FourierDecayAlt.ThreeDimData.muSof μW μN {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ :=
          lintegral_indicator_one hGsm.compl
      _ = 0 := hSnull
  have hI := hq ({x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}.indicator 1) (measurable_one.indicator hGsm)
  rw [lintegral_indicator_one hGsm, lintegral_congr_ae (hnot.mono fun x hx => hin x hx), lintegral_zero] at hI
  have hc : μG {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ = 0 := hG.2.2.1
  have hu := measure_univ_le_add_compl (μ := μG) {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}
  rw [hI, hc, add_zero, nonpos_iff_eq_zero, Measure.measure_univ_eq_zero] at hu
  exact hG.2.1 hu
end Formalism.FourierDecayAlt.P
