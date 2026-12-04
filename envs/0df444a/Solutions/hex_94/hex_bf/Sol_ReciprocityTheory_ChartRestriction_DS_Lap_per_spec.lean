-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.per_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:20.6151+00:00
-- url     : https://prove2.me/submissions/9f68c2a3-a1d1-4020-a152-0bfae6b1bf7e

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Theorems.hex_9f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_int_of_bound
import Theorems.hex_99.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_deriv_int
import Theorems.hex_ee.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_rd_bounds
import Theorems.hex_08.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_per_gap
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a0.Thm_Formalism_REAL_cpartMem
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open CurveContinuity
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : PerStatement := by
  intro k r ε u h z c Vp _ _ _ π μW μN P hP hB _ _ hgap
  have hb := per_gap hgap
  refine ⟨fun F C hFc hFb x hx ξ => int_of_bound hP hB hx ξ (aExp ε h) hb F hFc C hFb, ?_⟩
  intro F hF hW a b x hx ξ
  obtain ⟨C0, hC0⟩ := hW []
  obtain ⟨C1, hC1⟩ := hW [(a, b)]
  obtain ⟨C2, hC2⟩ := hW [(b, a)]
  have hC1' : ∀ g ∈ UJset ε, ‖Formalism.REAL.Eab ε a b F g‖ ≤ C1 * frob g ^ (1 - aExp ε h) := hC1
  have hC2' : ∀ g ∈ UJset ε, ‖Formalism.REAL.Eab ε b a F g‖ ≤ C2 * frob g ^ (1 - aExp ε h) := hC2
  have hC0' : ∀ g ∈ UJset ε, ‖F g‖ ≤ C0 * frob g ^ (1 - aExp ε h) := hC0
  have hcm := Formalism.REAL.cpartMem _ ε (Matrix.single a b 1)
  have hR : ∀ i : Fin 2, ∀ g ∈ UJset ε,
      ‖Formalism.REAL.Rd ((if i = 0 then Formalism.REAL.cpart1 else Formalism.REAL.cpart2) ε (Matrix.single a b 1)) F g‖ ≤
        ((C1 + C2) / 2) * frob g ^ (1 - aExp ε h) := by
    intro i g hg
    have hrb := rd_bounds ε a b F g
    have h1 := hC1' g hg
    have h2 := hC2' g hg
    have : (‖Formalism.REAL.Eab ε a b F g‖ + ‖Formalism.REAL.Eab ε b a F g‖) / 2 ≤ ((C1 + C2) / 2) * frob g ^ (1 - aExp ε h) := by
      linarith
    fin_cases i
    · exact hrb.1.trans this
    · exact hrb.2.trans this
  obtain ⟨hi1, hd1⟩ := deriv_int hP hB hx ξ (aExp ε h) hb F hF C0 hC0' _ hcm.1 _ (hR 0)
  obtain ⟨hi2, hd2⟩ := deriv_int hP hB hx ξ (aExp ε h) hb F hF C0 hC0' _ hcm.2.1 _ (hR 1)
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1
  have hΦ : ∀ (X : Mat k r) (t : ℝ),
      per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π F ξ (P⁻¹ * (P * x * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) * P) =
        ∫ p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r,
          F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) •
            chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN) := by
    intro X t
    unfold per sInt
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    congr 2
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.mul_nonsing_inv _ hd]
  show (∫ p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r,
      (Formalism.REAL.Rd (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) +
        Complex.I * Formalism.REAL.Rd (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) F
          (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN)) =
    deriv (fun t : ℝ => per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π F ξ
        (P⁻¹ * (P * x * P⁻¹ * NormedSpace.exp ((t : ℂ) • Formalism.REAL.cpart1 ε (Matrix.single a b 1))) * P)) 0 +
      Complex.I • deriv (fun t : ℝ => per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π F ξ
        (P⁻¹ * (P * x * P⁻¹ * NormedSpace.exp ((t : ℂ) • Formalism.REAL.cpart2 ε (Matrix.single a b 1))) * P)) 0
  simp only [hΦ]
  rw [hd1.deriv, hd2.deriv, ← integral_smul, ← integral_add hi1 ?hI2]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [add_smul, mul_smul]
  · exact hi2.smul Complex.I
end ReciprocityTheory.ChartRestriction.DS.Lap
