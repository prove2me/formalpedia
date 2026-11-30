-- Prove2me | solution 1 for GlobalTheory.UnipUnimod.modulus_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:41:14.565504+00:00
-- url     : https://prove2.me/submissions/8b703657-90d3-4e2b-8913-434e10d7a36c

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Theorems.hex_6a.hex_83.Thm_GlobalTheory_UnipUnimod_Bd_mul
import Theorems.hex_a4.hex_1f.Thm_GlobalTheory_UnipUnimod_mem_closedBall_zero_iff_matrixEntriesBoundedBy
import Theorems.hex_91.hex_cd.Thm_GlobalTheory_UnipUnimod_bd_pow
import Theorems.hex_07.hex_99.Thm_GlobalTheory_UnipUnimod_finite_compact
import Theorems.hex_81.hex_5c.Thm_GlobalTheory_UnipUnimod_growth
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_UnipUnimod_rmul_rmul
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_UnipUnimod_rmul_one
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
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_SgInf_continuous_rmulM
import Theorems.hex_ac.hex_bb.Thm_GlobalTheory_SgInf_of_rmulM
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass Metric
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.UnipUnimod
variable {k r : ℕ}
namespace GlobalTheory.UnipUnimod
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ)
    {g h : Mat k r} (hgh : g * h = 1) {n : ℕ} (hh : (h - 1) ^ n = 0) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (e : μ.map (rmulM g) = c • μ) : c ≤ 1 := by
  obtain ⟨C, D, hC, hgr⟩ := growth hS hμ
  obtain ⟨B, hB, hpow⟩ := bd_pow hh
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, μ (closedBall 0 ρ) ≠ 0 := by
    by_contra! h0
    apply hμ.2.1
    rw [← Measure.measure_univ_eq_zero, ← iUnion_closedBall_nat (0 : Mt k r)]
    exact measure_iUnion_null h0
  have hv : 0 < (μ (closedBall 0 ρ)).toReal :=
    ENNReal.toReal_pos hρ (finite_compact hS hμ (isCompact_closedBall _ _)).ne
  have em : ∀ m : ℕ, μ.map (rmulM (g ^ m)) = c ^ m • μ := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, rmul_one]
    | succ m ih => rw [pow_succ, ← rmul_rmul, ih, Measure.map_smul, e, smul_smul, pow_succ]
  have hgm : ∀ m : ℕ, g ^ m * h ^ m = 1 := fun m => by
    have hcm : Commute g h := by
      unfold Commute SemiconjBy
      rw [hgh, mul_eq_one_comm.1 hgh]
    rw [← hcm.mul_pow, hgh, one_pow]
  set K : ℝ := ((2 * r + k + 1 : ℕ) : ℝ) * (ρ * B) + 1 with hK
  have hK0 : 0 ≤ ((2 * r + k + 1 : ℕ) : ℝ) * (ρ * B) := by positivity
  have key : ∀ m : ℕ, c.toReal ^ m * (μ (closedBall 0 ρ)).toReal ≤
      C * K ^ D * ((m : ℝ) + 1) ^ ((n + 1) * D) := by
    intro m
    have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h1 : (c ^ m • μ) (closedBall 0 ρ) ≤ μ (closedBall 0 (K * ((m : ℝ) + 1) ^ (n + 1))) := by
      rw [← em, Measure.map_apply (continuous_rmulM _).measurable measurableSet_closedBall]
      refine measure_mono fun x hx => ?_
      have h2 := ((mem_closedBall_zero_iff_matrixEntriesBoundedBy (Nat.cast_nonneg ρ)).1 hx).mul (hpow m)
      rw [of_rmulM, Matrix.mul_assoc, hgm, Matrix.mul_one] at h2
      refine (mem_closedBall_zero_iff_matrixEntriesBoundedBy (by positivity)).2 fun i j => (h2 i j).trans ?_
      rw [hK]
      nlinarith
    have h2 := (ENNReal.toReal_mono (finite_compact hS hμ (isCompact_closedBall _ _)).ne h1).trans
      (hgr _ (by rw [hK]; nlinarith))
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, mul_pow, ← pow_mul,
      ← mul_assoc] at h2
    exact h2
  by_contra! h1
  have h2 : 1 < c.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hc).2 h1
  have h3 := ((tendsto_pow_const_div_const_pow_of_one_lt ((n + 1) * D) h2).comp
    (Filter.tendsto_add_atTop_nat 1)).const_mul (C * K ^ D * c.toReal)
  rw [mul_zero] at h3
  obtain ⟨m, hm⟩ := (h3.eventually (gt_mem_nhds hv)).exists
  have h4 := key m
  have h5 : 0 < c.toReal ^ m := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hm
  have h6 : C * K ^ D * c.toReal * (((m : ℝ) + 1) ^ ((n + 1) * D) / c.toReal ^ (m + 1)) =
      C * K ^ D * ((m : ℝ) + 1) ^ ((n + 1) * D) / c.toReal ^ m := by
    field_simp
    ring
  rw [h6, div_lt_iff₀ h5] at hm
  linarith
end GlobalTheory.UnipUnimod
