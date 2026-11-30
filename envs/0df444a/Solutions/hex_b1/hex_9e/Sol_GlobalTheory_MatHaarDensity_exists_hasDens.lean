-- Prove2me | solution 1 for GlobalTheory.MatHaarDensity.exists_hasDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:15.464148+00:00
-- url     : https://prove2.me/submissions/c867bea0-c899-4cec-8847-195bf067af16

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Theorems.hex_8f.hex_31.Thm_GlobalTheory_MatHaarDensity_density_of_chart
import Theorems.hex_96.hex_a2.Thm_GlobalTheory_MatHaarDensity_continuous_expL
import Theorems.hex_6d.hex_70.Thm_GlobalTheory_MatHaarDensity_isOpen_near_one
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_MatHaarDensity_sandwich
import Theorems.hex_a1.hex_b4.Thm_GlobalTheory_MatHaarDensity_exists_injOn
import Theorems.hex_44.hex_f2.Thm_Formalism_FourierDecayAlt_P_B2x3_sandwich
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_MatHaar_haar_unique_locFinite_openPos
import Theorems.hex_31.hex_e6.Thm_GlobalTheory_T_closed_matrix_subgroup_theorem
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich
variable {m : ℕ}
namespace GlobalTheory.MatHaarDensity
theorem _root_.solution : ∀ (m : ℕ) (S : Set (Matrix (Fin m) (Fin m) ℂ)) (μ : Measure (PI.MtM m)),
    PI.IsMatGroup S → PI.IsHaarOnM S μ →
    ∃ c : ℝ, 0 < c ∧ HasDens S μ (ENNReal.ofReal c) ∧ ∀ c', HasDens S μ c' → c' = ENNReal.ofReal c := by
  intro m S μ hS hμ
  obtain ⟨hlie, hsurj⟩ := GlobalTheory.T.closed_matrix_subgroup_theorem m S hS
  obtain ⟨-, hcpt, hop⟩ := GlobalTheory.MatHaar.haar_unique_locFinite_openPos m S μ hS hμ
  have hmem : ∀ X, expL S X ∈ S := fun X => by simpa [expL] using hlie X 1
  have hsurj' : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ S, (∀ i j, ‖(g - 1) i j‖ < δ) →
      ∃ X : lieE S, ‖X‖ < ρ ∧ expL S X = g := by
    intro ρ hρ
    obtain ⟨δ, hδ, h⟩ := hsurj ρ hρ
    refine ⟨δ, hδ, fun g hg hg' => ?_⟩
    obtain ⟨X, hX, e⟩ := h g hg hg'
    exact ⟨X, mem_ball_zero_iff.1 hX, e⟩
  obtain ⟨δ, hδ, hi⟩ := exists_injOn S
  let φ : lieE S → PI.MtM m := fun X => Matrix.of.symm (expL S X)
  have hc : Continuous φ := continuous_expL S
  obtain ⟨c, h0, ht, hlim⟩ := density_of_chart (lieE S) (PI.MtM m) volume μ δ φ hδ hc hi
    (by
      refine lt_of_le_of_lt (measure_mono (Set.image_mono Metric.ball_subset_closedBall))
        (hcpt _ ((isCompact_closedBall (0 : lieE S) δ).image hc) ?_)
      rintro _ ⟨X, -, rfl⟩
      exact hmem X)
    (by
      intro r hr h
      obtain ⟨η, hη, H⟩ := hsurj r hr
      have hp := hop {g | ∀ i j, ‖(Matrix.of g - 1) i j‖ < η} (isOpen_near_one η)
        ⟨Matrix.of.symm 1, by intro i j; simpa using hη, hS.2.1⟩
      refine hp.ne' (measure_mono_null (fun g hg => ?_) (measure_union_null h hμ.2.2.1))
      by_cases hgS : Matrix.of g ∈ S
      · exact Or.inl (H _ hgS hg)
      · exact Or.inr hgS)
    (by
      intro ε e0 e1
      obtain ⟨η, hη, H⟩ := sandwich S hS hmem hsurj' ε e0 e1
      refine ⟨η, hη, fun X hX => ?_⟩
      obtain ⟨hiS, hi1⟩ := hS.2.2.2 _ (hmem X)
      have hi2 : (expL S X)⁻¹ * expL S X = 1 := mul_eq_one_comm.1 hi1
      have hτ : Continuous (PI.lmulQ (expL S X)⁻¹) :=
        (continuous_const.matrix_mul continuous_id :
          Continuous fun g : Matrix (Fin m) (Fin m) ℂ => (expL S X)⁻¹ * g)
      refine ⟨PI.lmulQ (expL S X)⁻¹, hτ.measurable, hμ.2.2.2 _ hiS, ?_⟩
      filter_upwards [H X hX] with r hr
      constructor
      · rintro _ ⟨Y, hY, rfl⟩
        obtain ⟨Z, hZ, e⟩ := hr.1 Y (mem_ball_iff_norm.1 hY)
        refine ⟨Z, mem_ball_zero_iff.2 hZ, ?_⟩
        change expL S Z = (expL S X)⁻¹ * expL S Y
        rw [e, ← Matrix.mul_assoc, hi2, Matrix.one_mul]
      · rintro g ⟨Z, hZ, e⟩
        obtain ⟨Y, hY, e'⟩ := hr.2 Z (mem_ball_zero_iff.1 hZ)
        refine ⟨Y, mem_ball_iff_norm.2 hY, ?_⟩
        change expL S Z = (expL S X)⁻¹ * Matrix.of g at e
        change expL S Y = Matrix.of g
        rw [e', e, ← Matrix.mul_assoc, hi1, Matrix.one_mul])
  refine ⟨c.toReal, ENNReal.toReal_pos h0 ht, ?_, fun c' hc' => ?_⟩
  · rw [ENNReal.ofReal_toReal ht]
    exact hlim
  · rw [ENNReal.ofReal_toReal ht]
    exact tendsto_nhds_unique hc' hlim
end GlobalTheory.MatHaarDensity
