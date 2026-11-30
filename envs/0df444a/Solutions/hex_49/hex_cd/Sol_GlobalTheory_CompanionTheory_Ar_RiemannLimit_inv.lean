-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RiemannLimit.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:59.143724+00:00
-- url     : https://prove2.me/submissions/90a858a1-c32b-49ce-8b3f-4f92620578ee

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Theorems.hex_12.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_tendsto_inv_transpose
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.RiemannLimit
theorem _root_.solution : ∀ (n g : ℕ) (A : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ), ContinuousAt A 0 → (A 0).det ≠ 0 → ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, (A z).det ≠ 0 ∧ ∀ y : Fin g → ℂ, ∑ i, ‖y i‖ ^ 2 ≤ K * ∑ i, ‖((A z)ᵀ *ᵥ y) i‖ ^ 2 := by
  intro n g A hA h0
  set F0 := ((A 0)ᵀ)⁻¹ with hF0
  have hF : Tendsto (fun z => ((A z)ᵀ)⁻¹) (𝓝 0) (𝓝 F0) := tendsto_inv_transpose hA.tendsto h0
  set M : ℝ := ∑ i, ∑ j, ‖F0 i j‖ + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hent : ∀ i j, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ‖(((A z)ᵀ)⁻¹ : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ M := by
    intro i j
    have hc : Continuous (fun N : Matrix (Fin g) (Fin g) ℂ => ‖N i j‖) :=
      (continuous_id.matrix_elem i j).norm
    have h1 : ‖F0 i j‖ < M := by
      have h2 : ‖F0 i j‖ ≤ ∑ j, ‖F0 i j‖ :=
        Finset.single_le_sum (f := fun j => ‖F0 i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h3 : ∑ j, ‖F0 i j‖ ≤ ∑ i, ∑ j, ‖F0 i j‖ :=
        Finset.single_le_sum (f := fun i => ∑ j, ‖F0 i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [hMdef]; linarith
    exact (((hc.tendsto F0).comp hF).eventually (gt_mem_nhds h1)).mono fun _ h => h.le
  have hdet : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (A z).det ≠ 0 := by
    have hc : Continuous (fun N : Matrix (Fin g) (Fin g) ℂ => N.det) := continuous_id.matrix_det
    exact ((hc.tendsto _).comp hA.tendsto).eventually (isOpen_ne.mem_nhds h0)
  have hall := hdet.and (eventually_all.2 fun i => eventually_all.2 fun j => hent i j)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨ε, (g : ℝ) * ((g : ℝ) * M ^ 2), hε, by positivity, fun z hz => ⟨(hball z hz).1, fun y => ?_⟩⟩
  obtain ⟨hd, hb⟩ := hball z hz
  set v := (A z)ᵀ *ᵥ y with hv
  have hy : y = ((A z)ᵀ)⁻¹ *ᵥ v := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit (by rwa [det_transpose])),
      Matrix.one_mulVec]
  have hi : ∀ i, ‖y i‖ ^ 2 ≤ (g : ℝ) * M ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    intro i
    have h1 : ‖y i‖ ≤ ∑ j, M * ‖v j‖ := by
      rw [hy]
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)
    have h2 : (∑ j, M * ‖v j‖) ^ 2 ≤ (Finset.univ : Finset (Fin g)).card * ∑ j, (M * ‖v j‖) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ‖y i‖ ^ 2 ≤ (∑ j, M * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h3.trans (h2.trans (le_of_eq ?_))
    simp only [Finset.card_univ, Fintype.card_fin, mul_pow, ← Finset.mul_sum]
    ring
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin g, (g : ℝ) * M ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hi i
    _ = (g : ℝ) * ((g : ℝ) * M ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end GlobalTheory.CompanionTheory.Ar.RiemannLimit
