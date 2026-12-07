-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.gy_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:26.495976+00:00
-- url     : https://prove2.me/submissions/f5633253-456f-4b28-bce8-b8cf3f652fd4

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
import Theorems.hex_64.hex_78.Thm_GlobalTheory_CompanionTheory_PerUThreeC_row_bound
import Theorems.hex_66.hex_f2.Thm_GlobalTheory_CompanionTheory_PerUThreeC_slice_decay
import Theorems.hex_d4.hex_11.Thm_GlobalTheory_CompanionTheory_PerUThreeC_x_lower
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_nonneg
import Theorems.hex_ab.hex_21.Thm_GlobalTheory_CompanionTheory_SchwartzSlice_slices_schwartz
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
namespace GlobalTheory.CompanionTheory.PerUThreeC
theorem _root_.solution (Ψ : Sw) {h : M22} {M : Matrix (Fin 2) (Fin 2) ℂ} (hh : (Matrix.of h).det ≠ 0)
    (hM : M.det ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 2 → ℂ) (t : ℂ), t ≠ 0 →
      ‖Gy Ψ h M x t‖ ≤ C * ((1 + ‖x‖) ^ (-(5 : ℝ)) * dd t ^ 2) := by
  obtain ⟨C1, N, hC1, hR⟩ := row_bound M hM
  obtain ⟨C2, hC2, hS⟩ := slice_decay Ψ N 5
  obtain ⟨c, hc, hX⟩ := x_lower h hh
  refine ⟨C1 * (C2 * c ^ 5), by positivity, fun x t ht => ?_⟩
  set X : M23 := Matrix.of.symm (Matrix.of h * blk x) with hXd
  obtain ⟨f, hf⟩ := GlobalTheory.CompanionTheory.SchwartzSlice.slices_schwartz Ψ X
  have hG : Gy Ψ h M x t = ∫ y : ℂ, f (Matrix.vecMul ![t, t * y] M) * psiC (-y) := by
    rw [Gy, hf]
    rfl
  have h1 := hS X f hf
  have h2 := hX x
  rw [← hXd] at h2
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  have e5 : (1 + ‖x‖) ^ (-(5 : ℝ)) = ((1 + ‖x‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have h3 : (1 + ‖x‖) ^ 5 ≤ c ^ 5 * (1 + ‖X‖) ^ 5 := by
    rw [← mul_pow]
    gcongr
  have hP := Unif.pS_nonneg N f
  have h4 : pS N f ≤ C2 * c ^ 5 * ((1 + ‖x‖) ^ 5)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc pS N f * (1 + ‖x‖) ^ 5 ≤ pS N f * (c ^ 5 * (1 + ‖X‖) ^ 5) :=
          mul_le_mul_of_nonneg_left h3 hP
      _ = c ^ 5 * ((1 + ‖X‖) ^ 5 * pS N f) := by ring
      _ ≤ c ^ 5 * C2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  rw [hG, e5]
  refine (hR f t ht).trans ?_
  have hd : 0 ≤ dd t ^ 2 := by positivity
  calc C1 * pS N f * dd t ^ 2 ≤ C1 * (C2 * c ^ 5 * ((1 + ‖x‖) ^ 5)⁻¹) * dd t ^ 2 := by gcongr
    _ = _ := by ring
end GlobalTheory.CompanionTheory.PerUThreeC
