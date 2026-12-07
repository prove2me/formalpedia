-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.whittakerGL2_le_schwartz_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:11.250499+00:00
-- url     : https://prove2.me/submissions/dd64562e-5b17-40d3-abfe-48fc3c063817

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
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_nonneg
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int
import Theorems.hex_01.hex_ae.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_ph_tri_le
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_65.hex_31.Thm_GroundTheory_LocalField_Abstract_norm_norm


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
theorem _root_.solution (k : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ f : SchwartzMap (Fin 2 → ℂ) ℂ, ‖W2 k f M‖ ≤ C * pS N f := by
  obtain ⟨C, N, hC, hb⟩ := row_bound M hM
  refine ⟨‖ph (2 * (k : ℤ) - 2) M.det‖ * ‖M.det‖ * (C * ∫ t : ℂ, dd t ^ 2), N, ?_, fun f => ?_⟩
  · have : 0 ≤ ∫ t : ℂ, dd t ^ 2 := integral_nonneg fun t => by positivity
    positivity
  · have hP := Unif.pS_nonneg N f
    have h1 : ‖∫ t : ℂ, ph (4 * (k : ℤ) - 4) t *
        ∫ y : ℂ, f (Matrix.vecMul ![t, t * y] M) * psiC (-y)‖ ≤ ∫ t : ℂ, C * pS N f * dd t ^ 2 := by
      refine norm_integral_le_of_norm_le (dd_sq_int.const_mul _) ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with t ht
      rw [norm_mul]
      calc _ ≤ 1 * (C * pS N f * dd t ^ 2) :=
            mul_le_mul (norm_ph_tri_le _ _) (hb f t ht) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [integral_const_mul] at h1
    unfold W2
    rw [norm_mul, norm_mul, Complex.norm_real, norm_norm]
    calc _ ≤ ‖ph (2 * (k : ℤ) - 2) M.det‖ * ‖M.det‖ * (C * pS N f * ∫ t : ℂ, dd t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
end GlobalTheory.CompanionTheory.PerUThreeC
