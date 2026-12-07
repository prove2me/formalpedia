-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.wt_gau_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:39.038657+00:00
-- url     : https://prove2.me/submissions/9155cc40-90bb-4b8d-8f2d-2d03a1eedaa5

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_d7.hex_a7.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_integrable
import Theorems.hex_97.hex_08.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_integral
import Theorems.hex_36.hex_4f.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_mul_gau_le
import Theorems.hex_59.hex_1f.Thm_GlobalTheory_CompanionTheory_Parseval_gau_integrable
import Theorems.hex_92.hex_92.Thm_GlobalTheory_CompanionTheory_Parseval_gau_integral
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CompanionTheory_Parseval_gau_nonneg
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_CompanionTheory_Parseval_wt_nonneg
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution :
    ∃ C : ℝ, ∀ ε a l : ℝ, 0 < ε → 0 < a → l ≠ 0 →
      ∫ ζ : ℝ, GlobalTheory.CompanionTheory.Parseval.wt a l ζ * GlobalTheory.CompanionTheory.Parseval.gau ε ζ ≤ C * (a / |l|) := by
  refine ⟨2 + ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹, fun ε a l hε ha hl => ?_⟩
  have hlp : 0 < |l| := abs_pos.2 hl
  have hgi := gau_integrable ε hε
  have hwi := wt_integrable a l ha
  have hR : Integrable (fun ζ => 2 * a / |l| * gau ε ζ + 1 / |l| * wt a l ζ) :=
    (hgi.const_mul _).add (hwi.const_mul _)
  have hL : Integrable (fun ζ => wt a l ζ * gau ε ζ) := by
    refine hR.mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · exact (hwi.aestronglyMeasurable).mul hgi.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg a l ζ) (gau_nonneg ε ζ hε))]
      exact wt_mul_gau_le hε ha hl ζ
  have hmono := integral_mono hL hR (fun ζ => wt_mul_gau_le hε ha hl ζ)
  have hval : ∫ ζ, (2 * a / |l| * gau ε ζ + 1 / |l| * wt a l ζ)
      = (2 + ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹) * (a / |l|) := by
    rw [integral_add (hgi.const_mul _) (hwi.const_mul _), integral_const_mul, integral_const_mul,
      gau_integral ε hε, wt_integral a l ha]
    ring
  exact hmono.trans_eq hval
end GlobalTheory.CompanionTheory.Parseval.OneDim
