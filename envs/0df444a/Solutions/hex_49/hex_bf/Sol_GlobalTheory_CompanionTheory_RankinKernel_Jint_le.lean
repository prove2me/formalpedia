-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.Jint_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:02.93392+00:00
-- url     : https://prove2.me/submissions/b92420da-395b-4c20-ade5-ddb78cba097b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_mul_ePow
import Theorems.hex_5f.hex_58.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_anti
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_CompanionTheory_RankinKernel_Jint_of_le
import Theorems.hex_3f.hex_69.Thm_GlobalTheory_CompanionTheory_RankinKernel_Jint_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] {σ : ℝ} (hσ : 0 ≤ σ) (n : ℤ) {u₁ u₃ : F}
    (h₁ : u₁ ≠ 0) (h₃ : u₃ ≠ 0) :
    Jint μ (-σ) n u₁ u₃ ≤ ((∫⁻ y in (valBall F n : Set F), ePow (-σ) y ∂μ) * μ (valBall F n)) *
      (ePow (-(σ / 2)) u₁ * ePow (-(σ / 2)) u₃) := by
  have key : ∀ {x z : F}, x ≠ 0 → z ≠ 0 → modulus z ≤ modulus x →
      ePow (-σ) x ≤ ePow (-(σ / 2)) x * ePow (-(σ / 2)) z := by
    intro x z hx hz h
    calc ePow (-σ) x = ePow (-(σ / 2)) x * ePow (-(σ / 2)) x := by
          rw [ePow_mul_ePow]; congr 1; ring
      _ ≤ ePow (-(σ / 2)) x * ePow (-(σ / 2)) z := by
          gcongr
          exact ePow_anti (by linarith) hz hx h
  rcases le_total (modulus u₃) (modulus u₁) with h | h
  · rw [Jint_of_le μ _ n h₁ h]
    calc _ = ePow (-σ) u₁ * ((∫⁻ y in (valBall F n : Set F), ePow (-σ) y ∂μ) * μ (valBall F n)) := by
          rw [mul_assoc]
      _ ≤ _ := by
          rw [mul_comm]
          gcongr
          exact key h₁ h₃ h
  · rw [Jint_symm, Jint_of_le μ _ n h₃ h]
    calc _ = ePow (-σ) u₃ * ((∫⁻ y in (valBall F n : Set F), ePow (-σ) y ∂μ) * μ (valBall F n)) := by
          rw [mul_assoc]
      _ ≤ _ := by
          rw [mul_comm, mul_comm (ePow (-(σ / 2)) u₁)]
          gcongr
          exact key h₃ h₁ h
end GlobalTheory.CompanionTheory.RankinKernel
