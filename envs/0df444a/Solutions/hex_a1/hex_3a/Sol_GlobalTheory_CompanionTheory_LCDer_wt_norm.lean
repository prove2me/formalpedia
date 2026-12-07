-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.wt_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:18.919202+00:00
-- url     : https://prove2.me/submissions/5e7b5747-8c51-4d70-9f8f-a31403884717

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_b7.hex_c9.Thm_GlobalTheory_CompanionTheory_LCDer_norm_ph_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (k : ℕ) (p : M22 × ℂ) : ‖wt k p‖ ≤ (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by
  have e : ‖((‖(Matrix.of p.1).det‖ ^ (-(2 : ℝ)) : ℝ) : ℂ)‖ = (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  rw [wt, norm_mul, norm_mul, e]
  have h1 := norm_ph_le (4 * (k : ℤ) - 4) p.2
  have h2 := norm_ph_le (-(2 * (k : ℤ) - 2)) (Matrix.of p.1).det
  have h3 : 0 ≤ (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by positivity
  calc _ ≤ 1 * 1 * (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by gcongr
    _ = _ := by ring
end GlobalTheory.CompanionTheory.LCDer
