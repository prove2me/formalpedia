-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.col_le_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:50.922484+00:00
-- url     : https://prove2.me/submissions/5dad6bc3-6a6a-4f13-9cdc-baea2dcb65a9

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_c3.hex_8c.Thm_GlobalTheory_CompanionTheory_PrimalIntC_inv_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (h : M22) (hd : (Matrix.of h).det ≠ 0) :
    1 + (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ ((1 : ℝ) / 2) / ‖(Matrix.of h).det‖ ≤ 2 * (1 + ‖eta h‖) := by
  obtain ⟨e0, e1⟩ := inv_row h hd
  have hA : 0 < ‖(Matrix.of h).det‖ := norm_pos_iff.2 hd
  have b0 : ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ≤ ‖eta h‖ := norm_le_pi_norm (eta h) 0
  have b1 : ‖((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ≤ ‖eta h‖ := norm_le_pi_norm (eta h) 1
  rw [e0, norm_div, norm_neg] at b0
  rw [e1, norm_div] at b1
  have hs : (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ ‖h 0 0‖ + ‖h 1 0‖ := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_nonneg (norm_nonneg (h 0 0)) (norm_nonneg (h 1 0))
    nlinarith
  have : (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ ((1 : ℝ) / 2) / ‖(Matrix.of h).det‖ ≤
      ‖h 0 0‖ / ‖(Matrix.of h).det‖ + ‖h 1 0‖ / ‖(Matrix.of h).det‖ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hs hA.le
  linarith
end GlobalTheory.CompanionTheory.PrimalIntC
