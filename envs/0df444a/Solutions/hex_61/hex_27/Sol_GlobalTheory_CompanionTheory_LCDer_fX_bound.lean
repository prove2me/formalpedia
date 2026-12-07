-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.fX_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:31.14023+00:00
-- url     : https://prove2.me/submissions/186ef86b-7b36-43ab-b129-bcb4511bbd79

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_e8.hex_bb.Thm_GlobalTheory_CompanionTheory_LCDer_norm_psiC
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_LCDer_one_add_le_Zq
import Theorems.hex_84.hex_04.Thm_GlobalTheory_CompanionTheory_LCDer_le_div_one_add_pow_succ_of_mul_le
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_CompanionTheory_LCDer_cA_nonneg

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
theorem _root_.solution (Q : Sw) {h : M22} {t : ℂ} (hh : (Matrix.of h).det ≠ 0) (ht : t ≠ 0) {M M' : complexMatrix3}
    (hM' : M' ∈ nb M) {S : ℝ} (hS : ∀ Y : E5, (1 + ‖Y‖) ^ 7 * ‖iteratedFDeriv ℝ 0 (⇑Q) Y‖ ≤ S)
    (p : (Fin 2 → ℂ) × ℂ) : ‖fX Q h t M' p‖ ≤ cA h t M ^ 7 * S * (1 + ‖p‖) ^ (-(7 : ℝ)) := by
  have e : ‖fX Q h t M' p‖ = ‖Q (Rq M' (Zq h t p))‖ := by
    rw [fX, norm_mul, norm_mul, norm_psiC, norm_psiC, mul_one, mul_one]
  rw [e]
  have := hS (Rq M' (Zq h t p))
  rw [norm_iteratedFDeriv_zero] at this
  exact le_div_one_add_pow_succ_of_mul_le (norm_nonneg _) (by positivity) (cA_nonneg h t M) (one_add_le_Zq hh ht hM' p) this
end GlobalTheory.CompanionTheory.LCDer
