-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.dX_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:30.25197+00:00
-- url     : https://prove2.me/submissions/b6095657-0a22-4d2e-a188-eaebaad97e0c

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_35.hex_23.Thm_GlobalTheory_CompanionTheory_LCDer_one_le_bI
import Theorems.hex_4a.hex_26.Thm_GlobalTheory_CompanionTheory_LCDer_norm_le_Rq
import Theorems.hex_e8.hex_bb.Thm_GlobalTheory_CompanionTheory_LCDer_norm_psiC
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_LCDer_one_add_le_Zq
import Theorems.hex_84.hex_04.Thm_GlobalTheory_CompanionTheory_LCDer_le_div_one_add_pow_succ_of_mul_le
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_CompanionTheory_LCDer_cA_nonneg
import Theorems.hex_89.hex_83.Thm_GlobalTheory_CompanionTheory_LCDer_norm_Dq_le
import Theorems.hex_89.hex_ee.Thm_GroundTheory_LocalField_Abstract_norm_smul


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
    (hM' : M' ∈ nb M) {S : ℝ} (hS : ∀ Y : E5, (1 + ‖Y‖) ^ 8 * ‖iteratedFDeriv ℝ 1 (⇑Q) Y‖ ≤ S)
    (p : (Fin 2 → ℂ) × ℂ) :
    ‖dX Q h t M' p‖ ≤ ‖mulB‖ * bI M * (cA h t M ^ 7 * S) * (1 + ‖p‖) ^ (-(7 : ℝ)) := by
  set Y := Rq M' (Zq h t p) with hY
  have hb0 : 0 ≤ bI M := by linarith [one_le_bI M]
  have hZ : ‖(Zq h t p).1‖ ≤ bI M * (1 + ‖Y‖) := by
    calc ‖(Zq h t p).1‖ ≤ ‖Zq h t p‖ := norm_fst_le _
      _ ≤ bI M * ‖Y‖ := norm_le_Rq hM' _
      _ ≤ bI M * (1 + ‖Y‖) := by gcongr; linarith
  have h1 : ‖dX Q h t M' p‖ ≤ ‖mulB‖ * bI M * (‖fderiv ℝ (⇑Q) Y‖ * (1 + ‖Y‖)) := by
    rw [dX, norm_smul, norm_smul, norm_psiC, norm_psiC, one_mul, one_mul]
    calc ‖(fderiv ℝ (⇑Q) Y).comp (Dq (Zq h t p).1)‖ ≤ ‖fderiv ℝ (⇑Q) Y‖ * ‖Dq (Zq h t p).1‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (⇑Q) Y‖ * (‖mulB‖ * ‖(Zq h t p).1‖) := by gcongr; exact norm_Dq_le _
      _ ≤ ‖fderiv ℝ (⇑Q) Y‖ * (‖mulB‖ * (bI M * (1 + ‖Y‖))) := by gcongr
      _ = _ := by ring
  have h2 := hS Y
  rw [norm_iteratedFDeriv_one] at h2
  have h3 : ‖fderiv ℝ (⇑Q) Y‖ * (1 + ‖Y‖) ≤ cA h t M ^ 7 * S * (1 + ‖p‖) ^ (-(7 : ℝ)) :=
    le_div_one_add_pow_succ_of_mul_le (by positivity) (by positivity) (cA_nonneg h t M) (one_add_le_Zq hh ht hM' p)
      (by calc (1 + ‖Y‖) ^ 7 * (‖fderiv ℝ (⇑Q) Y‖ * (1 + ‖Y‖)) = (1 + ‖Y‖) ^ 8 * ‖fderiv ℝ (⇑Q) Y‖ := by ring
        _ ≤ S := h2)
  calc ‖dX Q h t M' p‖ ≤ ‖mulB‖ * bI M * (‖fderiv ℝ (⇑Q) Y‖ * (1 + ‖Y‖)) := h1
    _ ≤ ‖mulB‖ * bI M * (cA h t M ^ 7 * S * (1 + ‖p‖) ^ (-(7 : ℝ))) := by gcongr
    _ = _ := by ring
end GlobalTheory.CompanionTheory.LCDer
