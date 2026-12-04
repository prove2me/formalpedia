-- Prove2me | solution 1 for GlobalTheory.T.integral_archimedeanMatrices_leftMul_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:57:30.985152+00:00
-- url     : https://prove2.me/submissions/94b3e85d-2fca-4fbc-891a-3cf9ea25b663

import Mathlib
import Definitions.hex_c2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobian
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobianStatement
import Theorems.hex_02.hex_1b.Thm_GlobalTheory_JSW_MirCinf_integral_eq_integral_mulLeft_matrixInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (A : GL (Fin n) (Cinf E)) (F : (Fin n → Fin n → Cinf E) → ℂ), ∫ a, F a = ∫ h : (Fin n → Fin n → Cinf E), ((jacInf (A : Matrix (Fin n) (Fin n) (Cinf E)) : ℝ) : ℂ) * F (fun i j => ((A : Matrix (Fin n) (Fin n) (Cinf E)) * Matrix.of h) i j) := by
  first | (exact @GlobalTheory.JSW.MirCinf.integral_eq_integral_mulLeft_matrixInf) | (exact GlobalTheory.JSW.MirCinf.integral_eq_integral_mulLeft_matrixInf) | (intros; apply GlobalTheory.JSW.MirCinf.integral_eq_integral_mulLeft_matrixInf  <;> assumption)
end _root_.GlobalTheory.T
