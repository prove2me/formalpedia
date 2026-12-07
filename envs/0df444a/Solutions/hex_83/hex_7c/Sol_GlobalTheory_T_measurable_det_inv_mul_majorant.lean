-- Prove2me | solution 1 for GlobalTheory.T.measurable_det_inv_mul_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:41.728112+00:00
-- url     : https://prove2.me/submissions/50514e66-d833-464e-aada-91015d28ad62

import Mathlib
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_d7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorantStatement
import Theorems.hex_b1.hex_40.Thm_GlobalTheory_CompanionTheory_MajC_measurable_jm_scaled


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (a b : ℂ), Measurable (fun p : M22 × ℂ => (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 a b) := by
  first | exact @GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled | exact GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled | (intros; apply GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled <;> assumption)
end _root_.GlobalTheory.T
