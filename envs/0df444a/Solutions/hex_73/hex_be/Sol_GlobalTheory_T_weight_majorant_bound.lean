-- Prove2me | solution 1 for GlobalTheory.T.weight_majorant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:48.913004+00:00
-- url     : https://prove2.me/submissions/2e81c75e-c5b1-470a-b340-2c6a0b680880

import Mathlib
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Theorems.hex_54.hex_26.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_main
import Theorems.hex_88.hex_10.Thm_GlobalTheory_CompanionTheory_WeightClosed_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ (N : ℕ) (h : M22), 0 < (Matrix.of h).det → (1 + uu h) ^ 2 * ‖w0 k h‖ * |(Matrix.of h).det|⁻¹ / ((1 + ‖h‖) ^ N * (1 + ‖Ad3.LR.B.eta h‖) ^ N) ≤ C * Ad3.LR.B.maj k N (1 / 2) 1 h := by
  first | exact @GlobalTheory.CompanionTheory.DInt2.WMaj.main | exact GlobalTheory.CompanionTheory.DInt2.WMaj.main | (intros; apply GlobalTheory.CompanionTheory.DInt2.WMaj.main <;> assumption)
end _root_.GlobalTheory.T
