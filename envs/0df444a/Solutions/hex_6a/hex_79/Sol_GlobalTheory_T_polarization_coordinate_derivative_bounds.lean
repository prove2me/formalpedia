-- Prove2me | solution 1 for GlobalTheory.T.polarization_coordinate_derivative_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:24.772591+00:00
-- url     : https://prove2.me/submissions/dcae1606-4d91-4bbf-8748-a671eef552bd

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_main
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
theorem _root_.solution : ∀ (a b c d : Fin 2) (h : M22), 0 < (Matrix.of h).det → DifferentiableAt ℝ (rho c d) h ∧ DifferentiableAt ℝ tt h ∧ ‖fderiv ℝ (rho c d) h (rpol a b h)‖ ≤ 2 ∧ ‖fderiv ℝ tt h (rpol a b h)‖ ≤ 3 * uu h := by
  first | exact @GlobalTheory.CompanionTheory.DInt2.Drho.main | exact GlobalTheory.CompanionTheory.DInt2.Drho.main | (intros; apply GlobalTheory.CompanionTheory.DInt2.Drho.main <;> assumption)
end _root_.GlobalTheory.T
