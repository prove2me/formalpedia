-- Prove2me | solution 1 for GlobalTheory.T.gaussian_matrix_measure_pos_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:55:18.890137+00:00
-- url     : https://prove2.me/submissions/79a49194-1435-45ad-8975-03e6832351b5

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Theorems.hex_78.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_gaussM_univ_pos_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ m n : ℕ, 0 < gaussM m n Set.univ ∧ gaussM m n Set.univ < ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top | exact GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top | (intros; apply GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top <;> assumption)
end _root_.GlobalTheory.T
