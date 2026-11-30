-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiShift.vecMul_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:27.682637+00:00
-- url     : https://prove2.me/submissions/95e2d465-aa5b-49dc-a3ff-07f7f9788834

import Mathlib
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiShift
namespace GlobalTheory.CompanionTheory.PsiShift
theorem _root_.solution {R : Type*} [CommRing R] (h y x : R) :
    ![h, h * y] ᵥ* !![1, x; 0, 1] = ![h, h * (y + x)] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
end GlobalTheory.CompanionTheory.PsiShift
