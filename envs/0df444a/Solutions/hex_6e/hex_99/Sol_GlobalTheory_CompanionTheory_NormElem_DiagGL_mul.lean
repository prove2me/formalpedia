-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormElem.DiagGL.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:59:12.912528+00:00
-- url     : https://prove2.me/submissions/c90d2bd5-6a64-4b45-a9f9-aca9ba5901c0

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
import Theorems.hex_92.hex_12.Thm_GlobalTheory_CompanionTheory_NormElem_matrix_eq_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormElem
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.NormElem
namespace DiagGL
theorem _root_.solution {g g' : GL (Fin n) F} (h : DiagGL g) (h' : DiagGL g') : DiagGL (g * g') := by
  intro i j hij
  rw [Units.val_mul, matrix_eq_diagonal h, matrix_eq_diagonal h', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_ne _ hij]
end DiagGL
end GlobalTheory.CompanionTheory.NormElem
