-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormElem.matrix_eq_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:47.041237+00:00
-- url     : https://prove2.me/submissions/b75ac96a-4464-42f1-ab8c-a20fb7d208b5

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison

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
theorem _root_.solution {M : Matrix (Fin n) (Fin n) F} (h : ∀ i j : Fin n, i ≠ j → M i j = 0) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [h i j hij, Matrix.diagonal_apply_ne _ hij]
end GlobalTheory.CompanionTheory.NormElem
