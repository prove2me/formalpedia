-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:25:24.356176+00:00
-- url     : https://prove2.me/submissions/2694fb9e-7bcb-4ee8-adb4-63cafc29e027

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_14.hex_90.Thm_GlobalTheory_CompanionTheory_DomGLVal_val_inv_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution {s : GL (Fin n) L} {e : Fin n → L} (he : ∀ i, e i ≠ 0)
    (hs : (s : Matrix (Fin n) (Fin n) L) = Matrix.diagonal e) (g : GL (Fin n) L) (i j : Fin n) :
    ((s * g * s⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j =
      e i * (g : Matrix (Fin n) (Fin n) L) i j * (e j)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, val_inv_diag he hs, hs, Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.CompanionTheory.DomGLVal
