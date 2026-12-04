-- Prove2me | solution 1 for GlobalTheory.WeylCell.gl_conj_apply_of_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:11.098707+00:00
-- url     : https://prove2.me/submissions/a0d06c4d-d378-4612-bab4-a84f73cd57a0

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_62.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusConjugationWeylCell
import Theorems.hex_67.hex_f2.Thm_GlobalTheory_WeylCell_gl_eq_diagonal_of_offdiag
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_WeylCell_gl_inv_eq_diagonal_of_offdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.WeylCell
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.WeylCell
theorem _root_.solution {D : GL (Fin n) L}
    (hD : ∀ i j, i ≠ j → (D : Matrix (Fin n) (Fin n) L) i j = 0) (g : GL (Fin n) L) (i j : Fin n) :
    ((D⁻¹ * g * D : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j =
      ((D : Matrix (Fin n) (Fin n) L) i i)⁻¹ * (g : Matrix (Fin n) (Fin n) L) i j *
        (D : Matrix (Fin n) (Fin n) L) j j := by
  rw [Units.val_mul, Units.val_mul, gl_inv_eq_diagonal_of_offdiag hD]
  conv_lhs => rw [gl_eq_diagonal_of_offdiag hD]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
end GlobalTheory.WeylCell
