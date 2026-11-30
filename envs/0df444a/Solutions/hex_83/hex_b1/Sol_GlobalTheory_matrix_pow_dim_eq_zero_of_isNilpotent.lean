-- Prove2me | solution 1 for GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:28.544599+00:00
-- url     : https://prove2.me/submissions/391f8ea4-963b-4396-8772-c2156913f878

import Mathlib
import Definitions.hex_a8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), IsNilpotent X → X ^ d = 0 := by
  intro d X hX
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hX
  have h0 : X.charpoly = Polynomial.X ^ Fintype.card (Fin d) :=
    sub_eq_zero.mp (IsNilpotent.eq_zero h)
  have hc := Matrix.aeval_self_charpoly X
  rw [h0] at hc
  simpa using hc
end GlobalTheory
