-- Prove2me | solution 1 for GlobalTheory.T.nilpotent_matrix_pow_dim_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:37:43.128229+00:00
-- url     : https://prove2.me/submissions/b9c384c9-94c1-47c3-a640-6da8008e312b

import Mathlib
import Definitions.hex_a8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZero
import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Theorems.hex_83.hex_b1.Thm_GlobalTheory_matrix_pow_dim_eq_zero_of_isNilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), IsNilpotent X → X ^ d = 0 := by
  first | exact @GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent | exact GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent | (intros; apply GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent <;> assumption)
end _root_.GlobalTheory.T
