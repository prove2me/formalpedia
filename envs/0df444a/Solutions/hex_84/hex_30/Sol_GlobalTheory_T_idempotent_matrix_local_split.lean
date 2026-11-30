-- Prove2me | solution 1 for GlobalTheory.T.idempotent_matrix_local_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:55.59525+00:00
-- url     : https://prove2.me/submissions/1770ed48-39b9-4a99-947c-bc19f719e3f4

import Mathlib
import Definitions.hex_f7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplit
import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplitStatement
import Theorems.hex_87.hex_3c.Thm_GlobalTheory_idempotent_matrix_split_of_isLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsLocalRing A] (h : ℕ) (X : Matrix (Fin h) (Fin h) A), X * X = X → ∃ (n : ℕ) (i : Matrix (Fin h) (Fin n) A) (q : Matrix (Fin n) (Fin h) A), q * i = 1 ∧ i * q = X ∧ X.trace = n := by
  first | exact @GlobalTheory.idempotent_matrix_split_of_isLocalRing | exact GlobalTheory.idempotent_matrix_split_of_isLocalRing | (intros; apply GlobalTheory.idempotent_matrix_split_of_isLocalRing <;> assumption)
end _root_.GlobalTheory.T
