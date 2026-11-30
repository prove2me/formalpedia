-- Prove2me | solution 1 for GlobalTheory.T.prescribed_valuation_difference_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:45.787817+00:00
-- url     : https://prove2.me/submissions/1efd4e0d-906e-4e7b-a077-9b3c1029e05c

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
import Mathlib
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElementsStatement
import Theorems.hex_16.hex_8b.Thm_GlobalTheory_exists_num_den_of_rat_divisor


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
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDedekindDomain A] [Finite (ClassGroup A)] (S : Finset (Ideal A))
    (q : Ideal A → ℚ), ∃ (m : ℕ) (a b : A), 0 < m ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ →
      ∃ na nb : ℕ, a ∈ P ^ na ∧ a ∉ P ^ (na + 1) ∧ b ∈ P ^ nb ∧ b ∉ P ^ (nb + 1) ∧
        ((na : ℚ) - nb = (m : ℚ) * (if P ∈ S then q P else 0)) := by
  first | exact @GlobalTheory.exists_num_den_of_rat_divisor | exact GlobalTheory.exists_num_den_of_rat_divisor | (intros; apply GlobalTheory.exists_num_den_of_rat_divisor <;> assumption)
end _root_.GlobalTheory.T
