-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.unipotent_entry_condition_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:20.347558+00:00
-- url     : https://prove2.me/submissions/800052bc-416e-4e28-a297-3e46a7025608

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (ha : UnipotentEntryCondition k r a)
    (hb : UnipotentEntryCondition k r b) : UnipotentEntryCondition k r (a * b) := by
  intro i j hj hij
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hb j j hj (Or.inl le_rfl), if_pos rfl, mul_one]
    exact ha i j hj hij
  · intro m _ hmj
    by_cases hm : j.val ≤ m.val ∨ r ≤ m.val
    · rw [hb m j hj hm, if_neg hmj, mul_zero]
    · rw [ha i m (by omega) (by omega), if_neg (by
        intro h
        have := congrArg Fin.val h
        omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.MainNotions.S.Inh
