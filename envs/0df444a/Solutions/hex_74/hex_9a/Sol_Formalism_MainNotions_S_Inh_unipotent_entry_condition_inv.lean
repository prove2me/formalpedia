-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.unipotent_entry_condition_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:18.392129+00:00
-- url     : https://prove2.me/submissions/e03618e4-a548-4ca2-a071-ff81ebbf3e76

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
theorem _root_.solution (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hba : b * a = 1)
    (ha : UnipotentEntryCondition k r a) : UnipotentEntryCondition k r b := by
  have key : ∀ (n : ℕ) (i j : Fin (2 * r + k + 1)), j.val = n → j.val ≤ r + k → (j.val ≤ i.val ∨ r ≤ i.val) →
      b i j = if i = j then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hn hj hij
      have e := congrFun (congrFun hba i) j
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single j] at e
      · rw [ha j j hj (Or.inl le_rfl), if_pos rfl, mul_one] at e
        exact e
      · intro m _ hmj
        by_cases hm : j.val ≤ m.val ∨ r ≤ m.val
        · rw [ha m j hj hm, if_neg hmj, mul_zero]
        · rw [ih m.val (by omega) i m rfl (by omega) (by omega), if_neg (by
            intro h
            have := congrArg Fin.val h
            omega), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
  exact fun i j hj hij => key j.val i j rfl hj hij
end Formalism.MainNotions.S.Inh
