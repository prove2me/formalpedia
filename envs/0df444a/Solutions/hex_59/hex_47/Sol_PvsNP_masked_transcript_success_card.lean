-- Prove2me | solution 1 for PvsNP.masked_transcript_success_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:32:18.896373+00:00
-- url     : https://prove2.me/submissions/9eabe0ed-33c6-4eb7-84d0-694649337de4

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

/-- A record that reveals a hidden mask index using either of two masked
views can be correct on at most twice its alphabet size times the
number of left inputs. Each view alone is uniform in the mask index. -/
theorem solution {Value Key Record : Type}
    [AddGroup Value] [Fintype Value] [Fintype Record]
    (delta : Key → Value) (side : Value × Key → Bool)
    (record : Value × Key → Record)
    (leftGuess rightGuess : Value → Record → Key)
    (success : Finset (Value × Key))
    (correct : ∀ p ∈ success,
      (if side p then rightGuess (p.1 + delta p.2) (record p)
        else leftGuess p.1 (record p)) = p.2) :
    success.card ≤ 2 * Fintype.card Value * Fintype.card Record := by
  let code (p : Value × Key) : Bool × Value × Record :=
    (side p, if side p then p.1 + delta p.2 else p.1, record p)
  let decode (r : Bool × Value × Record) : Value × Key :=
    if r.1 then
      let j := rightGuess r.2.1 r.2.2
      (r.2.1 - delta j, j)
    else
      (r.2.1, leftGuess r.2.1 r.2.2)
  have restore (p : Value × Key) (member : p ∈ success) : decode (code p) = p := by
    have guess := correct p member
    cases view : side p
    · simp only [view, Bool.false_eq_true, if_false] at guess
      simp [decode, code, view, guess]
    · simp only [view, if_true] at guess
      simp [decode, code, view, guess]
  have injective : Set.InjOn code (↑success : Set (Value × Key)) := by
    intro p hp q hq same
    exact (restore p hp).symm.trans ((congrArg decode same).trans (restore q hq))
  have cardBound := Finset.card_le_card_of_injOn code
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) injective
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at cardBound
  exact cardBound.trans_eq (Nat.mul_assoc _ _ _).symm
