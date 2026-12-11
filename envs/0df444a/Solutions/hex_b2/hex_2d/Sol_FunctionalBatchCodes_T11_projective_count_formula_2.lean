-- Prove2me | solution 2 for FunctionalBatchCodes.T11_projective_count_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:19:22.471845+00:00
-- url     : https://prove2.me/submissions/e7b9f453-3879-4c96-afd2-c08015a5142b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q s : Nat) (hq : 1 ≤ q) :
    (q - 1) * projCount q s + 1 = powQ q s := by
  induction s with
  | zero => simp [projCount, powQ]
  | succ n ih =>
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have e1 : projCount (p+1) (n + 1) = (p+1) * projCount (p+1) n + 1 := rfl
    have e2 : powQ (p+1) (n + 1) = (p+1) * powQ (p+1) n := rfl
    rw [e1, e2, ← ih]
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]
