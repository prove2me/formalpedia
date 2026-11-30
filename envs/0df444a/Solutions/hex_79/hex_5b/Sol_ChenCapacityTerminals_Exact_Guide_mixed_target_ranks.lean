-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.mixed_target_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:36.907828+00:00
-- url     : https://prove2.me/submissions/4fc91bf9-ea1e-45f9-83e2-eecbe96a01bd

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (F : Finset (Finset α)) (n : ℕ)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hdbl : ∀ A ∈ F, ∀ B ∈ F, A ⊂ B → 2 * A.card ≤ B.card)
    (hsize : ∀ A ∈ F, 2 ≤ A.card ∧ A.card ≤ n) :
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Nat.log 2 A.card = Nat.log 2 B.card → Disjoint A B) ∧
    (∀ A ∈ F, 1 ≤ Nat.log 2 A.card ∧ Nat.log 2 A.card ≤ Nat.log 2 n) := by
  constructor
  · intro A hA B hB hne hrk
    have key : ∀ X ∈ F, ∀ Y ∈ F, X ⊂ Y → Nat.log 2 X.card < Nat.log 2 Y.card := by
      intro X hX Y hY hXY
      have h2 := hdbl X hX Y hY hXY
      have hX2 := (hsize X hX).1
      calc Nat.log 2 X.card < Nat.log 2 X.card + 1 := Nat.lt_succ_self _
        _ = Nat.log 2 (X.card * 2) := by rw [Nat.log_mul_base (by norm_num) (by omega)]
        _ ≤ Nat.log 2 Y.card := Nat.log_mono_right (by omega)
    rcases hlam A hA B hB with h | h | h
    · exact absurd hrk (ne_of_lt (key A hA B hB (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)))
    · exact absurd hrk.symm (ne_of_lt (key B hB A hA (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => hne e.symm⟩)))
    · exact h
  · intro A hA
    obtain ⟨h1, h2⟩ := hsize A hA
    refine ⟨?_, Nat.log_mono_right h2⟩
    calc 1 = Nat.log 2 2 := by norm_num [Nat.log]
      _ ≤ Nat.log 2 A.card := Nat.log_mono_right h1
