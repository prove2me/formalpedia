-- Prove2me | solution 1 for IntervalOrderBalance.pigeonhole_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:25:46.889476+00:00
-- url     : https://prove2.me/submissions/821206b7-8e66-4d48-81f5-7a7604301597

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (P : Nat → Bool) :
    ∀ s L : Nat, 2 * s + 2 ≤ L → countFalse P L ≤ s →
    ∃ r : Nat, r + 1 < L ∧ P r = true ∧ P (r + 1) = true := by
  intro s
  induction s with
  | zero =>
    intro L hL hcf
    have hall : ∀ j < L, P j = true := by
      clear hL
      induction L with
      | zero => intro j hj; omega
      | succ L ihL =>
        intro j hj
        simp only [countFalse] at hcf
        cases hPL : P L with
        | false =>
          rw [hPL] at hcf
          simp at hcf
        | true =>
          rw [hPL] at hcf
          simp at hcf
          by_cases heq : j = L
          · rw [heq]; exact hPL
          · exact ihL (Nat.le_of_eq hcf) j (by omega)
    exact ⟨0, by omega, hall 0 (by omega), hall 1 (by omega)⟩
  | succ s ih =>
    intro L hL hcf
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    cases h1 : P L' with
    | true =>
      cases h2 : P (L' + 1) with
      | true => exact ⟨L', by omega, h1, h2⟩
      | false =>
        have hcf' : countFalse P L' ≤ s := by
          simp only [countFalse, h1, h2] at hcf
          simp at hcf
          omega
        obtain ⟨r, hr, hp1, hp2⟩ := ih L' (by omega) hcf'
        exact ⟨r, by omega, hp1, hp2⟩
    | false =>
      have hcf' : countFalse P L' ≤ s := by
        simp only [countFalse, h1] at hcf
        cases h2 : P (L' + 1) <;> simp [h2] at hcf <;> omega
      obtain ⟨r, hr, hp1, hp2⟩ := ih L' (by omega) hcf'
      exact ⟨r, by omega, hp1, hp2⟩
