-- Prove2me | solution 1 for ModPHammingCapacity.barLambdaMinP3_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:33:45.995315+00:00
-- url     : https://prove2.me/submissions/cc750be7-d072-4ef6-a0c8-2e285031e296

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem aux_prop (n : Nat) : ∀ j : Nat,
    (∃ k, 1 ≤ k ∧ k ≤ j + 1 ∧ barLambdaMinAux n (j + 1) = barLambdaP3 n k) ∧
    ∀ k, 1 ≤ k → k ≤ j + 1 → barLambdaMinAux n (j + 1) ≤ barLambdaP3 n k := by
  intro j
  induction j with
  | zero =>
    refine ⟨⟨1, Nat.le_refl _, Nat.le_refl _, rfl⟩, ?_⟩
    intro k h1 h2
    have : k = 1 := by omega
    subst this
    exact Int.le_refl _
  | succ j ih =>
    obtain ⟨⟨k0, a1, a2, a3⟩, hb⟩ := ih
    have e : barLambdaMinAux n (j + 1 + 1) = intMin (barLambdaMinAux n (j + 1)) (barLambdaP3 n (j + 1 + 1)) := rfl
    rw [e]
    unfold intMin
    by_cases h : barLambdaMinAux n (j + 1) ≤ barLambdaP3 n (j + 1 + 1)
    · rw [if_pos h]
      refine ⟨⟨k0, a1, by omega, a3⟩, ?_⟩
      intro k h1 h2
      by_cases hk : k ≤ j + 1
      · exact hb k h1 hk
      · have : k = j + 1 + 1 := by omega
        subst this; exact h
    · rw [if_neg h]
      refine ⟨⟨j + 1 + 1, by omega, Nat.le_refl _, rfl⟩, ?_⟩
      intro k h1 h2
      by_cases hk : k ≤ j + 1
      · have := hb k h1 hk; omega
      · have : k = j + 1 + 1 := by omega
        subst this; exact Int.le_refl _

theorem solution (n : Nat) (val : Int) (kstar : Nat)
    (hk1 : 1 ≤ kstar) (hkn : kstar ≤ n) (hval : barLambdaP3 n kstar = val)
    (hge : ∀ k : Nat, 1 ≤ k → k ≤ n → val ≤ barLambdaP3 n k) :
    barLambdaMinP3 n = val := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨k0, a1, a2, a3⟩, hb⟩ := aux_prop n j
  have hm : barLambdaMinP3 n = barLambdaMinAux n (j + 1) := by
    unfold barLambdaMinP3; rw [← hj]
  rw [hm]
  apply Int.le_antisymm
  · rw [← hval]; exact hb kstar hk1 (by omega)
  · rw [a3]; exact hge k0 a1 (by omega)
