-- Prove2me | solution 1 for ProperEqExtensive.Sec5.potential_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:10:27.527174+00:00
-- url     : https://prove2.me/submissions/f3e5ede0-2b00-4b9f-9ae1-e4837ec4aa8b

import Mathlib

namespace ProperEqExtensive.PPA

open Classical

/-- the profile following `s` on players `< k` and `s0` on the others -/
def mix {n : ℕ} {A : Fin n → Type} (s s0 : ∀ i, A i) (k : ℕ) : ∀ i, A i :=
  fun j => if (j : ℕ) < k then s j else s0 j

lemma mix_succ {n : ℕ} {A : Fin n → Type} (s s0 : ∀ i, A i) (k : Fin n) :
    mix s s0 ((k : ℕ) + 1) = Function.update (mix s s0 k) k (s k) := by
  funext j
  by_cases h : j = k
  · subst h; simp [mix]
  · rw [Function.update_of_ne h]
    have : (j : ℕ) ≠ k := fun h' => h (Fin.ext h')
    simp only [mix]
    by_cases hj : (j : ℕ) < k
    · rw [if_pos hj, if_pos (by omega)]
    · rw [if_neg hj, if_neg (by omega)]

theorem main {n : ℕ} {A : Fin n → Type} {M : Type} [AddCommGroup M]
    (u : Fin n → (∀ i, A i) → M) (Φ : (∀ i, A i) → M)
    (hpot : ∀ i s a, u i (Function.update s i a) - u i s = Φ (Function.update s i a) - Φ s)
    (s s0 : ∀ i, A i) :
    Φ s - Φ s0 = ∑ k : Fin n, (u k (mix s s0 ((k : ℕ) + 1)) - u k (mix s s0 k)) := by
  have h0 : mix s s0 0 = s0 := by funext j; simp [mix]
  have hn : mix s s0 n = s := by funext j; simp [mix, j.2]
  have htel : Φ (mix s s0 n) - Φ (mix s s0 0) =
      ∑ k ∈ Finset.range n, (Φ (mix s s0 (k + 1)) - Φ (mix s s0 k)) :=
    (Finset.sum_range_sub (fun k => Φ (mix s s0 k)) n).symm
  rw [h0, hn] at htel
  rw [htel, ← Fin.sum_univ_eq_sum_range (fun k => Φ (mix s s0 (k + 1)) - Φ (mix s s0 k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mix_succ, hpot]

end ProperEqExtensive.PPA

theorem solution {n : ℕ} {A : Fin n → Type} {M : Type} [AddCommGroup M]
    (u : Fin n → (∀ i, A i) → M) (Φ : (∀ i, A i) → M)
    (hpot : ∀ i s a, u i (Function.update s i a) - u i s = Φ (Function.update s i a) - Φ s)
    (s s0 : ∀ i, A i) :
    Φ s - Φ s0 = ∑ k : Fin n,
      (u k (fun j => if (j : ℕ) < (k : ℕ) + 1 then s j else s0 j) -
        u k (fun j => if (j : ℕ) < (k : ℕ) then s j else s0 j)) :=
  ProperEqExtensive.PPA.main u Φ hpot s s0
