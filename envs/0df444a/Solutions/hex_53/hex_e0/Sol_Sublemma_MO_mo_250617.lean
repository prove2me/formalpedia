-- Prove2me | solution 1 for Sublemma.MO.mo_250617
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:42:02.479011+00:00
-- url     : https://prove2.me/submissions/b9e8b7eb-de08-498c-9102-7cec64870141

import Mathlib
import Definitions.hex_c8.hex_ff.Def_Sublemma_Rem_mo_250617

set_option autoImplicit false

open Problem

open Problem

namespace OMA.Am50c

lemma sum_eq {k : ℕ} (M : Multiset ℕ) (h : (Finset.univ : Finset (Equiv.Perm (Fin k))).val.map cyc = M)
    (n : ℕ) : ∑ π : Equiv.Perm (Fin k), n ^ cyc π = (M.map (fun c => n ^ c)).sum := by
  rw [← h, Multiset.map_map]
  rfl

lemma asc (n k : ℕ) (hk : 1 ≤ k) : k.factorial * Nat.choose (n + k - 1) k = n.ascFactorial k := by
  cases n with
  | zero =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.zero_ascFactorial]
  | succ m =>
    have : m + 1 + k - 1 = m + k := by omega
    rw [this, Nat.ascFactorial_eq_factorial_mul_choose]

lemma rsum (a c n : ℕ) : ((Multiset.replicate a c).map (fun c => n ^ c)).sum = a * n ^ c := by
  simp

lemma asc4 (n : ℕ) : n.ascFactorial 4 = n * (n + 1) * (n + 2) * (n + 3) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.ascFactorial_succ, show (3 : ℕ) = 2 + 1 from rfl, Nat.ascFactorial_succ,
    show (2 : ℕ) = 1 + 1 from rfl, Nat.ascFactorial_succ, show (1 : ℕ) = 0 + 1 from rfl, Nat.ascFactorial_succ]
  simp; ring

lemma asc5 (n : ℕ) : n.ascFactorial 5 = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Nat.ascFactorial_succ, asc4]; ring

end OMA.Am50c

theorem solution : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ n : ℕ,
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k := by
  intro k hk1 hk5 n
  rw [OMA.Am50c.asc n k hk1]
  interval_cases k
  · rw [OMA.Am50c.sum_eq {1} (by decide +kernel)]
    simp [Nat.ascFactorial_succ]
  · rw [OMA.Am50c.sum_eq {1, 2} (by decide +kernel)]
    simp [Nat.ascFactorial_succ]; ring
  · rw [OMA.Am50c.sum_eq {1, 2, 2, 3, 2, 1} (by decide +kernel)]
    simp [Nat.ascFactorial_succ]; ring
  · rw [OMA.Am50c.sum_eq (Multiset.replicate 6 1 + Multiset.replicate 11 2 + Multiset.replicate 6 3 + {4}) (by decide +kernel),
      OMA.Am50c.asc4]
    simp only [Multiset.map_add, Multiset.sum_add, OMA.Am50c.rsum, Multiset.map_singleton, Multiset.sum_singleton]
    ring
  · rw [OMA.Am50c.sum_eq (Multiset.replicate 24 1 + Multiset.replicate 50 2 + Multiset.replicate 35 3 + Multiset.replicate 10 4 + {5}) (by decide +kernel),
      OMA.Am50c.asc5]
    simp only [Multiset.map_add, Multiset.sum_add, OMA.Am50c.rsum, Multiset.map_singleton, Multiset.sum_singleton]
    ring
