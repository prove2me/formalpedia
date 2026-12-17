-- Prove2me | solution 1 for Sublemma.MO.mo_364413
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:05.714763+00:00
-- url     : https://prove2.me/submissions/c4ac92e6-0b56-4f0b-bedf-a18616f62f78

import Mathlib

set_option autoImplicit false

namespace OMA.P364413

theorem gen (q r k P : ℕ) (hP : primorial q = P) (hk : 0 < k) (h1 : r ^ k ≡ 1 [MOD P])
    (h2 : ∀ j < k, 0 < j → ¬ r ^ j ≡ 1 [MOD P]) :
    IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]} k := by
  subst hP
  refine ⟨⟨hk, h1⟩, ?_⟩
  rintro j ⟨hj, hj2⟩
  by_contra hlt
  exact h2 j (by omega) hj hj2

theorem full (q r k P : ℕ) (hq : q.Prime) (hr : r.Prime) (hgap : ∀ p < r, q < p → ¬ p.Prime)
    (hP : primorial q = P) (hk : 0 < k) (h1 : r ^ k ≡ 1 [MOD P])
    (h2 : ∀ j < k, 0 < j → ¬ r ^ j ≡ 1 [MOD P]) :
    q.Prime ∧ r.Prime ∧ (∀ p, q < p → p < r → ¬ p.Prime) ∧
      IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]} k :=
  ⟨hq, hr, fun p h1 h2 => hgap p h2 h1, gen q r k P hP hk h1 h2⟩

end OMA.P364413

theorem solution : ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)),
    t.1.Prime ∧ t.2.1.Prime ∧ (∀ p, t.1 < p → p < t.2.1 → ¬ p.Prime) ∧
      IsLeast {k : ℕ | 0 < k ∧ t.2.1 ^ k ≡ 1 [MOD primorial t.1]} t.2.2 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P364413.full 2 3 1 2 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 3 5 2 6 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 5 7 4 30 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 7 11 6 210 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 11 13 20 2310 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 13 17 60 30030 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 17 19 120 510510 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact OMA.P364413.full 19 23 144 9699690 (by norm_num) (by norm_num) (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  · have c : ∀ i < 4, ∀ j < 1980, 0 < i * 1980 + j → ¬ 29 ^ (i * 1980 + j) ≡ 1 [MOD 223092870] := by
      decide +kernel
    exact OMA.P364413.full 23 29 7920 223092870 (by norm_num) (by norm_num)
      (fun p h1 h2 => by interval_cases p <;> norm_num at *) (by decide +kernel) (by norm_num)
      (by decide +kernel)
      (fun j hj hj0 => by
        have := c (j / 1980) (by omega) (j % 1980) (Nat.mod_lt _ (by norm_num))
        rw [Nat.div_add_mod'] at this
        exact this hj0)
