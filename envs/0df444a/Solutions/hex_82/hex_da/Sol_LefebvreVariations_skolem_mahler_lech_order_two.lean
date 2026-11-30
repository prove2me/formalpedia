-- Prove2me | solution 1 for LefebvreVariations.skolem_mahler_lech_order_two
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T13:57:42.055814+00:00
-- url     : https://prove2.me/submissions/36f4b8b2-37d3-4ffa-a9cd-100d5d7bc8bf

import Mathlib

set_option autoImplicit false

namespace SMLAux

variable {K : Type*} [Field K]

/-- A solution of a two-term recurrence that vanishes at `0` and `1` vanishes everywhere. -/
theorem eq_zero_of_two (c0 c1 : K) (y : ℕ → K) (h : ∀ n, y (n + 2) = c0 * y n + c1 * y (n + 1))
    (h0 : y 0 = 0) (h1 : y 1 = 0) : ∀ n, y n = 0 := by
  have key : ∀ n, y n = 0 ∧ y (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, by rw [h k, ih.1, ih.2]; ring⟩
  exact fun n => (key n).1

/-- Two zeros of a solution of a two-term recurrence give zeros along an arithmetic progression. -/
theorem zeros_progression (c0 c1 : K) (v : ℕ → K)
    (hv : ∀ n, v (n + 2) = c0 * v n + c1 * v (n + 1)) (d : ℕ) (hd : 0 < d) (h0 : v 0 = 0)
    (hd0 : v d = 0) : ∃ e : ℕ, 0 < e ∧ ∀ t : ℕ, v (e * t) = 0 := by
  have hy : ∀ k, v (k + d) * v 1 - v (d + 1) * v k = 0 := by
    refine eq_zero_of_two c0 c1 (fun k => v (k + d) * v 1 - v (d + 1) * v k) ?_ ?_ ?_
    · intro k
      show v (k + 2 + d) * v 1 - v (d + 1) * v (k + 2) =
        c0 * (v (k + d) * v 1 - v (d + 1) * v k) +
          c1 * (v (k + 1 + d) * v 1 - v (d + 1) * v (k + 1))
      have e1 : k + 2 + d = k + d + 2 := by omega
      have e2 : k + 1 + d = k + d + 1 := by omega
      rw [e1, e2, hv (k + d), hv k]
      ring
    · show v (0 + d) * v 1 - v (d + 1) * v 0 = 0
      rw [zero_add, hd0, h0]
      ring
    · show v (1 + d) * v 1 - v (d + 1) * v 1 = 0
      rw [add_comm 1 d]
      ring
  by_cases h1 : v 1 = 0
  · exact ⟨1, one_pos, fun t => eq_zero_of_two c0 c1 v hv h0 h1 _⟩
  · refine ⟨d, hd, fun t => ?_⟩
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have h2 := hy (d * t)
      rw [ih, mul_zero, sub_zero] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [Nat.mul_succ]
        exact h3
      · exact absurd h3 h1

end SMLAux

theorem solution {K : Type*} [Field K] [CharZero K]
    (E : LinearRecurrence K) (hE : E.order = 2)
    (u : ℕ → K) (hu : E.IsSolution u) (hinf : {n : ℕ | u n = 0}.Infinite) :
    ∃ a d : ℕ, 0 < d ∧ ∀ t : ℕ, u (a + d * t) = 0 := by
  obtain ⟨o, c⟩ := E
  simp only at hE
  subst hE
  have hrec : ∀ n, u (n + 2) = c 0 * u n + c 1 * u (n + 1) := by
    intro n
    have h := hu n
    simpa [Fin.sum_univ_two] using h
  obtain ⟨m, hm⟩ := hinf.nonempty
  obtain ⟨n, hn, hmn⟩ := hinf.exists_gt m
  have hm0 : u m = 0 := hm
  have hn0 : u n = 0 := hn
  obtain ⟨e, he, hz⟩ := SMLAux.zeros_progression (c 0) (c 1) (fun k => u (m + k))
    (fun k => by
      show u (m + (k + 2)) = c 0 * u (m + k) + c 1 * u (m + (k + 1))
      have e1 : m + (k + 2) = m + k + 2 := by omega
      have e2 : m + (k + 1) = m + k + 1 := by omega
      rw [e1, e2, hrec])
    (n - m) (by omega) (by simpa using hm0)
    (by
      show u (m + (n - m)) = 0
      have e1 : m + (n - m) = n := by omega
      rw [e1]
      exact hn0)
  exact ⟨m, e, he, fun t => hz t⟩

