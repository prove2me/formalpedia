-- Prove2me | solution 1 for ApproxVI.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:46:26.95362+00:00
-- url     : https://prove2.me/submissions/38b7abcb-a1e4-42ae-9294-2e8b9ba50667

import Mathlib
import Definitions.hex_1f.hex_50.Def_ApproxVI_wNorm

open ApproxVI

theorem eq14_coord {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ wNorm ν x * ν i := by
  have h : |x i| / ν i ≤ wNorm ν x :=
    le_ciSup (f := fun j => |x j| / ν j) (Set.finite_range _).bddAbove i
  rwa [div_le_iff₀ (hν i)] at h

theorem eq14_le {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ i, |x i| ≤ C * ν i) : wNorm ν x ≤ C :=
  Real.iSup_le (fun i => by rw [div_le_iff₀ (hν i)]; exact h i) hC

theorem eq14_nonneg {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) :
    0 ≤ wNorm ν x :=
  Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hν i).le

theorem solution {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (α : ℝ) (hα : 0 < α ∧ α < 1)
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (hT : ∀ x y, wNorm ν (T x - T y) ≤ α * wNorm ν (x - y)) (ε : ℝ) (hε : 0 < ε)
    (a : ℕ → ℝ) (J Jh e eh M : ℕ → Fin d → ℝ) (N : ℕ)
    (hJ : ∀ n ≥ N, J (n + 1) = J n + a n • (T (J n) - J n + e n + M (n + 1)))
    (hJh : ∀ n ≥ N, Jh (n + 1) = Jh n + a n • (T (Jh n) - Jh n + eh n + M (n + 1)))
    (he : ∀ n ≥ N, wNorm ν (e n) ≤ ε) (heh : ∀ n ≥ N, wNorm ν (eh n) ≤ ε)
    (ha : ∀ n ≥ N, 0 ≤ a n ∧ a n ≤ 1) :
    ∀ n ≥ N, wNorm ν (J n - Jh n) ≤ max (wNorm ν (J N - Jh N)) (2 * ε / (1 - α)) := by
  set R := max (wNorm ν (J N - Jh N)) (2 * ε / (1 - α)) with hR
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hR2 : 2 * ε ≤ (1 - α) * R := by
    have : 2 * ε / (1 - α) ≤ R := le_max_right _ _
    rw [div_le_iff₀ h1α] at this; linarith
  have hR0 : 0 ≤ R := le_trans (eq14_nonneg ν hν _) (le_max_left _ _)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ n hn ih =>
    obtain ⟨ha0, ha1⟩ := ha n hn
    apply eq14_le ν hν _ R hR0
    intro i
    have hD : (J (n + 1) - Jh (n + 1)) i =
        (1 - a n) * (J n - Jh n) i + a n * (T (J n) - T (Jh n)) i + a n * (e n i - eh n i) := by
      rw [hJ n hn, hJh n hn]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have c1 := eq14_coord ν hν (J n - Jh n) i
    have c2 := eq14_coord ν hν (T (J n) - T (Jh n)) i
    have c3 := eq14_coord ν hν (e n) i
    have c4 := eq14_coord ν hν (eh n) i
    have hTn := hT (J n) (Jh n)
    have hen := he n hn
    have hehn := heh n hn
    have hνi := hν i
    rw [hD]
    calc |(1 - a n) * (J n - Jh n) i + a n * (T (J n) - T (Jh n)) i + a n * (e n i - eh n i)|
        ≤ (1 - a n) * |(J n - Jh n) i| + a n * |(T (J n) - T (Jh n)) i|
            + a n * (|e n i| + |eh n i|) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a n), abs_of_nonneg ha0]
          · rw [abs_mul, abs_of_nonneg ha0]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) ha0
      _ ≤ (1 - a n) * (R * ν i) + a n * (α * R * ν i) + a n * (2 * ε * ν i) := by
          have h1 : |(J n - Jh n) i| ≤ R * ν i := c1.trans (by gcongr)
          have h2 : |(T (J n) - T (Jh n)) i| ≤ α * R * ν i :=
            c2.trans (by gcongr; exact hTn.trans (by gcongr; exact hα.1.le))
          have h3 : |e n i| + |eh n i| ≤ 2 * ε * ν i := by
            have := mul_le_mul_of_nonneg_right hen hνi.le
            have := mul_le_mul_of_nonneg_right hehn hνi.le
            linarith
          gcongr
      _ ≤ R * ν i := by
          have : a n * (2 * ε) ≤ a n * ((1 - α) * R) := mul_le_mul_of_nonneg_left hR2 ha0
          nlinarith
