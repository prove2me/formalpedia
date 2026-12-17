-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a289914
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:24.183133+00:00
-- url     : https://prove2.me/submissions/f340d514-4473-41f7-9779-de3051c41ed7

import Mathlib
import Definitions.hex_e8.hex_65.Def_Sublemma_Rem_oeis_a289914

set_option autoImplicit false

open Problem

-- Same argument as the merged proof by @Genbox: D * P = Q for explicit polynomials P, Q,
-- so the coefficients of D⁻¹ satisfy a linear recurrence; strong induction gives monotonicity.

namespace Problem

open PowerSeries

def w (n : ℕ) : ℤ := (14 * n + 19) / 10

noncomputable def Dq : PowerSeries ℚ := mk fun n => (-1 : ℚ) ^ n * w n

lemma den_eq : denominator ((7 : ℝ) / 5) = Dq := by
  ext n
  have : ((n : ℝ) + 1) * (7 / 5) + 1 / 2 = (((14 * n + 19 : ℤ) / (10 : ℕ) : ℚ) : ℝ) := by
    push_cast; ring
  simp only [denominator, Dq, coeff_mk, weight, round_eq, this, Rat.floor_cast,
    Rat.floor_intCast_div_natCast, w]
  rfl

noncomputable def Pq : PowerSeries ℚ :=
  1 + C (2 : ℚ) * X ^ 1 + X ^ 2 + X ^ 5 + C (2 : ℚ) * X ^ 6 + X ^ 7

noncomputable def Qq : PowerSeries ℚ := 1 - X ^ 1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5

lemma DP : Dq * Pq = Qq := by
  rw [show Dq * Pq = Dq + C 2 * (X ^ 1 * Dq) + X ^ 2 * Dq + X ^ 5 * Dq + C 2 * (X ^ 6 * Dq)
    + X ^ 7 * Dq by unfold Pq; ring]
  ext n
  simp only [Qq, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', Dq, coeff_mk, coeff_one, coeff_X_pow]
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [w]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have q0 : w (m + 8) = w (m + 3) + 7 := by unfold w; push_cast; omega
    have q1 : w (m + 7) = w (m + 2) + 7 := by unfold w; push_cast; omega
    have q2 : w (m + 6) = w (m + 1) + 7 := by unfold w; push_cast; omega
    simp [q0, q1, q2, pow_succ]
    ring

noncomputable def Aq : PowerSeries ℚ := Dq⁻¹

lemma key : Aq * Qq = Pq := by
  rw [← DP, ← mul_assoc, Aq, PowerSeries.inv_mul_cancel _ (by simp [Dq, w]), one_mul]

lemma mono (n : ℕ) : 1 ≤ coeff n Aq ∧ coeff n Aq < coeff (n + 1) Aq := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 | 1 | 2 | 3 =>
    have := congrArg (coeff 0) key; have := congrArg (coeff 1) key
    have := congrArg (coeff 2) key; have := congrArg (coeff 3) key
    have := congrArg (coeff 4) key
    simp [Qq, Pq, mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, coeff_one] at *
    constructor <;> linarith
  | k + 4 =>
    have r := congrArg (coeff (k + 5)) key
    simp [Qq, Pq, mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_C] at r
    have := ih k (by omega); have := ih (k + 1) (by omega); have := ih (k + 2) (by omega)
    have := ih (k + 3) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at *
    constructor <;> split_ifs at r <;> linarith

theorem sol : StrictMono (a ((7 : ℝ) / 5)) :=
  strictMono_nat_of_lt_succ fun n => by simpa [a, den_eq, Aq] using (mono n).2

end Problem

theorem solution : StrictMono (a ((7 : ℝ) / 5)) := Problem.sol
