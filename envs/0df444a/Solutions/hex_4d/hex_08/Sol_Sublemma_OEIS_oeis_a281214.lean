-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a281214
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:20.007058+00:00
-- url     : https://prove2.me/submissions/6411c0f6-4482-408e-96fb-5f1e10c215b3

import Mathlib
import Definitions.hex_a0.hex_df.Def_Sublemma_Rem_oeis_a281214

set_option autoImplicit false

open Problem
open PowerSeries

/- Robert Price introduced the sequence. Colin Barker conjectured the formulas.
   https://oeis.org/A281214 -/

namespace G

open Problem PowerSeries

private def R (x y : ℤ) : ℕ := x.natAbs + y.natAbs

private def P (n r : ℕ) : Prop :=
  r ≤ n ∧ if n % 2 = 0 then r % 4 = n % 4 else r % 2 = 1 ∨ r % 4 = (n - 1) % 4

private instance (n r : ℕ) : Decidable (P n r) := by
  unfold P
  infer_instance

private theorem rp (x y : ℤ) :
    R (x + 1) y = if 0 ≤ x then R x y + 1 else R x y - 1 := by
  unfold R
  split_ifs with hx
  · have h := Int.natAbs_of_nonneg hx
    have h' := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    omega
  · have h := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have h' := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    omega

private theorem rm (x y : ℤ) :
    R (x - 1) y = if x ≤ 0 then R x y + 1 else R x y - 1 := by
  have h := rp (-x) y
  rw [show -x + 1 = -(x - 1) by omega] at h
  simpa only [R, Int.natAbs_neg, neg_nonneg] using h

private theorem yp (x y : ℤ) :
    R x (y + 1) = if 0 ≤ y then R x y + 1 else R x y - 1 := by
  simpa [R, Nat.add_comm] using rp y x

private theorem ym (x y : ℤ) :
    R x (y - 1) = if y ≤ 0 then R x y + 1 else R x y - 1 := by
  simpa [R, Nat.add_comm] using rm y x

private theorem near (n : ℕ) (x y : ℤ) :
    (decide (P n (R (x - 1) y)) || decide (P n (R (x + 1) y)) ||
      decide (P n (R x (y - 1))) || decide (P n (R x (y + 1)))) =
    decide (P n (R x y + 1) ∨ (0 < R x y ∧ P n (R x y - 1))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, rm, rp, ym, yp]
  by_cases hr : R x y = 0
  · have hz : x = 0 ∧ y = 0 := by simpa [R] using hr
    obtain ⟨rfl, rfl⟩ := hz
    simp [R]
  · have hp : 0 < R x y := by omega
    have hz : ¬ (x = 0 ∧ y = 0) := by
      intro h
      obtain ⟨rfl, rfl⟩ := h
      exact hr (by decide)
    simp only [hp, true_and]
    split_ifs <;> first | tauto | omega

private theorem rule : ∀ c d e f g : Bool,
    (342 : ℕ).testBit (c.toNat + 2 * (d.toNat + e.toNat + f.toNat + g.toNat)) =
      Bool.xor c (d || e || f || g) := by decide

set_option maxHeartbeats 800000 in
private theorem ps (n r : ℕ) :
    Bool.xor (decide (P n r))
      (decide (P n (r + 1) ∨ (0 < r ∧ P n (r - 1)))) =
      decide (P (n + 1) r) := by
  by_cases hc : P n r <;>
    by_cases hnear : P n (r + 1) ∨ (0 < r ∧ P n (r - 1)) <;>
    simp [hc, hnear, Bool.xor] <;> unfold P at * <;> split_ifs at * <;> omega

private theorem sp (n : ℕ) (x y : ℤ) :
    state n x y = decide (P n (R x y)) := by
  induction n generalizing x y with
  | zero =>
      apply Bool.eq_iff_iff.mpr
      simp [state, P, R]
      intro hx hy
      simp [hx, hy]
  | succ n ih =>
      rw [state, rule]
      simp only [ih]
      rw [near, ps]

private theorem shift (n k : ℕ) : P (n + 2) (k + 2) ↔ P n k := by
  unfold P
  split_ifs <;> omega

private theorem small (n k : ℕ) (hk : k ≤ 1) :
    P (n + 6) k ↔ P (n + 2) k := by
  unfold P
  split_ifs <;> omega

private def low (n : ℕ) : ℕ :=
  (if P n 0 then 1 else 0) + (if P n 1 then 10 else 0)

private theorem digits (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), if P n k then 10 ^ k else 0 := by
  unfold a
  have hr (k : ℕ) : R (-(k : ℤ)) 0 = k := by simp [R]
  simp [sp, hr]

private theorem step (n : ℕ) : a (n + 2) = 100 * a n + low (n + 2) := by
  rw [digits (n + 2), digits n, Finset.sum_range_succ', Finset.sum_range_succ']
  have hterm (k : ℕ) : (if P (n+2) (k+2) then (10:ℕ)^(k+2) else 0) =
      100 * (if P n k then 10^k else 0) := by
    simp only [shift, pow_add]
    split <;> ring
  simp only [hterm, ← Finset.mul_sum]
  norm_num [low, Nat.add_assoc]
  exact Nat.add_comm _ _

private theorem recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 100 * a (n - 2) + a (n - 4) - 100 * a (n - 6) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ n by omega)
  simp only [Nat.add_sub_cancel, show k+6-2 = k+4 by omega, show k+6-4 = k+2 by omega]
  rw [step (k+4), step k]
  change ((100 * a (k+4) + low (k+6) : ℕ) : ℤ) = _
  simp [low, small k 0 (by decide), small k 1 (by decide)]
  ring

private theorem gf :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) *
      (1 + X ^ 2)) = 1 + 11 * X + 10 * X ^ 3 := by
  let A : ℤ⟦X⟧ := mk (fun n => (a n : ℤ))
  have hC (k : ℕ) : C (k : ℤ) = (k : ℤ⟦X⟧) := map_natCast C k
  change A * _ = _
  have heq : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2)) =
      A - C 100 * (X ^ 2 * A) - X ^ 4 * A + C 100 * (X ^ 6 * A) := by
    rw [show C (100:ℤ) = (100:ℤ⟦X⟧) from hC 100]
    ring
  have h₁ : C (10:ℤ) = (10:ℤ⟦X⟧) := hC 10
  have h₂ : C (11:ℤ) = (11:ℤ⟦X⟧) := hC 11
  rw [heq, ← h₁, ← h₂]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X, coeff_one, coeff_X_pow, A, coeff_mk]
  by_cases hn : 5 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 3 by omega), mul_zero, add_zero]
    linarith [recurrence n hn]
  · interval_cases n <;> norm_num [digits, Finset.sum_range_succ, P]

end G

open G in
theorem solution :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 100 * a (n - 2) + a (n - 4) - 100 * a (n - 6)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2)) =
      1 + 11 * X + 10 * X ^ 3 :=
  ⟨recurrence, gf⟩
