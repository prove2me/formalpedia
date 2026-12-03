-- Prove2me | solution 1 for HWMaskLeak.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:09:26.5425+00:00
-- url     : https://prove2.me/submissions/91e1d9db-5247-47d0-99db-4d7e35dd0778

import Mathlib
import Definitions.hex_81.hex_2e.Def_HWMaskLeak_fullRange

open Polynomial

namespace HWMaskLeakSol

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ y ∈ Finset.range (2 * m), f y = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

lemma digsum_even (y : ℕ) : (Nat.digits 2 (2 * y)).sum = (Nat.digits 2 y).sum := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : (2 * y) % 2 = 0 := by omega
    have h2 : (2 * y) / 2 = y := by omega
    rw [h1, h2, List.sum_cons, zero_add]

lemma digsum_odd (y : ℕ) : (Nat.digits 2 (2 * y + 1)).sum = (Nat.digits 2 y).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * y + 1) % 2 = 1 := by omega
  have h2 : (2 * y + 1) / 2 = y := by omega
  rw [h1, h2, List.sum_cons, add_comm]

lemma poly_id (n N : ℕ) [NeZero N] (t : ZMod N) :
    ∑ y ∈ Finset.range (2 ^ n),
        X ^ (Nat.digits 2 y).sum * C (ZMod.stdAddChar (-((y : ZMod N) * t))) =
      ∏ j ∈ Finset.range n, (1 + X * C (ZMod.stdAddChar (-((2 : ZMod N) ^ j * t)))) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hp : ∀ j : ℕ, (2 : ZMod N) ^ (j + 1) * t = 2 ^ j * (2 * t) := fun j => by ring
    rw [Finset.prod_range_succ']
    simp_rw [hp]
    rw [← ih (2 * t), pow_succ', sum_range_two_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [digsum_even, digsum_odd]
    have h1 : -(((2 * y : ℕ) : ZMod N) * t) = -((y : ZMod N) * (2 * t)) := by push_cast; ring
    have h2 : -(((2 * y + 1 : ℕ) : ZMod N) * t) = -((y : ZMod N) * (2 * t)) + -t := by
      push_cast; ring
    rw [h1, h2, AddChar.map_add_eq_mul, C_mul, pow_zero, one_mul, pow_succ]
    ring

end HWMaskLeakSol

open HWMaskLeakSol in
theorem solution (n N : ℕ) [NeZero N] (w : ℕ) (t : ZMod N) :
    (N : ℂ) * HWMaskLeak.fullRangeHat n N w t =
      (∏ j ∈ Finset.range n, (1 + X * C (ZMod.stdAddChar (-((2 : ZMod N) ^ j * t))))).coeff w := by
  rw [← poly_id, finsetSum_coeff]
  simp_rw [coeff_X_pow_mul', coeff_C]
  unfold HWMaskLeak.fullRangeHat HWMaskLeak.fhat HWMaskLeak.fullRange
  rw [← mul_assoc, mul_one_div_cancel (by exact_mod_cast NeZero.ne N), one_mul]
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, one_mul]
  have hR : ∀ y : ℕ, (if (Nat.digits 2 y).sum ≤ w then
      (if w - (Nat.digits 2 y).sum = 0 then ZMod.stdAddChar (-((y : ZMod N) * t)) else 0) else (0 : ℂ))
      = if (Nat.digits 2 y).sum = w then ZMod.stdAddChar (-((y : ZMod N) * t)) else 0 := by
    intro y; split_ifs <;> first | rfl | omega
  simp_rw [hR, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise _ (fun y : ℕ => (y : ZMod N))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr (by ext y; simp [and_comm]) fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2.2]
