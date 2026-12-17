-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a243516
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:10.734334+00:00
-- url     : https://prove2.me/submissions/d187791e-2774-4f14-88dd-8518d11e7091

import Mathlib.RingTheory.PowerSeries.Basic
import Definitions.hex_80.hex_2c.Def_Sublemma_Rem_oeis_a243516

set_option autoImplicit false

open Problem
open PowerSeries

namespace A243516

open Problem PowerSeries

private abbrev adm (s : WordState) := s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)

private def tr : ℕ → List ℕ
  | 0 => [0, 1] | 1 => [2] | 2 => [2, 3] | 3 => [3, 3, 4] | 4 => [4, 4, 4, 5]
  | 5 => [5, 5, 5, 5, 6] | _ => [6, 6, 6, 6, 6, 6]

private def cnt : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, c => ((tr c).map (cnt k)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem tf : ∀ s : WordState, adm s → (allowed s).map (fun z => min (advance s z).1.val 6)
    = tr (min s.1.val 6) ∧ ∀ z ∈ allowed s, adm (advance s z) := by
  decide

private theorem len (k : ℕ) (s : WordState) (h : adm s) :
    (suffixes s k).length = cnt k (min s.1.val 6) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, cnt, ← (tf s h).1, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => ih _ ((tf s h).2 z hz))

private theorem cf (k : ℕ) : cnt k 6 = 6 ^ k ∧ 2 * cnt k 5 = 6 ^ k + 4 ^ k ∧
    6 * cnt k 4 = 6 ^ k + 3 * 4 ^ k + 2 * 3 ^ k ∧
    24 * cnt k 3 = 6 ^ k + 6 * 4 ^ k + 8 * 3 ^ k + 9 * 2 ^ k ∧
    120 * cnt k 2 = 6 ^ k + 10 * 4 ^ k + 20 * 3 ^ k + 45 * 2 ^ k + 44 ∧
    1800 * cnt (k + 1) 0 = 2722 + 675 * 2 ^ k + 50 * 4 ^ k + 150 * 3 ^ k + 3 * 6 ^ k + 660 * k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [cnt, tr, List.map, List.sum_cons, List.sum_nil, pow_succ] at ih ⊢
    omega

private theorem cl (n : ℕ) : 1800 * a (n + 1) =
    2722 + 675 * 2 ^ (n + 1) + 50 * 4 ^ (n + 1) + 150 * 3 ^ (n + 1) + 3 * 6 ^ (n + 1) + 660 * (n + 1) := by
  rw [a, if_neg (by omega), len _ _ (by decide)]
  exact_mod_cast (cf _).2.2.2.2.2

theorem solve : (((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n)) := by
  refine ⟨?_, fun n hn => ?_⟩
  · have h := fun n => congrArg (Nat.cast (R := ℤ)) (cl n)
    push_cast at h
    ext n
    rw [show ((1 : ℤ⟦X⟧) - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) =
      1 - C 17 * X ^ 1 + C 111 * X ^ 2 - C 355 * X ^ 3 + C 584 * X ^ 4 - C 468 * X ^ 5 + C 144 * X ^ 6
      by norm_num; ring, show (X : ℤ⟦X⟧) * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5) =
      C 3 * X ^ 1 - C 46 * X ^ 2 + C 258 * X ^ 3 - C 655 * X ^ 4 + C 739 * X ^ 5 - C 288 * X ^ 6 by norm_num; ring]
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    rcases n with _|_|_|_|_|_|_|n <;> simp [show a 0 = 0 from rfl, -CharP.cast_eq_zero]
    iterate 6 norm_num at *; omega
    have := h n; have := h (n + 1); have := h (n + 2); have := h (n + 3); have := h (n + 4); have := h (n + 5)
    have := h (n + 6)
    simp only [pow_succ, add_assoc, Nat.reduceAdd] at *
    omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [cl]
    ring_nf
    simp only [pow_mul', ← mul_pow]
    ring

end A243516

theorem solution :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n) := A243516.solve
