-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a183644
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:30.864605+00:00
-- url     : https://prove2.me/submissions/7d1bd067-4e2f-426c-b8f0-7c390489394d

import Mathlib
import Definitions.hex_80.hex_e5.Def_Sublemma_Rem_oeis_a183644

set_option autoImplicit false

open Problem

open Problem PowerSeries Finset

abbrev R := Fin 2 → Fin 5

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

def F (n : ℕ) (s : R) : ℕ := ∑ x : Fin (n + 1) → R, if (∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)) ∧ x 0 = s then 1 else 0

def c (s : R) : ℕ := #{t | BlockOK s t}

theorem F_eq (n : ℕ) : ∀ s, F n s = c s ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro s
    have h : ∀ t, BlockOK s t → c t = c s := by revert s; decide
    trans ∑ t with BlockOK s t, F n t
    · rw [F, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, sum_comm]
      simp only [F, Fin.forall_fin_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.castSucc_zero, and_comm (b := _ = s), ite_and, sum_ite_eq', mem_univ, if_true]
      rw [sum_comm]
      simp
      simp only [← ite_and, and_comm]
    rw [sum_congr rfl fun t ht => by rw [ih, h t (mem_filter.1 ht).2], sum_const, pow_succ']
    rfl

theorem a_closed (n : ℕ) : a n = 2 + 4 * 2 ^ n + 6 * 3 ^ n + 8 * 4 ^ n + 5 * 5 ^ n := by
  have h := congrArg (fun m => (m.map (· ^ n)).sum) (show univ.val.map c = {1,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,5} by decide +kernel)
  have e : ∑ s, F n s = a n := by
    rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
    simp only [F]
    rw [sum_comm]
    simp [ite_and]
  simp only [Multiset.map_map, sum_map_val, Function.comp_def] at h
  rw [← e]
  simp only [F_eq, h, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, one_pow]
  ring

theorem solution :
    (∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 15 * a (n - 1) - 85 * a (n - 2) + 225 * a (n - 3) -
      274 * a (n - 4) + 120 * a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 ^ (3 + 2 * n) + 2 * 3 ^ (1 + n) + 5 ^ (1 + n)) := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [a_closed]
    ring
  · rw [G, eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) : ℚ⟦X⟧) = 1 - X ^ 1 * C 15 + X ^ 2 * C 85 - X ^ 3 * C 225 + X ^ 4 * C 274 - X ^ 5 * C 120 by simp only [map_ofNat]; ring,
      show (X * (85 - 950 * X + 3683 * X ^ 2 - 5770 * X ^ 3 + 3000 * X ^ 4) : ℚ⟦X⟧) = X ^ 1 * C 85 - X ^ 2 * C 950 + X ^ 3 * C 3683 - X ^ 4 * C 5770 + X ^ 5 * C 3000 by simp only [map_ofNat]; ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    by_cases hn : n ≤ 5
    · interval_cases n <;> norm_num [a_closed]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
      simp [a_closed]
      ring
  · rw [a_closed, pow_add 2 3, pow_mul]
    ring
