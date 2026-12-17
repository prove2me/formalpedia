-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a208114
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:04.254484+00:00
-- url     : https://prove2.me/submissions/f566da9a-6bf9-43f5-a9aa-88c66f5c47b1

import Mathlib
import Definitions.hex_01.hex_cf.Def_Sublemma_Rem_oeis_a208114

set_option autoImplicit false

open Problem
open PowerSeries

open Nat Finset Fin Fintype
namespace P
open Problem

abbrev R := Fin 4 → Fin 2
abbrev g (r : R) : Prop := ∀ j : Fin 2, r ⟨j, by omega⟩ ≠ 0 ∨ r ⟨j + 2, by omega⟩ ≠ 0
abbrev bw (s r : R) : Prop := ∀ j, s j ≤ r j

def F : ℕ → R → R → ℤ
  | 0, _, _ => 1
  | n + 1, u, v => ∑ s, if g s ∧ bw s u then F n v s else 0

def Cn {n : ℕ} (u v : R) (w : Fin n → R) : Prop :=
  (∀ i, g (w i)) ∧ (∀ i j : Fin n, j.val = i + 2 → bw (w j) (w i)) ∧
  (∀ i : Fin n, i.val = 0 → bw (w i) u) ∧ ∀ i : Fin n, i.val = 1 → bw (w i) v

lemma avoids_iff {n : ℕ} (w : Fin n → R) : avoids w = true ↔ Cn 1 1 w := by
  have hp (x y z : Fin 2) : ((x.val, y.val, z.val) ≠ (0, 0, 0) ∧ (x.val, y.val, z.val) ≠ (0, 1, 0) ↔
      x ≠ 0 ∨ z ≠ 0) ∧ ((x.val, y.val, z.val) ≠ (0, 0, 1) ∧ (x.val, y.val, z.val) ≠ (0, 1, 1) ↔
      z ≤ x) := by decide +revert
  have ht (x : Fin 2) : x ≤ 1 := le_last x
  simp only [avoids, decide_eq_true_eq]
  simp only [Problem.get, Cn, bw, Pi.one_apply, ht, implies_true, and_true]
  apply and_congr
  · constructor
    · intro h i t
      have p := h i.val i.isLt t.val (by omega)
      apply ((hp _ (w i ⟨t.val+1, by omega⟩) _).1).mp
      simpa only [i.isLt, show t.val < 4 by omega,
        show t.val + 1 < 4 by omega, show t.val + 2 < 4 by omega,
        and_true, dite_true, Fin.eta] using p
    · intro h i hi j hj
      have p := h ⟨i, hi⟩ ⟨j, by omega⟩
      simpa only [hi, show j < 4 by omega,
        show j+1 < 4 by omega, show j+2 < 4 by omega, and_true, dite_true]
        using ((hp _ (w ⟨i,hi⟩ ⟨j+1,by omega⟩) _).1).mpr p
  · constructor
    · intro h i j hij c
      have h1 : i.val+1 < n := by omega
      have h2 : i.val+2 < n := by omega
      have p := h i.val (by omega) c.val c.isLt
      have hj' : (⟨i.val+2,h2⟩ : Fin n) = j := Fin.ext hij.symm
      simp only [i.isLt, h1, h2, c.isLt, and_true, dite_true, Fin.eta, hj'] at p
      exact ((hp _ _ _).2).mp p
    · intro h k hk c hc
      have h0 : k < n := by omega
      have h1 : k+1 < n := by omega
      have h2 : k+2 < n := by omega
      have p := h ⟨k,h0⟩ ⟨k+2,h2⟩ rfl ⟨c,hc⟩
      simp only [h0, h1, h2, hc, and_true, dite_true]
      exact ((hp _ _ _).2).mpr p

open Classical in
lemma words (n : ℕ) (u v : R) :
    (∑ w : Fin n → R, if Cn u v w then 1 else 0 : ℤ) = F n u v := by
  induction n generalizing u v with
  | zero => simp [Cn, F]
  | succ n ih =>
    rw [← (consEquiv _).sum_comp, sum_prod_type]
    have (s) (w : Fin n → R) : Cn u v (cons s w : Fin (n + 1) → R) ↔
        (g s ∧ bw s u) ∧ Cn v s w := by
      simp [Cn, forall_fin_succ]; aesop
    simp only [consEquiv, Equiv.coe_fn_mk, this, ite_and, sum_ite_irrel,
      sum_const_zero, ih, F]

def G : ℕ → R → ℤ
  | 0, _ => 1
  | n + 1, r => ∑ s, if g s ∧ bw s r then G n s else 0

lemma Crec (n : ℕ) (r : R) : G (n + 4) r = 3 * G (n + 3) r - 3 * G (n + 2) r + G (n + 1) r := by
  induction n generalizing r with
  | zero => revert r; decide +kernel
  | succ n ih =>
    rw [G, G, G, G]
    simp only [ih, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring

lemma Cf (n : ℕ) : G n 1 = (2 * n + 1 : ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 | 1 | 2 | 3 => decide +kernel
  | k + 4 => rw [Crec, ih, ih, ih] <;> try omega
             push_cast; ring

lemma split (k : ℕ) : (∀ u v, F (2 * k) u v = G k u * G k v) ∧
    ∀ u v, F (2 * k + 1) u v = G (k + 1) u * G k v := by
  have step (n i j) (ih : ∀ u v, F n u v = G i u * G j v) (u v : R) :
      F (n + 1) u v = G (j + 1) u * G i v := by
    simp [F, ih, G, mul_sum, mul_comm]
  induction k with
  | zero => exact ⟨fun _ _ => rfl, step 0 0 0 fun _ _ => rfl⟩
  | succ k ih =>
    have := step _ _ _ ih.2
    exact ⟨this, step _ _ _ this⟩

lemma AF (n : ℕ) (h : 1 ≤ n) :
    (a n : ℚ) = if n % 2 = 0 then ((n : ℚ) + 1) ^ 4 else (n : ℚ) ^ 2 * ((n : ℚ) + 2) ^ 2 := by
  have e : a n = F n 1 1 := by
    classical
    rw [a, card_filter, cast_sum]
    push_cast
    simp only [avoids_iff]
    convert words n 1 1
  obtain ⟨k, rfl | rfl⟩ := even_or_odd' n <;>
    simp [e, (split k).1, (split k).2, Cf, mul_mod_right, add_mod] <;> ring

end P

open P Problem PowerSeries in
theorem solution :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 5 * (1 + X) ^ 3 : PowerSeries ℚ) = X * (9 + 63 * X + 45 * X ^ 2 + 67 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7)) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → (a n : ℚ) = (n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → (a n : ℚ) = (n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 4 * (n : ℚ) ^ 2) := by
  refine ⟨?_, fun n h e => ?_, fun n h o => ?_⟩
  · ext n
    rw [show ((1 - X) ^ 5 * (1 + X) ^ 3 : ℚ⟦X⟧) = 1 - X ^ 1 * C 2 - X ^ 2 * C 2 + X ^ 3 * C 6 -
      X ^ 5 * C 6 + X ^ 6 * C 2 + X ^ 7 * C 2 - X ^ 8 by simp only [map_ofNat]; ring,
      show (X * (9 + 63 * X + 45 * X ^ 2 + 67 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7) : ℚ⟦X⟧) =
      X ^ 1 * C 9 + X ^ 2 * C 63 + X ^ 3 * C 45 + X ^ 4 * C 67 + X ^ 5 * C 11 - X ^ 6 * C 3 - X ^ 7 +
      X ^ 8 by simp only [map_ofNat]; ring]
    simp only [mul_add, mul_sub, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
      mul_one, coeff_mk, coeff_X_pow]
    rcases le_or_gt n 8 with h | h
    · interval_cases n <;> norm_num [AF]
    · by_cases n % 2 = 0 <;> simp (disch := omega) only [if_pos, if_neg, AF, cast_sub] <;>
        push_cast <;> ring
  · rw [AF n h, if_pos (even_iff.1 e)]; ring
  · rw [AF n h, if_neg (by simp [odd_iff.1 o])]; ring
