-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a126477
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:50.16211+00:00
-- url     : https://prove2.me/submissions/e7537a65-23d2-429e-b466-835b99e9d361

import Mathlib
import Definitions.hex_67.hex_26.Def_Sublemma_Rem_oeis_a126477

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.B
open Problem Finset PowerSeries

abbrev D := Fin 9
def w (n) (p : D) (x : Fin n → D) := ∀ i : Fin n, close ((Fin.cons p x : Fin (n+1) → D) i.castSucc) (x i)
instance (n p x) : Decidable (w n p x) := by unfold w; infer_instance
abbrev W n p := {x // w n p x}

theorem cw (n p d) (x : Fin n → D) : w (n+1) p (Fin.cons d x) ↔ close p d ∧ w n d x := by
  simp only [w, Fin.forall_fin_succ]; rfl

def sp (n) (p : D) : W (n+1) p ≃ Σ d : {d // close p d}, W n d where
  toFun z := have h := (cw n p (z.1 0) (Fin.tail z.1)).1 (by rw [Fin.cons_self_tail]; exact z.2)
    ⟨⟨_, h.1⟩, _, h.2⟩
  invFun z := ⟨_, (cw ..).2 ⟨z.1.2, z.2.2⟩⟩
  left_inv z := Subtype.ext (Fin.cons_self_tail _)
  right_inv _ := rfl

def c : ℕ → D → ℤ
  | 0, _ => 1
  | n+1, p => ∑ d : {d // close p d}, c n d

theorem pc (n p) : (Fintype.card (W n p) : ℤ) = c n p := by
  induction n generalizing p with
  | zero => revert p; decide +kernel
  | succ n ih => rw [Fintype.card_congr (sp n p), Fintype.card_sigma, Nat.cast_sum]; exact sum_congr rfl fun d _ => ih _

theorem st (n) (x : Fin (n+1) → D) :
    (∀ i j : Fin (n+1), (j : ℕ) = i + 1 → close (x i) (x j)) ↔ w n (x 0) (Fin.tail x) := by
  rw [w, Fin.cons_self_tail]
  refine ⟨fun h i => h _ _ rfl, fun h i j e => ?_⟩
  convert h ⟨i, by omega⟩ using 2 <;> first | rfl | exact congrArg x (Fin.ext e)

theorem ct (n) : (a (n+1) : ℤ) = ∑ d, c n d := by
  have h := Fintype.card_congr ((Equiv.subtypeEquivRight (st n)).trans
    { toFun z := ⟨z.1 0, _, z.2⟩, invFun z := ⟨Fin.cons z.1 z.2.1, by simpa using z.2.2⟩,
      left_inv z := Subtype.ext (Fin.cons_self_tail _), right_inv _ := rfl : {x : Fin (n+1) → D // w n (x 0) (Fin.tail x)} ≃ Σ d, W n d })
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  rw [a, h, Nat.cast_sum]; exact sum_congr rfl fun d _ => pc n d

theorem vr (n p) : c (n+4) p = 7 * c (n+3) p - 6 * c (n+2) p - 2 * c (n+1) p + 2 * c n p := by
  induction n generalizing p with
  | zero => revert p; decide +kernel
  | succ n ih =>
    have t (k : ℕ) : c (k+1) p = ∑ d : {d // close p d}, c k d := rfl
    rw [t (n+4), t (n+3), t (n+2), t (n+1), t n]; simp only [ih, sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem rc (n) (hn : 4 < n) : (a n : ℤ) = 7 * a (n - 1) - 6 * a (n - 2) - 2 * a (n - 3) + 2 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
  simp only [show m+5-1 = m+3+1 by omega, show m+5-2 = m+2+1 by omega, show m+5-3 = m+1+1 by omega,
    show m+5-4 = m+1 by omega, show m+5 = m+4+1 by omega, ct, vr, sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem gf : mk (fun n => (a n : ℚ)) * (1 - 7 * X + 6 * X ^ 2 + 2 * X ^ 3 - 2 * X ^ 4) =
    1 + 2 * X - 6 * X ^ 2 + 2 * X ^ 4 := by
  set S := mk fun n => (a n : ℚ)
  rw [show S * _ = S - (7:ℕ) • (S*X^1) + (6:ℕ) • (S*X^2) + (2:ℕ) • (S*X^3) - (2:ℕ) • (S*X^4) by simp only [nsmul_eq_mul]; ring,
    show (1 + 2*X - 6*X^2 + 2*X^4 : ℚ⟦X⟧) = X^0 + (2:ℕ) • X^1 - (6:ℕ) • X^2 + (2:ℕ) • X^4 by simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases h : 4 < n
  · have : (a n : ℚ) = 7 * a (n-1) - 6 * a (n-2) - 2 * a (n-3) + 2 * a (n-4) := by exact_mod_cast rc n h
    simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 4 by omega]
    linarith
  · have : (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 9 ∧ (a 2 : ℤ) = 51 ∧ (a 3 : ℤ) = 301 ∧ (a 4 : ℤ) = 1787 := by
      simp only [ct]; decide +kernel
    have : (a 0 : ℚ) = 1 ∧ (a 1 : ℚ) = 9 ∧ (a 2 : ℚ) = 51 ∧ (a 3 : ℚ) = 301 ∧ (a 4 : ℚ) = 1787 := by exact_mod_cast this
    interval_cases n <;> simp [this] <;> norm_num

end OMA.B

theorem solution :
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 7 * X + 6 * X ^ 2 + 2 * X ^ 3 - 2 * X ^ 4) =
      1 + 2 * X - 6 * X ^ 2 + 2 * X ^ 4) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 6 * a (n - 2) - 2 * a (n - 3) + 2 * a (n - 4)) := ⟨OMA.B.gf, OMA.B.rc⟩
