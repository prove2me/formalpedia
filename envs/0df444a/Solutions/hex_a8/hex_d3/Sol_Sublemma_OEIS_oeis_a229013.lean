-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a229013
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:03.077674+00:00
-- url     : https://prove2.me/submissions/1326fe0e-f31f-4df5-8b89-d308cfa8615e

import Mathlib
import Definitions.hex_77.hex_a0.Def_Sublemma_Rem_oeis_a229013

set_option autoImplicit false

open Problem
open PowerSeries

namespace MedianWindows

open Problem Finset PowerSeries

def Good (n x y z : ℕ) : Prop := x ≤ n ∧ y ≤ n ∧ z ≤ n ∧
  ¬(x = 0 ∧ y = 0) ∧ ¬(y = 0 ∧ z = 0) ∧ ¬(x = n ∧ y = n) ∧ ¬(y = n ∧ z = n) ∧ ¬(x = 0 ∧ z = n) ∧ ¬(x = n ∧ z = 0)

lemma mem_outputs {n x y z : ℕ} (hn : 0 < n) :
    (x,y,z) ∈ (univ.filter (NoAdjEq (n := n))).image medians ↔ Good n x y z := by
  simp only [mem_image, mem_filter, mem_univ, true_and, medians, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl, rfl⟩
    have := hv 0
    have := hv 1
    have := hv 2
    have := hv 3
    have := (v 0).2
    have := (v 1).2
    have := (v 2).2
    have := (v 3).2
    have := (v 4).2
    simp [Fin.ext_iff] at *
    unfold Good med3
    omega
  · intro hg
    have h : ∀ a b c d e : ℕ, a ≤ n → b ≤ n → c ≤ n → d ≤ n → e ≤ n → a ≠ b → b ≠ c → c ≠ d → d ≠ e →
        med3 a b c = x → med3 b c d = y → med3 c d e = z → ∃ v : Fin 5 → Fin (n+1), NoAdjEq v ∧ med3 (v 0) (v 1) (v 2) = x ∧ med3 (v 1) (v 2) (v 3) = y ∧ med3 (v 2) (v 3) (v 4) = z := by
      intro a b c d e _ _ _ _ _ _ _ _ _ _ _ _
      refine ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩, ⟨e, by omega⟩], fun i => ?_, by simp_all⟩
      fin_cases i <;> simp_all [Fin.ext_iff]
    unfold Good at hg
    rcases (by omega : (0 < x ∧ y < z) ∨ (x < n ∧ z < y) ∨ (0 < x ∧ 0 < y ∧ y < n ∧ z = y) ∨ (x = 0 ∧ 0 < y ∧ z < n) ∨ (x = n ∧ y < n ∧ 0 < z)) with h' | h' | h' | h' | h'
    · apply h x 0 n y z <;> first | omega | (simp [med3]; omega)
    · apply h x n 0 y z <;> first | omega | (simp [med3]; omega)
    · apply h x 0 n y 0 <;> first | omega | (simp [med3]; omega)
    · apply h 0 y 0 n z <;> first | omega | (simp [med3]; omega)
    · apply h n y n 0 z <;> first | omega | (simp [med3]; omega)


def pairs (n y : ℕ) : Finset (ℕ × ℕ) :=
  if y = 0 then Icc 1 n ×ˢ Icc 1 n
  else if y = n then range n ×ˢ range n
  else ((range (n+1) ×ˢ range (n+1)).erase (0,n)).erase (n,0)

theorem count {n : ℕ} (hn : 1 ≤ n) : (a n : ℤ) = n^3 + 3*n^2 - 3*n + 1 := by
  have e : a n = ∑ y ∈ range (n+1), #(pairs n y) := by
    rw [a, card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := range (n+1))]
    · refine sum_congr rfl fun y hy => ?_
      rw [← card_image_of_injective _ (f := fun p : ℕ × ℕ => (p.1,y,p.2)) (by intro ⟨a,b⟩ ⟨c,d⟩ h; simp_all)]
      congr
      ext ⟨x,b,z⟩
      rw [mem_range] at hy
      simp only [mem_filter, mem_outputs hn, mem_image, Prod.exists, Prod.mk.injEq, pairs]
      split_ifs <;> simp [Good] <;> omega
    · rintro ⟨x,y,z⟩ h
      simp [((mem_outputs hn).1 h).2.1]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [e, sum_range_succ, sum_range_succ', sum_congr rfl fun j hj => (show #(pairs (k+1) (j+1)) = k*k+4*k+2 by
    have := mem_range.1 hj
    rw [pairs, if_neg (by omega), if_neg (by omega), card_erase_of_mem (by simp), card_erase_of_mem (by simp)]
    simp [Nat.sub_sub]
    exact Nat.sub_eq_of_eq_add (by ring))]
  simp [pairs, sq]
  ring


theorem backward (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 4*a (n-1) - 6*a (n-2) + 4*a (n-3) - a (n-4) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
  simp [count]
  ring

theorem generating : mk (fun n => (a n : ℚ)) * (1-X)^4 = X*(2-X)*(1+4*X+X^2) := by
  have h (n) (h : 1 ≤ n) : (a n : ℚ) = n^3 + 3*n^2 - 3*n + 1 := by exact_mod_cast count h
  rw [show ((1:ℚ⟦X⟧) - X)^4 = 1 - X^1*C 4 + X^2*C 6 - X^3*C 4 + X^4 by simp only [map_ofNat]; ring,
    show (X*(2-X)*(1+4*X+X^2) : ℚ⟦X⟧) = X^1*C 2 + X^2*C 7 - X^3*C 2 - X^4 by simp only [map_ofNat]; ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  have : a 0 = 0 := by decide
  obtain hn | hn := le_or_gt n 4
  · have v : (a 1 : ℚ) = 2 ∧ (a 2 : ℚ) = 15 ∧ (a 3 : ℚ) = 46 ∧ (a 4 : ℚ) = 101 := by refine ⟨?_,?_,?_,?_⟩ <;> rw [h _ (by norm_num)] <;> norm_num
    interval_cases n <;> norm_num only [this, v] <;> norm_num
  · obtain ⟨j,rfl⟩ : ∃ j, n = j+5 := ⟨n-5, by omega⟩
    simp [h]
    ring

end MedianWindows

theorem solution :
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = n ^ 3 + 3 * n ^ 2 - 3 * n + 1) ∧
    mk (fun n => (a n : ℚ)) * (1 - X) ^ 4 = X * (2 - X) * (1 + 4 * X + X ^ 2) ∧
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) :=
  ⟨fun _ => MedianWindows.count, MedianWindows.generating, MedianWindows.backward⟩
