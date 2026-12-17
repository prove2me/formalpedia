-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a357733
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:04.401681+00:00
-- url     : https://prove2.me/submissions/c927cf34-1c4a-4990-b89f-3271d2a1884b

import Mathlib
import Definitions.hex_1d.hex_3d.Def_Sublemma_Rem_oeis_a357733

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.A357733proof

open Problem PowerSeries

def X' (t : ℕ) : ℤ := (pell (2 * t + 1)).1
def Y' (t : ℕ) : ℤ := (pell (2 * t + 1)).2
def P' (t : ℕ) : ℤ := X' t * Y' t

lemma XY_succ (t : ℕ) : X' (t + 1) = 7 * X' t + 12 * Y' t ∧ Y' (t + 1) = 4 * X' t + 7 * Y' t := by
  unfold X' Y'
  rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, pell, pell]
  constructor <;> ring

lemma Xrec (t : ℕ) : X' (t + 2) = 14 * X' (t + 1) - X' t := by
  obtain ⟨h1, h2⟩ := XY_succ (t + 1)
  obtain ⟨h3, h4⟩ := XY_succ t
  rw [h1, h3, h4]; ring

lemma Prec (t : ℕ) : P' (t + 2) = 194 * P' (t + 1) - P' t := by
  unfold P'
  obtain ⟨h1, h2⟩ := XY_succ (t + 1)
  obtain ⟨h3, h4⟩ := XY_succ t
  rw [h1, h2, h3, h4]; ring

lemma F (t : ℕ) : 4 * side (2 * t + 1) = 3 * P' t - X' t ∧ 4 * side (2 * t + 2) = 3 * P' t + X' t := by
  have : X' t % 4 = 2 ∧ Y' t % 2 = 1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [(XY_succ t).1, (XY_succ t).2]; omega
  unfold X' Y' at this
  obtain ⟨a, ha⟩ : ∃ a, (pell (2 * t + 1)).1 = 4 * a + 2 := ⟨(pell (2 * t + 1)).1 / 4, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, (pell (2 * t + 1)).2 = 2 * b + 1 := ⟨(pell (2 * t + 1)).2 / 2, by omega⟩
  simp only [side, P', X', Y', ha, hb, show 2 * t / 2 = t by omega, show (2 * t + 1) / 2 = t by omega,
    show (2 * t + 1) % 2 = 1 by omega]
  simp
  constructor <;> ring_nf <;> omega

lemma rec_side (n : ℕ) (hn : 8 < n) :
    side n = 208*side (n-2) - 2718*side (n-4) + 208*side (n-6) - side (n-8) := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 9 ∨ n = 2 * t + 10 := ⟨(n - 9) / 2, by omega⟩ <;>
  refine mul_left_cancel₀ four_ne_zero ?_
  · exact (by linear_combination (F (t+4)).1 - 208 * (F (t+3)).1 + 2718 * (F (t+2)).1 - 208 * (F (t+1)).1
      + (F t).1 + 3 * (Prec (t + 2) - 14 * Prec (t + 1) + Prec t) - (Xrec (t + 2) - 194 * Xrec (t + 1) + Xrec t) :
      4 * side (2*(t+4)+1) = 4 * (208*side (2*(t+3)+1) - 2718*side (2*(t+2)+1) + 208*side (2*(t+1)+1) - side (2*t+1)))
  · exact (by linear_combination (F (t+4)).2 - 208 * (F (t+3)).2 + 2718 * (F (t+2)).2 - 208 * (F (t+1)).2
      + (F t).2 + 3 * (Prec (t + 2) - 14 * Prec (t + 1) + Prec t) + (Xrec (t + 2) - 194 * Xrec (t + 1) + Xrec t) :
      4 * side (2*(t+4)+2) = 4 * (208*side (2*(t+3)+2) - 2718*side (2*(t+2)+2) + 208*side (2*(t+1)+2) - side (2*t+2)))

lemma gf : mk side * ((X^2+4*X+1)*(X^2-4*X+1)*(X^2-14*X+1)*(X^2+14*X+1) : PowerSeries ℤ) =
    X*(1+X)*(X^6+X^5+77*X^4-194*X^3+77*X^2+X+1) := by
  rw [show mk side * ((X^2+4*X+1)*(X^2-4*X+1)*(X^2-14*X+1)*(X^2+14*X+1) : PowerSeries ℤ) =
      mk side - C 208 * (X ^ 2 * mk side) + C 2718 * (X ^ 4 * mk side) - C 208 * (X ^ 6 * mk side)
        + X ^ 8 * mk side by simp only [map_ofNat]; ring,
    show (X*(1+X)*(X^6+X^5+77*X^4-194*X^3+77*X^2+X+1) : PowerSeries ℤ) =
      X ^ 1 + C 2 * X ^ 2 + C 78 * X ^ 3 - C 117 * X ^ 4 - C 117 * X ^ 5 + C 78 * X ^ 6
        + C 2 * X ^ 7 + X ^ 8 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have r := rec_side (m + 9) (by omega)
    simp at r ⊢
    linear_combination r

end OMA.A357733proof

theorem solution : Statement := ⟨OMA.A357733proof.rec_side, OMA.A357733proof.gf⟩
