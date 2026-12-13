-- Prove2me | solution 1 for JezernikReineke2026.fib_condition_fails
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:09:34.974021+00:00
-- url     : https://prove2.me/submissions/a87fb1bc-02d9-4c3a-b66a-2d6a50daf353

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib (2 * j) : ℝ) * Int.fract (epsOpt 2 * Nat.fib (2 * j)) ≤ 1 / Real.sqrt 5 := by
  have cas : ∀ n : ℕ, (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
        rw [show n + 3 = (n + 1) + 2 from rfl, Nat.fib_add_two]; push_cast; ring
      have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib n := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring,
        show ((-1:ℤ)) ^ (n + 2) = -(-1) ^ (n + 1) by ring, ← ih, h1, h2]
      ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs3 : Real.sqrt 5 < 3 := by nlinarith
  have hs2 : 2 < Real.sqrt 5 := by nlinarith
  have he : epsOpt 2 = (3 - Real.sqrt 5) / 2 := by
    unfold epsOpt; norm_num
  have hi : (epsOpt 2)⁻¹ = (3 + Real.sqrt 5) / 2 := by
    rw [he, inv_div, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : 2 * (i + 1) = 2 * i + 2 := by ring
  have e3 : 2 * (i + 1) - 2 = 2 * i := by omega
  rw [e1]
  have c := cas (2 * i)
  have hp : ((-1 : ℤ)) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [hp] at c
  have hfZ : (Nat.fib (2 * i + 2) : ℤ) = Nat.fib (2 * i + 1) + Nat.fib (2 * i) := by
    rw [Nat.fib_add_two]; push_cast; ring
  have c' : ((Nat.fib (2 * i + 2) : ℝ)) * Nat.fib (2 * i) - (Nat.fib (2 * i + 1) : ℝ) ^ 2 = -1 := by
    exact_mod_cast c
  have hfR : (Nat.fib (2 * i + 2) : ℝ) = Nat.fib (2 * i + 1) + Nat.fib (2 * i) := by
    exact_mod_cast hfZ
  set F : ℝ := (Nat.fib (2 * i + 2) : ℝ) with hF
  set G : ℝ := (Nat.fib (2 * i) : ℝ) with hG
  set H : ℝ := (Nat.fib (2 * i + 1) : ℝ) with hH
  have hcas : F ^ 2 + G ^ 2 - 3 * F * G = 1 := by
    rw [hfR] at c' ⊢; linear_combination (-1 : ℝ) * c'
  have hG0 : 0 ≤ G := Nat.cast_nonneg _
  have hH1 : 1 ≤ H := by
    rw [hH]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hGF : G ≤ F := by rw [hfR]; linarith
  have hF1 : 1 ≤ F := by rw [hfR]; linarith
  have hprod : (epsOpt 2 * F - G) * ((epsOpt 2)⁻¹ * F - G) = 1 := by
    rw [hi, he]; nlinarith [hcas]
  have hb : 1 < (epsOpt 2)⁻¹ * F - G := by rw [hi]; nlinarith
  have hpos : 0 < epsOpt 2 * F - G := by
    by_contra hc; push Not at hc; nlinarith
  have hlt : epsOpt 2 * F - G < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have hfr : Int.fract (epsOpt 2 * F) = epsOpt 2 * F - G := by
    rw [Int.fract, show ⌊epsOpt 2 * F⌋ = (Nat.fib (2 * i) : ℤ) from ?_]
    · push_cast; rfl
    · rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [hfr]
  have hs5 : 0 < Real.sqrt 5 := by linarith
  rw [le_div_iff₀ hs5]
  have hy : (epsOpt 2)⁻¹ * F - G - Real.sqrt 5 * F = epsOpt 2 * F - G := by rw [hi, he]; ring
  nlinarith [mul_pos hpos hpos]


