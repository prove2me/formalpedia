-- Prove2me | solution 1 for Sublemma.MO.mo_128399
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:27.520822+00:00
-- url     : https://prove2.me/submissions/927802d4-973c-46a5-82a0-2ad3f569f394

import Mathlib
import Definitions.hex_aa.hex_33.Def_Sublemma_Rem_mo_128399

set_option autoImplicit false

open Problem

open Problem

/-!
Proof idea.  With `S = 1` each term has the shape `t / (1 + t - b)`, and writing
`c = 1 - t - b >= 0`, `D = 1 + t - b = 2 t + c`, one has for every real `mu`
`t / D <= 1/2 - mu c + mu^2/2 c D` (the gap is `c (1 - mu D)^2 / (2 D)`).
For `f_1` (`mu = 1`) and `f_2` (`mu = 5/6`) the sum of these bounds is at most the value at the
equal distribution: for `f_1` it is an identity, for `f_2` the defect is
`25/72 * sum_v (d_v - 2/5)^2`, where the ten variables are the edges of `K_5`
(`x 0 .. x 9` = `01 02 12 03 13 23 04 14 24 34`), the numerators are the triangles and `d_v`
is the weighted degree of vertex `v`.
For `f_3` the variables are again the edges of `K_5` (`01 02 03 04 12 13 14 23 24 34`), the
denominator of the term of the edge `ab` equals `d_a + d_b`, and
`x_ab / (d_a + d_b) <= x_ab / (4 d_a) + x_ab / (4 d_b)`; summing over edges gives
`sum_v d_v / (4 d_v) <= 5/4`.
-/

-- Tangent-line and edge-split argument from the merged proof by @caa1982;
-- the side conditions are now discharged by `linarith` auto-params.
lemma key_mo128399 (t b μ : ℝ) (ht : 0 ≤ t := by linarith) (hb : 0 ≤ b := by linarith)
    (htb : t + b ≤ 1 := by linarith) :
    t / (1 + t - b) ≤ 1 / 2 - μ * (1 - t - b) + μ ^ 2 / 2 * ((1 - t - b) * (1 + t - b)) := by
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ 1 + t - b by linarith) with h | h
  · obtain rfl : t = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    norm_num
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - t - b by linarith) (sq_nonneg (1 - μ * (1 + t - b)))]

lemma key3_mo128399 (a b c e : ℝ) (ha : 0 ≤ a := by linarith) (hb : 0 ≤ b := by linarith)
    (hc : 0 ≤ c := by linarith) (he : 0 ≤ e := by linarith) (h : a + b + c + e ≤ 1 := by linarith) :
    (a + b + c) / (1 + a + b + c - e) ≤
      1 / 2 - 5 / 6 * (1 - (a + b + c) - e) + (5 / 6) ^ 2 / 2 * ((1 - (a + b + c) - e) * (1 + (a + b + c) - e)) := by
  rw [show (1:ℝ) + a + b + c - e = 1 + (a + b + c) - e by ring]
  exact key_mo128399 (a + b + c) e _

lemma half_mo128399 (xi p q y : ℝ) (hx : 0 ≤ xi := by linarith) (hp : xi ≤ p := by linarith)
    (hq : xi ≤ q := by linarith) (h : 1 + xi - y = p + q := by linarith) :
    xi / (1 + xi - y) ≤ xi * (1 / (4 * p)) + xi * (1 / (4 * q)) := by
  rw [h]
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0]; simp
  · have pp : 0 < p := by linarith
    have qq : 0 < q := by linarith
    have k : 1 / (p + q) ≤ 1 / (4 * p) + 1 / (4 * q) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p - q), mul_pos pp qq]
    calc xi / (p + q) = xi * (1 / (p + q)) := by ring
      _ ≤ xi * (1 / (4 * p) + 1 / (4 * q)) := mul_le_mul_of_nonneg_left k hx
      _ = _ := by ring

lemma vert_mo128399 (d : ℝ) : d * (1 / (4 * d)) ≤ 1 / 4 := by
  rcases eq_or_ne d 0 with h | h
  · rw [h]; norm_num
  · rw [show d * (1 / (4 * d)) = 1 / 4 by field_simp]

theorem solution :
    (∀ x : Fin 6 → ℝ, (∀ i, 0 ≤ x i) → x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 →
        f1 x ≤ f1 (fun _ => 1 / 6)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f2 x ≤ f2 (fun _ => 1 / 10)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f3 x ≤ f3 (fun _ => 1 / 10)) := by
  refine ⟨fun x hx hs => ?_, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4; have := hx 5
    simp only [f1]
    linarith [key_mo128399 (x 0) (x 5) 1, key_mo128399 (x 1) (x 4) 1, key_mo128399 (x 2) (x 3) 1,
      key_mo128399 (x 3) (x 2) 1, key_mo128399 (x 4) (x 1) 1, key_mo128399 (x 5) (x 0) 1]
  · have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
    have := hx 5; have := hx 6; have := hx 7; have := hx 8; have := hx 9
    simp only [f2]
    linarith [key3_mo128399 (x 0) (x 1) (x 2) (x 9), key3_mo128399 (x 0) (x 3) (x 4) (x 8),
      key3_mo128399 (x 1) (x 3) (x 5) (x 7), key3_mo128399 (x 2) (x 4) (x 5) (x 6),
      key3_mo128399 (x 0) (x 6) (x 7) (x 5), key3_mo128399 (x 1) (x 6) (x 8) (x 4),
      key3_mo128399 (x 2) (x 7) (x 8) (x 3), key3_mo128399 (x 3) (x 6) (x 9) (x 2),
      key3_mo128399 (x 4) (x 7) (x 9) (x 1), key3_mo128399 (x 5) (x 8) (x 9) (x 0),
      sq_nonneg (x 0 + x 1 + x 3 + x 6 - 2 / 5), sq_nonneg (x 0 + x 2 + x 4 + x 7 - 2 / 5),
      sq_nonneg (x 1 + x 2 + x 5 + x 8 - 2 / 5), sq_nonneg (x 3 + x 4 + x 5 + x 9 - 2 / 5),
      sq_nonneg (x 6 + x 7 + x 8 + x 9 - 2 / 5)]
  · have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
    have := hx 5; have := hx 6; have := hx 7; have := hx 8; have := hx 9
    simp only [f3]
    linarith [half_mo128399 (x 0) (x 0 + x 1 + x 2 + x 3) (x 0 + x 4 + x 5 + x 6) (x 7 + x 8 + x 9),
      half_mo128399 (x 1) (x 0 + x 1 + x 2 + x 3) (x 1 + x 4 + x 7 + x 8) (x 5 + x 6 + x 9),
      half_mo128399 (x 2) (x 0 + x 1 + x 2 + x 3) (x 2 + x 5 + x 7 + x 9) (x 4 + x 6 + x 8),
      half_mo128399 (x 3) (x 0 + x 1 + x 2 + x 3) (x 3 + x 6 + x 8 + x 9) (x 4 + x 5 + x 7),
      half_mo128399 (x 4) (x 0 + x 4 + x 5 + x 6) (x 1 + x 4 + x 7 + x 8) (x 2 + x 3 + x 9),
      half_mo128399 (x 5) (x 0 + x 4 + x 5 + x 6) (x 2 + x 5 + x 7 + x 9) (x 1 + x 3 + x 8),
      half_mo128399 (x 6) (x 0 + x 4 + x 5 + x 6) (x 3 + x 6 + x 8 + x 9) (x 1 + x 2 + x 7),
      half_mo128399 (x 7) (x 1 + x 4 + x 7 + x 8) (x 2 + x 5 + x 7 + x 9) (x 0 + x 3 + x 6),
      half_mo128399 (x 8) (x 1 + x 4 + x 7 + x 8) (x 3 + x 6 + x 8 + x 9) (x 0 + x 2 + x 5),
      half_mo128399 (x 9) (x 2 + x 5 + x 7 + x 9) (x 3 + x 6 + x 8 + x 9) (x 0 + x 1 + x 4),
      vert_mo128399 (x 0 + x 1 + x 2 + x 3), vert_mo128399 (x 0 + x 4 + x 5 + x 6),
      vert_mo128399 (x 1 + x 4 + x 7 + x 8), vert_mo128399 (x 2 + x 5 + x 7 + x 9),
      vert_mo128399 (x 3 + x 6 + x 8 + x 9)]
