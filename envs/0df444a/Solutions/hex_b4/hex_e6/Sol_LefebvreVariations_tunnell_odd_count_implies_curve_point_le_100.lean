-- Prove2me | solution 1 for LefebvreVariations.tunnell_odd_count_implies_curve_point_le_100
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-28T23:30:49.68782+00:00
-- url     : https://prove2.me/submissions/753a185b-44b5-4f96-a8ab-3d56773d5dea

import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace TunnellAux

/-- Number of integer points of `n = a x² + b y² + c z²` in a box. -/
noncomputable def cnt (a b c : ℤ) (Rx Ry Rz : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc (-(Rx : ℤ)) Rx ×ˢ Finset.Icc (-(Ry : ℤ)) Ry ×ˢ Finset.Icc (-(Rz : ℤ)) Rz).filter
    (fun p => n = a * p.1 ^ 2 + b * p.2.1 ^ 2 + c * p.2.2 ^ 2)).card

theorem ncard_form (a b c : ℤ) (Rx Ry Rz : ℕ) (n : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : n < a * ((Rx : ℤ) + 1) ^ 2) (hy : n < b * ((Ry : ℤ) + 1) ^ 2)
    (hz : n < c * ((Rz : ℤ) + 1) ^ 2) :
    ({p : ℤ × ℤ × ℤ | n = a * p.1 ^ 2 + b * p.2.1 ^ 2 + c * p.2.2 ^ 2} : Set (ℤ × ℤ × ℤ)).ncard =
      cnt a b c Rx Ry Rz n := by
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    have h1 : 0 ≤ a * x ^ 2 := mul_nonneg ha.le (sq_nonneg x)
    have h2 : 0 ≤ b * y ^ 2 := mul_nonneg hb.le (sq_nonneg y)
    have h3 : 0 ≤ c * z ^ 2 := mul_nonneg hc.le (sq_nonneg z)
    have hx2 : x ^ 2 < ((Rx : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left (by linarith) ha.le
    have hy2 : y ^ 2 < ((Ry : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left (by linarith) hb.le
    have hz2 : z ^ 2 < ((Rz : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left (by linarith) hc.le
    obtain ⟨x1, x2⟩ := abs_lt_of_sq_lt_sq' hx2 (by positivity)
    obtain ⟨y1, y2⟩ := abs_lt_of_sq_lt_sq' hy2 (by positivity)
    obtain ⟨z1, z2⟩ := abs_lt_of_sq_lt_sq' hz2 (by positivity)
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩
  · exact fun h => h.2

theorem ncardA (n : ℕ) (hn : n ≤ 100) :
    ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2} : Set (ℤ × ℤ × ℤ)).ncard =
      cnt 2 1 32 7 10 1 n := by
  have h100 : (n : ℤ) ≤ 100 := by exact_mod_cast hn
  rw [← ncard_form 2 1 32 7 10 1 n (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)]
  congr 1
  ext ⟨x, y, z⟩
  simp

theorem ncardB (n : ℕ) (hn : n ≤ 100) :
    ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2} : Set (ℤ × ℤ × ℤ)).ncard =
      cnt 2 1 8 7 10 3 n := by
  have h100 : (n : ℤ) ≤ 100 := by exact_mod_cast hn
  rw [← ncard_form 2 1 8 7 10 3 n (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)]
  congr 1
  ext ⟨x, y, z⟩
  simp

end TunnellAux

open TunnellAux in
set_option maxRecDepth 100000 in
theorem solution (n : ℕ) (hn : n ≤ 100)
    (hsqf : Squarefree n) (hparity : Odd n) :
    2 * ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2} :
        Set (ℤ × ℤ × ℤ)).ncard =
      ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2} :
        Set (ℤ × ℤ × ℤ)).ncard →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [ncardA n hn, ncardB n hn]
  interval_cases n
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-4 : ℚ), (6 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(25 : ℚ), (120 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-36 / 25 : ℚ), (1938 / 125 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-9 : ℚ), (36 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-3 : ℚ), (36 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(42025 / 289 : ℚ), (8506680 / 4913 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-4900 / 169 : ℚ), (6930 / 2197 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(1681 / 49 : ℚ), (29520 / 343 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-1764 / 21025 : ℚ), (32672766 / 3048625 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-36 : ℚ), (90 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-9 : ℚ), (120 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(16851025 / 261121 : ℚ), (47401321680 / 133432831 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 7 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-1158313156 / 35343025 : ℚ), (50101876246422 / 210114283625 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(625 / 4 : ℚ), (14625 / 8 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-10227204 / 198025 : ℚ), (20556753594 / 88121125 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-25 : ℚ), (300 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(1083 : ℚ), (35568 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(3721 / 49 : ℚ), (80520 / 343 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-19663 / 256 : ℚ), (194775 / 4096 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(335952241 / 25921 : ℚ), (6157554234000 / 4173281 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-36 : ℚ), (462 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-14703 / 17956 : ℚ), (189414225 / 2406104 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-4107 / 49 : ℚ), (126540 / 343 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(7225 / 4 : ℚ), (613275 / 8 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
