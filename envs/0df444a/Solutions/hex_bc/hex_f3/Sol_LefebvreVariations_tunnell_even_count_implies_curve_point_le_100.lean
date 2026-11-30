-- Prove2me | solution 1 for LefebvreVariations.tunnell_even_count_implies_curve_point_le_100
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-28T23:38:13.242397+00:00
-- url     : https://prove2.me/submissions/973f95c6-b4d5-477e-bc79-97fdd8a4aa3e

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
    ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2} : Set (ℤ × ℤ × ℤ)).ncard =
      cnt 8 2 64 3 7 1 n := by
  have h100 : (n : ℤ) ≤ 100 := by exact_mod_cast hn
  rw [← ncard_form 8 2 64 3 7 1 n (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)]

theorem ncardB (n : ℕ) (hn : n ≤ 100) :
    ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2} : Set (ℤ × ℤ × ℤ)).ncard =
      cnt 8 2 16 3 7 2 n := by
  have h100 : (n : ℤ) ≤ 100 := by exact_mod_cast hn
  rw [← ncard_form 8 2 16 3 7 2 n (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)]

end TunnellAux

open TunnellAux in
set_option maxRecDepth 100000 in
theorem solution (n : ℕ) (hn : n ≤ 100)
    (hsqf : Squarefree n) (hparity : Even n) :
    2 * ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2} :
        Set (ℤ × ℤ × ℤ)).ncard =
      ({(x, y, z) : ℤ × ℤ × ℤ | (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2} :
        Set (ℤ × ℤ × ℤ)).ncard →
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [ncardA n hn, ncardB n hn]
  interval_cases n
  · exact absurd hsqf (by simp)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-3 : ℚ), (9 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(18 : ℚ), (48 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(2178 : ℚ), (101640 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-20 : ℚ), (100 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-2 : ℚ), (48 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-1922 / 81 : ℚ), (105400 / 729 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(242 : ℚ), (3696 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(124002 / 529 : ℚ), (42110880 / 12167 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-20 : ℚ), (300 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-3 : ℚ), (135 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun h => absurd h (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(-578 / 9 : ℚ), (12376 / 27 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact fun _ => ⟨(29282 / 289 : ℚ), (1870176 / 4913 : ℚ), by norm_num, by norm_num⟩
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 7 (by decide))) (by decide)
  · exact absurd hparity (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 (by decide))) (by decide)
