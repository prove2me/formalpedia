-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T17_clique_beats_two_cliques_even_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:47:39.267847+00:00
-- url     : https://prove2.me/submissions/ee8d2e9a-b06c-472b-a856-1d3687f2dc3b

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w r : Nat) (hr : 1 ≤ r) (hw : 2 * r + 4 ≤ w) :
    (w + 2 * r) * (w + 2 * r - 1) < 2 * ((w + r - 1) * (w + r - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 2 * r + 4 + k := ⟨w - (2 * r + 4), by omega⟩
  have s1 : 2 * r + 4 + k + 2 * r = 4 * r + k + 4 := by omega
  have s2 : 4 * r + k + 4 - 1 = 4 * r + k + 3 := by omega
  have s3 : 2 * r + 4 + k + r - 1 = 3 * r + k + 3 := by omega
  rw [s1, s2, s3]
  -- (4r + k + 4)(4r + k + 3) = 16r^2 + 8rk + k^2 + 28r + 7k + 12
  -- 2(3r + k + 3)^2          = 18r^2 + 12rk + 2k^2 + 36r + 12k + 18
  have hL : (4 * r + k + 4) * (4 * r + k + 3) =
      16 * (r * r) + 8 * (r * k) + k * k + 28 * r + 7 * k + 12 := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : k * (4 * r) = 4 * (r * k) := by rw [Nat.mul_comm k (4 * r), Nat.mul_assoc]
    have c2 : 4 * r * (4 * r) = 16 * (r * r) := by rw [Nat.mul_assoc, ← Nat.mul_assoc r 4 r, Nat.mul_comm r 4, Nat.mul_assoc, ← Nat.mul_assoc]
    have c3 : 4 * r * k = 4 * (r * k) := Nat.mul_assoc 4 r k
    omega
  have hR : 2 * ((3 * r + k + 3) * (3 * r + k + 3)) =
      18 * (r * r) + 12 * (r * k) + 2 * (k * k) + 36 * r + 12 * k + 18 := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : k * (3 * r) = 3 * (r * k) := by rw [Nat.mul_comm k (3 * r), Nat.mul_assoc]
    have c2 : 3 * r * (3 * r) = 9 * (r * r) := by rw [Nat.mul_assoc, ← Nat.mul_assoc r 3 r, Nat.mul_comm r 3, Nat.mul_assoc, ← Nat.mul_assoc]
    have c3 : 3 * r * k = 3 * (r * k) := Nat.mul_assoc 3 r k
    omega
  omega
