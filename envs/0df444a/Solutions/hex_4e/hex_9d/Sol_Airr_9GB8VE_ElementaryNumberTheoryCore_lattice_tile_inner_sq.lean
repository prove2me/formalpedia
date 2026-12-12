-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_inner_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:00:30.472067+00:00
-- url     : https://prove2.me/submissions/b0460bdc-c5c3-412e-8545-3707629d83b1

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b x y q R2 R2_in : Int) (hq : 0 < q) (hR_in : 0 ≤ R2_in)
    (hin : x * x + y * y ≤ R2_in * (q * q))
    (hgap : 0 ≤ 2 * R2 - 2 * R2_in - 1)
    (hsq : 8 * R2_in ≤ (2 * R2 - 2 * R2_in - 1) * (2 * R2 - 2 * R2_in - 1))
    (hx : -(q) ≤ 2 * a * q - 2 * x ∧ 2 * a * q - 2 * x ≤ q)
    (hy : -(q) ≤ 2 * b * q - 2 * y ∧ 2 * b * q - 2 * y ≤ q) :
    a * a + b * b ≤ R2 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hq2 : 0 < q * q := mul_pos hq hq
  set X := 2 * a * q - 2 * x with hX
  set Y := 2 * b * q - 2 * y with hY
  have hT : X * X + Y * Y ≤ 2 * (q * q) := by nlinarith
  have hS0 : 0 ≤ x * x + y * y := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hT0 : 0 ≤ X * X + Y * Y := by nlinarith [mul_self_nonneg X, mul_self_nonneg Y]
  have hST : (x * x + y * y) * (X * X + Y * Y) ≤ (R2_in * (q * q)) * (2 * (q * q)) :=
    mul_le_mul hin hT hT0 (by positivity)
  have hP2 : (x * X + y * Y) ^ 2 ≤ (R2_in * (q * q)) * (2 * (q * q)) := by
    nlinarith [sq_nonneg (x * Y - y * X)]
  set g := 2 * R2 - 2 * R2_in - 1 with hg
  have hP : 2 * (x * X + y * Y) ≤ g * (q * q) := by
    have h1 : (2 * (x * X + y * Y)) ^ 2 ≤ (g * (q * q)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsq (mul_self_nonneg (q * q))]
    by_contra hc
    push_neg at hc
    have h0 : 0 ≤ g * (q * q) := by positivity
    nlinarith
  have h4 : (4 * (a * a + b * b)) * (q * q) ≤ (4 * R2) * (q * q) := by
    have e : (4 * (a * a + b * b)) * (q * q) = 4 * (x * x + y * y) + 4 * (x * X + y * Y) + (X * X + Y * Y) := by
      rw [hX, hY]; ring
    rw [e]; nlinarith
  have := le_of_mul_le_mul_right h4 hq2
  linarith
