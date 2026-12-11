-- Prove2me | solution 1 for TapeMulV2.weighted_product_sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:37.134629+00:00
-- url     : https://prove2.me/submissions/1e9c34b7-79a1-4afb-9415-e3e7eff81226

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat


theorem solution (α β m k b : Nat) (hkb : m ≤ k * b) :
    4 * α * β * m ≤ (β * k + α * b) * (β * k + α * b) := by nlinarith [sq_nonneg ((β*k:ℤ) - α*b), Nat.mul_le_mul_left (4*α*β) hkb]
