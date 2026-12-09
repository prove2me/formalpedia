-- Prove2me | solution 2 for DistanceKemeny.metric_cheeger_conductance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:11:28.48102+00:00
-- url     : https://prove2.me/submissions/bda1abb5-102d-48ae-bf15-33998f89a3f4

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (a b I E : Int)
    (_ha : 1 ≤ a) (hab : a ≤ b) (hE : 0 < E)
    (htri : b * I ≤ 2 * (a - 1) * E) :
    b * (I + E) ≤ (3 * b - 2) * E ∧ b * (I + E) < 3 * b * E := by
  have h1 : 2 * (a - 1) * E ≤ 2 * (b - 1) * E := by
    have hd : 0 ≤ (2 * (b - 1) - 2 * (a - 1)) * E := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hd
    omega
  have h2 : b * (I + E) = b * I + b * E := Int.mul_add b I E
  have h3 : (3 * b - 2) * E = 2 * (b - 1) * E + b * E := by
    have hsub : 3 * b - 2 = 2 * (b - 1) + b := by omega
    rw [hsub, Int.add_mul]
  have h4 : 3 * b * E - (3 * b - 2) * E = 2 * E := by
    rw [← Int.sub_mul]
    have hsub : 3 * b - (3 * b - 2) = 2 := by omega
    rw [hsub]
  constructor
  · omega
  · omega
