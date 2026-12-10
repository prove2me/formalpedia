-- Prove2me | solution 1 for Immanant3CycleRG.frobenius_3cycle_exact_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:57:40.138363+00:00
-- url     : https://prove2.me/submissions/e8e0680d-5264-46e3-840e-d44da9c13ca9

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (c : Int) (hc : 3 ≤ c) :
    (2 * c * (c - 1) - 3 * c * (c - 1)) * (2 * c - 4) =
      (-1) * (2 * c * (c - 1) * (c - 2)) ∧
    0 < c * (c - 1) ∧ 6 ≤ c * (c - 1) := by
  have hsub : 2 * c * (c - 1) - 3 * c * (c - 1) = -(c * (c - 1)) := by
    rw [Int.mul_assoc 2 c (c - 1), Int.mul_assoc 3 c (c - 1)]
    omega
  have h1 : (2 * c * (c - 1) - 3 * c * (c - 1)) * (2 * c - 4) =
      (-1) * (2 * c * (c - 1) * (c - 2)) := by
    rw [hsub]
    have hfac : 2 * c - 4 = 2 * (c - 2) := by omega
    rw [hfac, Int.neg_mul, Int.neg_mul, Int.one_mul]
    congr 1
    rw [← Int.mul_assoc (c * (c - 1)) 2 (c - 2), Int.mul_comm (c * (c - 1)) 2,
        ← Int.mul_assoc 2 c (c - 1)]
  have hpos : 6 ≤ c * (c - 1) := by
    have hc1 : (2 : Int) ≤ c - 1 := by omega
    have hmul : (3 : Int) * 2 ≤ c * (c - 1) := Int.mul_le_mul hc hc1 (by decide) (by omega)
    omega
  exact ⟨h1, by omega, hpos⟩
