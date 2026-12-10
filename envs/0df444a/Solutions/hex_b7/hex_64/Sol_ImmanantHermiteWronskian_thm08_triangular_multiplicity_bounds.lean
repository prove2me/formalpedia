-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm08_triangular_multiplicity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:33:55.324706+00:00
-- url     : https://prove2.me/submissions/e28c63db-7ce6-4270-ac56-30cf95e09af6

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (d : Nat) (hd : 1 ≤ d) :
    1 ≤ d * (d + 1) / 2 ∧ (2 ≤ d → 3 ≤ d * (d + 1) / 2) := by
  refine ⟨?_, ?_⟩
  · have h : 2 ≤ d * (d + 1) := by
      have h1 : 1 * 2 ≤ d * (d + 1) := Nat.mul_le_mul hd (by omega)
      omega
    omega
  · intro hd2
    have h : 6 ≤ d * (d + 1) := by
      have h1 : 2 * 3 ≤ d * (d + 1) := Nat.mul_le_mul hd2 (by omega)
      omega
    omega
