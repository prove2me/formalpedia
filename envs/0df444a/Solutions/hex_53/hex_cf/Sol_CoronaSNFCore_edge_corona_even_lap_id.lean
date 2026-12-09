-- Prove2me | solution 1 for CoronaSNFCore.edge_corona_even_lap_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:07:30.05382+00:00
-- url     : https://prove2.me/submissions/6f63b168-c196-4b7c-b74d-f45a465bfb2b

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (L D r : Int) :
    L + (2 * r) * D - r * (2 * D - L) = (r + 1) * L := by
  rw [Int.mul_sub, Int.add_mul, Int.one_mul]
  have h2rD : (2 * r) * D = r * (2 * D) := by
    calc (2 * r) * D = 2 * (r * D) := Int.mul_assoc 2 r D
      _ = (r * D) * 2 := Int.mul_comm 2 (r * D)
      _ = r * (D * 2) := Int.mul_assoc r D 2
      _ = r * (2 * D) := by rw [Int.mul_comm D 2]
  rw [h2rD]
  omega
