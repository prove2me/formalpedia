-- Prove2me | solution 1 for CoronaSNFCore.edge_corona_even_signless_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:08:03.219282+00:00
-- url     : https://prove2.me/submissions/2312612a-20ff-4d43-b1c9-6d54ced77be8

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (Q D r : Int) :
    Q + (2 * r) * D - r * Q = Q + r * (2 * D - Q) := by
  rw [Int.mul_sub]
  have h2rD : (2 * r) * D = r * (2 * D) := by
    calc (2 * r) * D = 2 * (r * D) := Int.mul_assoc 2 r D
      _ = (r * D) * 2 := Int.mul_comm 2 (r * D)
      _ = r * (D * 2) := Int.mul_assoc r D 2
      _ = r * (2 * D) := by rw [Int.mul_comm D 2]
  rw [h2rD]
  omega
