-- Prove2me | solution 1 for CoronaSNFCore.iter_corona_vertex_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:04:49.264916+00:00
-- url     : https://prove2.me/submissions/d825ab38-0c32-4f48-b847-e174fc90fe8e

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT
import Theorems.hex_ae.hex_c5.Thm_CoronaSNFCore_iter_corona_geom_sum

open CoronaSNFCore

theorem solution (n k r : Nat) :
    n + n * (k * iterSatCount k r) = n * (k + 1) ^ r := by
  have h := iter_corona_geom_sum k r
  calc n + n * (k * iterSatCount k r)
      = n * (1 + k * iterSatCount k r) := by rw [Nat.mul_add, Nat.mul_one]
    _ = n * (k * iterSatCount k r + 1) := by rw [Nat.add_comm 1 _]
    _ = n * (k + 1) ^ r := by rw [h]
