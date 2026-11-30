-- Prove2me | solution 1 for Scott1980.Neighborhood.mem_UX_YseqCode_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:15:42.632208+00:00
-- url     : https://prove2.me/submissions/397becbc-6621-44d4-8e8a-5ac164a44a27

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_77.hex_fc.Thm_Scott1980_Neighborhood_yFold_mem_iff
import Theorems.hex_96.hex_24.Thm_Scott1980_Neighborhood_yFold_two_pow_found

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) (z : ℚ) :
    z ∈ UX (YseqCode P n) ↔
      ∃ i < 2 ^ n, atomUEmpty P (n + 1) (i + 2 ^ n) = 0 ∧ z ∈ UX (atomUCode P (n + 1) (i + 2 ^ n)) :=
  yFold_mem_iff P n (2 ^ n) (yFold_two_pow_found P n) z
end Scott1980.Neighborhood
