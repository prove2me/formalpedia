-- Prove2me | solution 1 for NRR.BarredPermutation.canonicalConfig_mem_stratum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:39:13.986475+00:00
-- url     : https://prove2.me/submissions/10b36c51-b3e8-4833-81c3-c3133920f692

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Theorems.hex_68.hex_43.Thm_NRR_BarredPermutation_blockIndex_lt_of_rank_lt_of_not_sameBlock
import Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
attribute [local simp] NRR.BarredPermutation.canonicalConfig_pts



set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution (c : BarredPermutation p) :
    c.InStratum c.canonicalConfig := by
  intro i j hij
  by_cases hblock : c.SameBlock i j
  · rw [if_pos hblock]
    constructor
    · rw [canonicalConfig_pts, canonicalConfig_pts,
        canonicalPoint_x, canonicalPoint_x]
      exact congrArg (fun x : Nat => (x : ℝ)) hblock
    · rw [canonicalConfig_pts, canonicalConfig_pts,
        canonicalPoint_y, canonicalPoint_y]
      exact Nat.cast_lt.mpr hij
  · rw [if_neg hblock]
    rw [canonicalConfig_pts, canonicalConfig_pts,
      canonicalPoint_x, canonicalPoint_x]
    exact Nat.cast_lt.mpr (c.blockIndex_lt_of_rank_lt_of_not_sameBlock hij hblock)
end NRR.BarredPermutation
