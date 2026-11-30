-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared15.right_prefix_000_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:24:22.379373+00:00
-- url     : https://prove2.me/submissions/834e1ab9-a7de-4766-b3be-053e86d98110

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8a.hex_a5.Def_D1Bound5_SmallPairLightAdaptiveData15_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
import Theorems.hex_e6.hex_5e.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part00_checked
import Theorems.hex_63.hex_21.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part01_checked
import Theorems.hex_88.hex_d1.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part02_checked
import Theorems.hex_aa.hex_45.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part03_checked
import Theorems.hex_ab.hex_b5.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part04_checked
import Theorems.hex_d7.hex_81.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part05_checked
import Theorems.hex_63.hex_c4.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part06_checked
import Theorems.hex_61.hex_2b.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_000_part07_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 92
      rightCached000 rightRows000 = true := by
  have h0084 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 8
      (PairLightPrepared15.rightCached.drop 84) (PairLightPrepared15.rightRows.drop 84) = true := right_parallel_000_part07_checked
  have h0072 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 20
      (PairLightPrepared15.rightCached.drop 72) (PairLightPrepared15.rightRows.drop 72) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 8
      (PairLightPrepared15.rightCached.drop 72) (PairLightPrepared15.rightRows.drop 72)
    · exact right_parallel_000_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0084
  have h0060 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 32
      (PairLightPrepared15.rightCached.drop 60) (PairLightPrepared15.rightRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 20
      (PairLightPrepared15.rightCached.drop 60) (PairLightPrepared15.rightRows.drop 60)
    · exact right_parallel_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0072
  have h0048 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 44
      (PairLightPrepared15.rightCached.drop 48) (PairLightPrepared15.rightRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 32
      (PairLightPrepared15.rightCached.drop 48) (PairLightPrepared15.rightRows.drop 48)
    · exact right_parallel_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0060
  have h0036 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 56
      (PairLightPrepared15.rightCached.drop 36) (PairLightPrepared15.rightRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 44
      (PairLightPrepared15.rightCached.drop 36) (PairLightPrepared15.rightRows.drop 36)
    · exact right_parallel_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0048
  have h0024 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 68
      (PairLightPrepared15.rightCached.drop 24) (PairLightPrepared15.rightRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 56
      (PairLightPrepared15.rightCached.drop 24) (PairLightPrepared15.rightRows.drop 24)
    · exact right_parallel_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0036
  have h0012 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 80
      (PairLightPrepared15.rightCached.drop 12) (PairLightPrepared15.rightRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 68
      (PairLightPrepared15.rightCached.drop 12) (PairLightPrepared15.rightRows.drop 12)
    · exact right_parallel_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0024
  have h0000 : pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 92
      (PairLightPrepared15.rightCached.drop 0) (PairLightPrepared15.rightRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 2 PairLightPrepared15.sieve 12 80
      (PairLightPrepared15.rightCached.drop 0) (PairLightPrepared15.rightRows.drop 0)
    · exact right_parallel_000_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0012
  exact h0000

end D1Bound5.PairLightAdaptivePrepared15
end
