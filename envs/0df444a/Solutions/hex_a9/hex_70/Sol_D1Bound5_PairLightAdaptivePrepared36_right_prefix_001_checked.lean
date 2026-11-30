-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared36.right_prefix_001_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:30:48.951375+00:00
-- url     : https://prove2.me/submissions/1dc0217f-3a5c-4771-bc20-e496ed27736d

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_7e.Def_D1Bound5_SmallPairLightAdaptiveData36_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions
import Theorems.hex_48.hex_04.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part00_checked
import Theorems.hex_ae.hex_07.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part01_checked
import Theorems.hex_c9.hex_5d.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part02_checked
import Theorems.hex_6d.hex_62.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part03_checked
import Theorems.hex_3f.hex_86.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part04_checked
import Theorems.hex_80.hex_f0.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part05_checked
import Theorems.hex_66.hex_5c.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part06_checked
import Theorems.hex_6d.hex_23.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_001_part07_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 91
      rightCached001 rightRows001 = true := by
  have h0160 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 7
      (PairLightPrepared36.rightCached.drop 160) (PairLightPrepared36.rightRows.drop 160) = true := right_parallel_001_part07_checked
  have h0148 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 19
      (PairLightPrepared36.rightCached.drop 148) (PairLightPrepared36.rightRows.drop 148) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 7
      (PairLightPrepared36.rightCached.drop 148) (PairLightPrepared36.rightRows.drop 148)
    · exact right_parallel_001_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0160
  have h0136 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 31
      (PairLightPrepared36.rightCached.drop 136) (PairLightPrepared36.rightRows.drop 136) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 19
      (PairLightPrepared36.rightCached.drop 136) (PairLightPrepared36.rightRows.drop 136)
    · exact right_parallel_001_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0148
  have h0124 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 43
      (PairLightPrepared36.rightCached.drop 124) (PairLightPrepared36.rightRows.drop 124) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 31
      (PairLightPrepared36.rightCached.drop 124) (PairLightPrepared36.rightRows.drop 124)
    · exact right_parallel_001_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0136
  have h0112 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 55
      (PairLightPrepared36.rightCached.drop 112) (PairLightPrepared36.rightRows.drop 112) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 43
      (PairLightPrepared36.rightCached.drop 112) (PairLightPrepared36.rightRows.drop 112)
    · exact right_parallel_001_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0124
  have h0100 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 67
      (PairLightPrepared36.rightCached.drop 100) (PairLightPrepared36.rightRows.drop 100) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 55
      (PairLightPrepared36.rightCached.drop 100) (PairLightPrepared36.rightRows.drop 100)
    · exact right_parallel_001_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0112
  have h0088 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 79
      (PairLightPrepared36.rightCached.drop 88) (PairLightPrepared36.rightRows.drop 88) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 67
      (PairLightPrepared36.rightCached.drop 88) (PairLightPrepared36.rightRows.drop 88)
    · exact right_parallel_001_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0100
  have h0076 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 91
      (PairLightPrepared36.rightCached.drop 76) (PairLightPrepared36.rightRows.drop 76) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared36.sieve 12 79
      (PairLightPrepared36.rightCached.drop 76) (PairLightPrepared36.rightRows.drop 76)
    · exact right_parallel_001_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0088
  exact h0076

end D1Bound5.PairLightAdaptivePrepared36
end
