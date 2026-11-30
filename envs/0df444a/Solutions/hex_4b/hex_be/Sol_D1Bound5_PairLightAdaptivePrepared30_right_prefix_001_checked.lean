-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared30.right_prefix_001_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:29:41.797703+00:00
-- url     : https://prove2.me/submissions/07205290-8132-4690-aacc-d432c6627deb

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_88.Def_D1Bound5_SmallPairLightAdaptiveData30_Definitions
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_55.hex_47.Def_D1Bound5_SmallPairLightData30RightRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
import Theorems.hex_b6.hex_b0.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part00_checked
import Theorems.hex_06.hex_0e.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part01_checked
import Theorems.hex_21.hex_a0.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part02_checked
import Theorems.hex_e1.hex_6c.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part03_checked
import Theorems.hex_77.hex_e6.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part04_checked
import Theorems.hex_df.hex_2b.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part05_checked
import Theorems.hex_6f.hex_e9.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part06_checked
import Theorems.hex_9b.hex_7f.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part07_checked
import Theorems.hex_02.hex_90.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part08_checked
import Theorems.hex_60.hex_a6.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part09_checked
import Theorems.hex_22.hex_32.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part10_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 122
      rightCached001 rightRows001 = true := by
  have h0212 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 2
      (PairLightPrepared30.rightCached.drop 212) (PairLightPrepared30.rightRows.drop 212) = true := right_parallel_001_part10_checked
  have h0200 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 14
      (PairLightPrepared30.rightCached.drop 200) (PairLightPrepared30.rightRows.drop 200) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 2
      (PairLightPrepared30.rightCached.drop 200) (PairLightPrepared30.rightRows.drop 200)
    · exact right_parallel_001_part09_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0212
  have h0188 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 26
      (PairLightPrepared30.rightCached.drop 188) (PairLightPrepared30.rightRows.drop 188) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 14
      (PairLightPrepared30.rightCached.drop 188) (PairLightPrepared30.rightRows.drop 188)
    · exact right_parallel_001_part08_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0200
  have h0176 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 38
      (PairLightPrepared30.rightCached.drop 176) (PairLightPrepared30.rightRows.drop 176) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 26
      (PairLightPrepared30.rightCached.drop 176) (PairLightPrepared30.rightRows.drop 176)
    · exact right_parallel_001_part07_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0188
  have h0164 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 50
      (PairLightPrepared30.rightCached.drop 164) (PairLightPrepared30.rightRows.drop 164) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 38
      (PairLightPrepared30.rightCached.drop 164) (PairLightPrepared30.rightRows.drop 164)
    · exact right_parallel_001_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0176
  have h0152 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 62
      (PairLightPrepared30.rightCached.drop 152) (PairLightPrepared30.rightRows.drop 152) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 50
      (PairLightPrepared30.rightCached.drop 152) (PairLightPrepared30.rightRows.drop 152)
    · exact right_parallel_001_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0164
  have h0140 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 74
      (PairLightPrepared30.rightCached.drop 140) (PairLightPrepared30.rightRows.drop 140) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 62
      (PairLightPrepared30.rightCached.drop 140) (PairLightPrepared30.rightRows.drop 140)
    · exact right_parallel_001_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0152
  have h0128 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 86
      (PairLightPrepared30.rightCached.drop 128) (PairLightPrepared30.rightRows.drop 128) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 74
      (PairLightPrepared30.rightCached.drop 128) (PairLightPrepared30.rightRows.drop 128)
    · exact right_parallel_001_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0140
  have h0116 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 98
      (PairLightPrepared30.rightCached.drop 116) (PairLightPrepared30.rightRows.drop 116) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 86
      (PairLightPrepared30.rightCached.drop 116) (PairLightPrepared30.rightRows.drop 116)
    · exact right_parallel_001_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0128
  have h0104 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 110
      (PairLightPrepared30.rightCached.drop 104) (PairLightPrepared30.rightRows.drop 104) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 98
      (PairLightPrepared30.rightCached.drop 104) (PairLightPrepared30.rightRows.drop 104)
    · exact right_parallel_001_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0116
  have h0092 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 122
      (PairLightPrepared30.rightCached.drop 92) (PairLightPrepared30.rightRows.drop 92) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared30.sieve 12 110
      (PairLightPrepared30.rightCached.drop 92) (PairLightPrepared30.rightRows.drop 92)
    · exact right_parallel_001_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0104
  exact h0092

end D1Bound5.PairLightAdaptivePrepared30
end
