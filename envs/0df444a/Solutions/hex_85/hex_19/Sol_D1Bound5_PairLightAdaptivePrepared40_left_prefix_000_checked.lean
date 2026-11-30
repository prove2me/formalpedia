-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared40.left_prefix_000_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:10:25.950994+00:00
-- url     : https://prove2.me/submissions/e6d12fae-5898-44d7-8208-09c8dd08a4f4

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8c.hex_94.Def_D1Bound5_SmallPairLightAdaptiveData40_Definitions
import Definitions.hex_08.hex_93.Def_D1Bound5_SmallPairLightData40_Definitions_001
import Theorems.hex_c1.hex_f8.Thm_D1Bound5_PairLightAdaptivePrepared40_left_prefix_000_part00_checked
import Theorems.hex_b7.hex_93.Thm_D1Bound5_PairLightAdaptivePrepared40_left_prefix_000_part01_checked
import Theorems.hex_a4.hex_00.Thm_D1Bound5_PairLightAdaptivePrepared40_left_prefix_000_part02_checked
import Theorems.hex_5f.hex_6d.Thm_D1Bound5_PairLightAdaptivePrepared40_left_prefix_000_part03_checked
import Theorems.hex_98.hex_eb.Thm_D1Bound5_PairLightAdaptivePrepared40_left_prefix_000_part04_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Heads 0 through 136; every head retains its entire tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 137
      leftCached000 leftRows000 = true := by
  have h134 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 3
      (leftCached000.drop 134) (leftRows000.drop 134) = true := left_prefix_000_part04_checked
  have h094 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 43
      (leftCached000.drop 94) (leftRows000.drop 94) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared40.sieve 40 3
      (leftCached000.drop 94) (leftRows000.drop 94)
    · exact left_prefix_000_part03_checked
    · simpa only [List.drop_drop] using h134
  have h059 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 78
      (leftCached000.drop 59) (leftRows000.drop 59) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared40.sieve 35 43
      (leftCached000.drop 59) (leftRows000.drop 59)
    · exact left_prefix_000_part02_checked
    · simpa only [List.drop_drop] using h094
  have h028 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 109
      (leftCached000.drop 28) (leftRows000.drop 28) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared40.sieve 31 78
      (leftCached000.drop 28) (leftRows000.drop 28)
    · exact left_prefix_000_part01_checked
    · simpa only [List.drop_drop] using h059
  have h000 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 137
      (leftCached000.drop 0) (leftRows000.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared40.sieve 28 109
      (leftCached000.drop 0) (leftRows000.drop 0)
    · exact left_prefix_000_part00_checked
    · simpa only [List.drop_drop] using h028
  simpa only [List.drop_zero] using h000

end D1Bound5.PairLightAdaptivePrepared40
end
