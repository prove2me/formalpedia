-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared46.left_prefix_001_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:14:31.044954+00:00
-- url     : https://prove2.me/submissions/fcf578a0-39a1-4271-a484-f7e5e30a6e76

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0e.hex_c7.Def_D1Bound5_SmallPairLightAdaptiveData46_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Theorems.hex_68.hex_1a.Thm_D1Bound5_PairLightAdaptivePrepared46_left_prefix_001_part00_checked
import Theorems.hex_6f.hex_16.Thm_D1Bound5_PairLightAdaptivePrepared46_left_prefix_001_part01_checked
import Theorems.hex_2d.hex_7a.Thm_D1Bound5_PairLightAdaptivePrepared46_left_prefix_001_part02_checked
import Theorems.hex_e8.hex_e5.Thm_D1Bound5_PairLightAdaptivePrepared46_left_prefix_001_part03_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Heads 137 through 359; every head retains its entire tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 223
      leftCached001 leftRows001 = true := by
  have h132 : pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 91
      (leftCached001.drop 132) (leftRows001.drop 132) = true := left_prefix_001_part03_checked
  have h076 : pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 147
      (leftCached001.drop 76) (leftRows001.drop 76) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 6 PairLightPrepared46.sieve 56 91
      (leftCached001.drop 76) (leftRows001.drop 76)
    · exact left_prefix_001_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h132
  have h034 : pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 189
      (leftCached001.drop 34) (leftRows001.drop 34) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 6 PairLightPrepared46.sieve 42 147
      (leftCached001.drop 34) (leftRows001.drop 34)
    · exact left_prefix_001_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h076
  have h000 : pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 223
      (leftCached001.drop 0) (leftRows001.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 6 PairLightPrepared46.sieve 34 189
      (leftCached001.drop 0) (leftRows001.drop 0)
    · exact left_prefix_001_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h034
  simpa only [List.drop_zero] using h000

end D1Bound5.PairLightAdaptivePrepared46
end
