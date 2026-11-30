-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared4.left_prefix_003_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:29:34.793902+00:00
-- url     : https://prove2.me/submissions/bfbb594d-d1f6-49c6-bdfe-2fe369c45ca7

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_42.hex_50.Def_D1Bound5_SmallPairLightAdaptiveData4_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_99.hex_ed.Def_D1Bound5_SmallPairLightData4LeftRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
import Theorems.hex_e7.hex_72.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part00_checked
import Theorems.hex_eb.hex_fc.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part01_checked
import Theorems.hex_7b.hex_fd.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part02_checked
import Theorems.hex_e9.hex_70.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part03_checked
import Theorems.hex_06.hex_6a.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part04_checked
import Theorems.hex_79.hex_0e.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part05_checked
import Theorems.hex_8d.hex_d9.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_003_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 150
      leftCached003 leftRows003 = true := by
  have h0402 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 3
      (PairLightPrepared4.leftCached.drop 402) (PairLightPrepared4.leftRows.drop 402) = true := left_prefix_003_part06_checked
  have h0371 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 34
      (PairLightPrepared4.leftCached.drop 371) (PairLightPrepared4.leftRows.drop 371) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 31 3
      (PairLightPrepared4.leftCached.drop 371) (PairLightPrepared4.leftRows.drop 371)
    · exact left_prefix_003_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0402
  have h0344 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 61
      (PairLightPrepared4.leftCached.drop 344) (PairLightPrepared4.leftRows.drop 344) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 27 34
      (PairLightPrepared4.leftCached.drop 344) (PairLightPrepared4.leftRows.drop 344)
    · exact left_prefix_003_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0371
  have h0319 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 86
      (PairLightPrepared4.leftCached.drop 319) (PairLightPrepared4.leftRows.drop 319) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 25 61
      (PairLightPrepared4.leftCached.drop 319) (PairLightPrepared4.leftRows.drop 319)
    · exact left_prefix_003_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0344
  have h0296 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 109
      (PairLightPrepared4.leftCached.drop 296) (PairLightPrepared4.leftRows.drop 296) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 23 86
      (PairLightPrepared4.leftCached.drop 296) (PairLightPrepared4.leftRows.drop 296)
    · exact left_prefix_003_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0319
  have h0275 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 130
      (PairLightPrepared4.leftCached.drop 275) (PairLightPrepared4.leftRows.drop 275) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 21 109
      (PairLightPrepared4.leftCached.drop 275) (PairLightPrepared4.leftRows.drop 275)
    · exact left_prefix_003_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0296
  have h0255 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 150
      (PairLightPrepared4.leftCached.drop 255) (PairLightPrepared4.leftRows.drop 255) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared4.sieve 20 130
      (PairLightPrepared4.leftCached.drop 255) (PairLightPrepared4.leftRows.drop 255)
    · exact left_prefix_003_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0275
  simpa only [leftCached000, leftRows000, leftCached001, leftRows001, leftCached002, leftRows002, leftCached003, leftRows003, List.drop_drop, Nat.reduceAdd, List.drop_zero] using h0255

end D1Bound5.PairLightAdaptivePrepared4
end
