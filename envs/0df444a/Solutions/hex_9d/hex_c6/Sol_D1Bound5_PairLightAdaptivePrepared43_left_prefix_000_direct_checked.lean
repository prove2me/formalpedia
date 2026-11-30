-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared43.left_prefix_000_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:22:04.929042+00:00
-- url     : https://prove2.me/submissions/82d266f0-6098-4ec8-80ee-f3a44650fa81

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
import Definitions.hex_15.hex_e1.Def_D1Bound5_SmallPairLightData43Left_Definitions_003
import Theorems.hex_9a.hex_c5.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part00_checked
import Theorems.hex_c3.hex_56.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part01_checked
import Theorems.hex_f6.hex_69.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part02_checked
import Theorems.hex_21.hex_42.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part03_checked
import Theorems.hex_ed.hex_b7.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part04_checked
import Theorems.hex_94.hex_88.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part05_checked
import Theorems.hex_f1.hex_72.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part06_checked
import Theorems.hex_78.hex_10.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part07_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 91
      PairLightPrepared43.leftCached PairLightPrepared43.leftRows = true := by
  have h084 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 7
      (PairLightPrepared43.leftCached.drop 84) (PairLightPrepared43.leftRows.drop 84) = true := left_prefix_000_part07_checked
  have h072 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 19
      (PairLightPrepared43.leftCached.drop 72) (PairLightPrepared43.leftRows.drop 72) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 7
      (PairLightPrepared43.leftCached.drop 72) (PairLightPrepared43.leftRows.drop 72)
    · exact left_prefix_000_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h084
  have h060 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 31
      (PairLightPrepared43.leftCached.drop 60) (PairLightPrepared43.leftRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 19
      (PairLightPrepared43.leftCached.drop 60) (PairLightPrepared43.leftRows.drop 60)
    · exact left_prefix_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h072
  have h048 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 43
      (PairLightPrepared43.leftCached.drop 48) (PairLightPrepared43.leftRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 31
      (PairLightPrepared43.leftCached.drop 48) (PairLightPrepared43.leftRows.drop 48)
    · exact left_prefix_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h060
  have h036 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 55
      (PairLightPrepared43.leftCached.drop 36) (PairLightPrepared43.leftRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 43
      (PairLightPrepared43.leftCached.drop 36) (PairLightPrepared43.leftRows.drop 36)
    · exact left_prefix_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h048
  have h024 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 67
      (PairLightPrepared43.leftCached.drop 24) (PairLightPrepared43.leftRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 55
      (PairLightPrepared43.leftCached.drop 24) (PairLightPrepared43.leftRows.drop 24)
    · exact left_prefix_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h036
  have h012 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 79
      (PairLightPrepared43.leftCached.drop 12) (PairLightPrepared43.leftRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 67
      (PairLightPrepared43.leftCached.drop 12) (PairLightPrepared43.leftRows.drop 12)
    · exact left_prefix_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h024
  have h000 : pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 91
      (PairLightPrepared43.leftCached.drop 0) (PairLightPrepared43.leftRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 3 PairLightPrepared43.sieve 12 79
      (PairLightPrepared43.leftCached.drop 0) (PairLightPrepared43.leftRows.drop 0)
    · exact left_prefix_000_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h012
  simpa only [List.drop_zero] using h000
end D1Bound5.PairLightAdaptivePrepared43
end
