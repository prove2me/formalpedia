-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared39.right_prefix_000_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:25:28.136575+00:00
-- url     : https://prove2.me/submissions/4ba1b8bd-cb7e-446c-a73d-74a6568c1c05

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_5e.hex_1f.Def_D1Bound5_SmallPairLightData39RightRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
import Theorems.hex_6e.hex_24.Thm_D1Bound5_PairLightAdaptivePrepared39_right_pilot12_part00_checked
import Theorems.hex_40.hex_e5.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part01_checked
import Theorems.hex_b0.hex_a7.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part02_checked
import Theorems.hex_d5.hex_96.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part03_checked
import Theorems.hex_b7.hex_d4.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part04_checked
import Theorems.hex_05.hex_b0.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part05_checked
import Theorems.hex_ec.hex_5d.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part06_checked
import Theorems.hex_c4.hex_b7.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part07_checked
import Theorems.hex_95.hex_93.Thm_D1Bound5_PairLightAdaptivePrepared39_right_prefix_000_part08_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 98
      (PairLightPrepared39.rightCached.drop 0) (PairLightPrepared39.rightRows.drop 0) = true := by
  have h096 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 2
      (PairLightPrepared39.rightCached.drop 96) (PairLightPrepared39.rightRows.drop 96) = true := right_prefix_000_part08_checked
  have h084 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 14
      (PairLightPrepared39.rightCached.drop 84) (PairLightPrepared39.rightRows.drop 84) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 2
      (PairLightPrepared39.rightCached.drop 84) (PairLightPrepared39.rightRows.drop 84)
    · exact right_prefix_000_part07_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h096
  have h072 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 26
      (PairLightPrepared39.rightCached.drop 72) (PairLightPrepared39.rightRows.drop 72) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 14
      (PairLightPrepared39.rightCached.drop 72) (PairLightPrepared39.rightRows.drop 72)
    · exact right_prefix_000_part06_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h084
  have h060 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 38
      (PairLightPrepared39.rightCached.drop 60) (PairLightPrepared39.rightRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 26
      (PairLightPrepared39.rightCached.drop 60) (PairLightPrepared39.rightRows.drop 60)
    · exact right_prefix_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h072
  have h048 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 50
      (PairLightPrepared39.rightCached.drop 48) (PairLightPrepared39.rightRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 38
      (PairLightPrepared39.rightCached.drop 48) (PairLightPrepared39.rightRows.drop 48)
    · exact right_prefix_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h060
  have h036 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 62
      (PairLightPrepared39.rightCached.drop 36) (PairLightPrepared39.rightRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 50
      (PairLightPrepared39.rightCached.drop 36) (PairLightPrepared39.rightRows.drop 36)
    · exact right_prefix_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h048
  have h024 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 74
      (PairLightPrepared39.rightCached.drop 24) (PairLightPrepared39.rightRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 62
      (PairLightPrepared39.rightCached.drop 24) (PairLightPrepared39.rightRows.drop 24)
    · exact right_prefix_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h036
  have h012 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 86
      (PairLightPrepared39.rightCached.drop 12) (PairLightPrepared39.rightRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 74
      (PairLightPrepared39.rightCached.drop 12) (PairLightPrepared39.rightRows.drop 12)
    · exact right_prefix_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h024
  have h000 : pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 98
      (PairLightPrepared39.rightCached.drop 0) (PairLightPrepared39.rightRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 2 PairLightPrepared39.sieve 12 86
      (PairLightPrepared39.rightCached.drop 0) (PairLightPrepared39.rightRows.drop 0)
    · exact right_pilot12_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h012
  exact h000
end D1Bound5.PairLightAdaptivePrepared39
end
