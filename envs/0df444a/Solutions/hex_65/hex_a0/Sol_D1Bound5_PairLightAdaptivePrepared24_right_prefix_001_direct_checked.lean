-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared24.right_prefix_001_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:27:31.012997+00:00
-- url     : https://prove2.me/submissions/8302fddd-2fd3-4da1-b61d-1ba42d79ac16

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
import Definitions.hex_c9.hex_51.Def_D1Bound5_SmallPairLightData24RightRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
import Theorems.hex_83.hex_5a.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part00_checked
import Theorems.hex_29.hex_db.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part01_checked
import Theorems.hex_52.hex_9f.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part02_checked
import Theorems.hex_6b.hex_f2.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part03_checked
import Theorems.hex_5c.hex_89.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part04_checked
import Theorems.hex_ee.hex_fa.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part05_checked
import Theorems.hex_ea.hex_36.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_001_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 147
      (PairLightPrepared24.rightCached.drop 101) (PairLightPrepared24.rightRows.drop 101) = true := by
  have h245 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 3
      (PairLightPrepared24.rightCached.drop 245) (PairLightPrepared24.rightRows.drop 245) = true := right_prefix_001_part06_checked
  have h221 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 27
      (PairLightPrepared24.rightCached.drop 221) (PairLightPrepared24.rightRows.drop 221) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 3
      (PairLightPrepared24.rightCached.drop 221) (PairLightPrepared24.rightRows.drop 221)
    · exact right_prefix_001_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h245
  have h197 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 51
      (PairLightPrepared24.rightCached.drop 197) (PairLightPrepared24.rightRows.drop 197) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 27
      (PairLightPrepared24.rightCached.drop 197) (PairLightPrepared24.rightRows.drop 197)
    · exact right_prefix_001_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h221
  have h173 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 75
      (PairLightPrepared24.rightCached.drop 173) (PairLightPrepared24.rightRows.drop 173) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 51
      (PairLightPrepared24.rightCached.drop 173) (PairLightPrepared24.rightRows.drop 173)
    · exact right_prefix_001_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h197
  have h149 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 99
      (PairLightPrepared24.rightCached.drop 149) (PairLightPrepared24.rightRows.drop 149) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 75
      (PairLightPrepared24.rightCached.drop 149) (PairLightPrepared24.rightRows.drop 149)
    · exact right_prefix_001_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h173
  have h125 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 123
      (PairLightPrepared24.rightCached.drop 125) (PairLightPrepared24.rightRows.drop 125) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 99
      (PairLightPrepared24.rightCached.drop 125) (PairLightPrepared24.rightRows.drop 125)
    · exact right_prefix_001_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h149
  have h101 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 147
      (PairLightPrepared24.rightCached.drop 101) (PairLightPrepared24.rightRows.drop 101) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared24.sieve 24 123
      (PairLightPrepared24.rightCached.drop 101) (PairLightPrepared24.rightRows.drop 101)
    · exact right_prefix_001_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h125
  exact h101
end D1Bound5.PairLightAdaptivePrepared24
end
