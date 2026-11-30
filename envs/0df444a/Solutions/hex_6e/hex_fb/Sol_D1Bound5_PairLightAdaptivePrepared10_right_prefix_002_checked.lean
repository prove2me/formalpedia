-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared10.right_prefix_002_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:24:20.488708+00:00
-- url     : https://prove2.me/submissions/643f451e-0112-4108-98cb-a774a83be5e7

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ae.hex_68.Def_D1Bound5_SmallPairLightAdaptiveData10_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_44.hex_3e.Def_D1Bound5_SmallPairLightData10RightRows_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
import Theorems.hex_05.hex_8c.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part00_checked
import Theorems.hex_70.hex_1a.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part01_checked
import Theorems.hex_4b.hex_f7.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part02_checked
import Theorems.hex_3c.hex_75.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part03_checked
import Theorems.hex_ac.hex_51.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part04_checked
import Theorems.hex_ce.hex_a3.Thm_D1Bound5_PairLightAdaptivePrepared10_right_prefix_002_part05_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 102
      rightCached002 rightRows002 = true := by
  have h0236 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 19
      (PairLightPrepared10.rightCached.drop 236) (PairLightPrepared10.rightRows.drop 236) = true := right_prefix_002_part05_checked
  have h0218 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 37
      (PairLightPrepared10.rightCached.drop 218) (PairLightPrepared10.rightRows.drop 218) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared10.sieve 18 19
      (PairLightPrepared10.rightCached.drop 218) (PairLightPrepared10.rightRows.drop 218)
    · exact right_prefix_002_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0236
  have h0201 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 54
      (PairLightPrepared10.rightCached.drop 201) (PairLightPrepared10.rightRows.drop 201) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared10.sieve 17 37
      (PairLightPrepared10.rightCached.drop 201) (PairLightPrepared10.rightRows.drop 201)
    · exact right_prefix_002_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0218
  have h0184 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 71
      (PairLightPrepared10.rightCached.drop 184) (PairLightPrepared10.rightRows.drop 184) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared10.sieve 17 54
      (PairLightPrepared10.rightCached.drop 184) (PairLightPrepared10.rightRows.drop 184)
    · exact right_prefix_002_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0201
  have h0168 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 87
      (PairLightPrepared10.rightCached.drop 168) (PairLightPrepared10.rightRows.drop 168) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared10.sieve 16 71
      (PairLightPrepared10.rightCached.drop 168) (PairLightPrepared10.rightRows.drop 168)
    · exact right_prefix_002_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0184
  have h0153 : pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 102
      (PairLightPrepared10.rightCached.drop 153) (PairLightPrepared10.rightRows.drop 153) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 0 1 PairLightPrepared10.sieve 15 87
      (PairLightPrepared10.rightCached.drop 153) (PairLightPrepared10.rightRows.drop 153)
    · exact right_prefix_002_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0168
  simpa only [rightCached000, rightRows000, rightCached001, rightRows001, rightCached002, rightRows002, List.drop_drop, Nat.reduceAdd, List.drop_zero] using h0153

end D1Bound5.PairLightAdaptivePrepared10
end
