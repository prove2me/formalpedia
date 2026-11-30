-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared26.left_prefix_001_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:33:16.210444+00:00
-- url     : https://prove2.me/submissions/4cf6bb40-ad4b-4ea1-a8e3-e9ac48300260

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001
import Theorems.hex_24.hex_af.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part00_checked
import Theorems.hex_6d.hex_51.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part01_checked
import Theorems.hex_bc.hex_60.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part02_checked
import Theorems.hex_b0.hex_76.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part03_checked
import Theorems.hex_31.hex_37.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part04_checked
import Theorems.hex_0d.hex_cb.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part05_checked
import Theorems.hex_1b.hex_cd.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part06_checked
import Theorems.hex_b5.hex_c2.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part07_checked
import Theorems.hex_3c.hex_be.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part08_checked
import Theorems.hex_77.hex_a8.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part09_checked
import Theorems.hex_83.hex_89.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part10_checked
import Theorems.hex_13.hex_c7.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part11_checked
import Theorems.hex_0d.hex_9b.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part12_checked
import Theorems.hex_99.hex_5a.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part13_checked
import Theorems.hex_ca.hex_d1.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part14_checked
import Theorems.hex_5f.hex_c9.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part15_checked
import Theorems.hex_aa.hex_6a.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part16_checked
import Theorems.hex_c1.hex_e4.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part17_checked
import Theorems.hex_e3.hex_08.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part18_checked
import Theorems.hex_06.hex_c7.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part19_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000

/-- Exact original head block; every head retains its entire remaining tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 59
      leftCached001 leftRows001 = true := by
  have h057 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 2
      (leftCached001.drop 57) (leftRows001.drop 57) = true := left_prefix_001_part19_checked
  have h054 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 5
      (leftCached001.drop 54) (leftRows001.drop 54) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 2
      (leftCached001.drop 54) (leftRows001.drop 54)
    · exact left_prefix_001_part18_checked
    · simpa only [List.drop_drop] using h057
  have h051 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 8
      (leftCached001.drop 51) (leftRows001.drop 51) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 5
      (leftCached001.drop 51) (leftRows001.drop 51)
    · exact left_prefix_001_part17_checked
    · simpa only [List.drop_drop] using h054
  have h048 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 11
      (leftCached001.drop 48) (leftRows001.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 8
      (leftCached001.drop 48) (leftRows001.drop 48)
    · exact left_prefix_001_part16_checked
    · simpa only [List.drop_drop] using h051
  have h045 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 14
      (leftCached001.drop 45) (leftRows001.drop 45) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 11
      (leftCached001.drop 45) (leftRows001.drop 45)
    · exact left_prefix_001_part15_checked
    · simpa only [List.drop_drop] using h048
  have h042 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 17
      (leftCached001.drop 42) (leftRows001.drop 42) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 14
      (leftCached001.drop 42) (leftRows001.drop 42)
    · exact left_prefix_001_part14_checked
    · simpa only [List.drop_drop] using h045
  have h039 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 20
      (leftCached001.drop 39) (leftRows001.drop 39) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 17
      (leftCached001.drop 39) (leftRows001.drop 39)
    · exact left_prefix_001_part13_checked
    · simpa only [List.drop_drop] using h042
  have h036 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 23
      (leftCached001.drop 36) (leftRows001.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 20
      (leftCached001.drop 36) (leftRows001.drop 36)
    · exact left_prefix_001_part12_checked
    · simpa only [List.drop_drop] using h039
  have h033 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 26
      (leftCached001.drop 33) (leftRows001.drop 33) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 23
      (leftCached001.drop 33) (leftRows001.drop 33)
    · exact left_prefix_001_part11_checked
    · simpa only [List.drop_drop] using h036
  have h030 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 29
      (leftCached001.drop 30) (leftRows001.drop 30) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 26
      (leftCached001.drop 30) (leftRows001.drop 30)
    · exact left_prefix_001_part10_checked
    · simpa only [List.drop_drop] using h033
  have h027 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 32
      (leftCached001.drop 27) (leftRows001.drop 27) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 29
      (leftCached001.drop 27) (leftRows001.drop 27)
    · exact left_prefix_001_part09_checked
    · simpa only [List.drop_drop] using h030
  have h024 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 35
      (leftCached001.drop 24) (leftRows001.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 32
      (leftCached001.drop 24) (leftRows001.drop 24)
    · exact left_prefix_001_part08_checked
    · simpa only [List.drop_drop] using h027
  have h021 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 38
      (leftCached001.drop 21) (leftRows001.drop 21) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 35
      (leftCached001.drop 21) (leftRows001.drop 21)
    · exact left_prefix_001_part07_checked
    · simpa only [List.drop_drop] using h024
  have h018 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 41
      (leftCached001.drop 18) (leftRows001.drop 18) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 38
      (leftCached001.drop 18) (leftRows001.drop 18)
    · exact left_prefix_001_part06_checked
    · simpa only [List.drop_drop] using h021
  have h015 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 44
      (leftCached001.drop 15) (leftRows001.drop 15) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 41
      (leftCached001.drop 15) (leftRows001.drop 15)
    · exact left_prefix_001_part05_checked
    · simpa only [List.drop_drop] using h018
  have h012 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 47
      (leftCached001.drop 12) (leftRows001.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 44
      (leftCached001.drop 12) (leftRows001.drop 12)
    · exact left_prefix_001_part04_checked
    · simpa only [List.drop_drop] using h015
  have h009 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 50
      (leftCached001.drop 9) (leftRows001.drop 9) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 47
      (leftCached001.drop 9) (leftRows001.drop 9)
    · exact left_prefix_001_part03_checked
    · simpa only [List.drop_drop] using h012
  have h006 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 53
      (leftCached001.drop 6) (leftRows001.drop 6) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 50
      (leftCached001.drop 6) (leftRows001.drop 6)
    · exact left_prefix_001_part02_checked
    · simpa only [List.drop_drop] using h009
  have h003 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 56
      (leftCached001.drop 3) (leftRows001.drop 3) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 53
      (leftCached001.drop 3) (leftRows001.drop 3)
    · exact left_prefix_001_part01_checked
    · simpa only [List.drop_drop] using h006
  have h000 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 59
      (leftCached001.drop 0) (leftRows001.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared26.sieve 3 56
      (leftCached001.drop 0) (leftRows001.drop 0)
    · exact left_prefix_001_part00_checked
    · simpa only [List.drop_drop] using h003
  simpa only [List.drop_zero] using h000

end D1Bound5.PairLightAdaptivePrepared26
end
