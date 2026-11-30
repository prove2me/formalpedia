-- Prove2me | solution 1 for TaoFivePrimes.rh_fast_window256_compact_block26
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T12:00:09.186773+00:00
-- url     : https://prove2.me/submissions/176533de-86a9-4aab-b99b-e6fcd0fb7386

import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RHFastWindow256CompactBlock26Checks
theorem row00 : RHFastWindow256CompactReference.checked (832+0)=true := by decide +kernel
theorem row01 : RHFastWindow256CompactReference.checked (832+1)=true := by decide +kernel
theorem row02 : RHFastWindow256CompactReference.checked (832+2)=true := by decide +kernel
theorem row03 : RHFastWindow256CompactReference.checked (832+3)=true := by decide +kernel
theorem row04 : RHFastWindow256CompactReference.checked (832+4)=true := by decide +kernel
theorem row05 : RHFastWindow256CompactReference.checked (832+5)=true := by decide +kernel
theorem row06 : RHFastWindow256CompactReference.checked (832+6)=true := by decide +kernel
theorem row07 : RHFastWindow256CompactReference.checked (832+7)=true := by decide +kernel
theorem row08 : RHFastWindow256CompactReference.checked (832+8)=true := by decide +kernel
theorem row09 : RHFastWindow256CompactReference.checked (832+9)=true := by decide +kernel
theorem row10 : RHFastWindow256CompactReference.checked (832+10)=true := by decide +kernel
theorem row11 : RHFastWindow256CompactReference.checked (832+11)=true := by decide +kernel
theorem row12 : RHFastWindow256CompactReference.checked (832+12)=true := by decide +kernel
theorem row13 : RHFastWindow256CompactReference.checked (832+13)=true := by decide +kernel
theorem row14 : RHFastWindow256CompactReference.checked (832+14)=true := by decide +kernel
theorem row15 : RHFastWindow256CompactReference.checked (832+15)=true := by decide +kernel
theorem row16 : RHFastWindow256CompactReference.checked (832+16)=true := by decide +kernel
theorem row17 : RHFastWindow256CompactReference.checked (832+17)=true := by decide +kernel
theorem row18 : RHFastWindow256CompactReference.checked (832+18)=true := by decide +kernel
theorem row19 : RHFastWindow256CompactReference.checked (832+19)=true := by decide +kernel
theorem row20 : RHFastWindow256CompactReference.checked (832+20)=true := by decide +kernel
theorem row21 : RHFastWindow256CompactReference.checked (832+21)=true := by decide +kernel
theorem row22 : RHFastWindow256CompactReference.checked (832+22)=true := by decide +kernel
theorem row23 : RHFastWindow256CompactReference.checked (832+23)=true := by decide +kernel
theorem row24 : RHFastWindow256CompactReference.checked (832+24)=true := by decide +kernel
theorem row25 : RHFastWindow256CompactReference.checked (832+25)=true := by decide +kernel
theorem row26 : RHFastWindow256CompactReference.checked (832+26)=true := by decide +kernel
theorem row27 : RHFastWindow256CompactReference.checked (832+27)=true := by decide +kernel
theorem row28 : RHFastWindow256CompactReference.checked (832+28)=true := by decide +kernel
theorem row29 : RHFastWindow256CompactReference.checked (832+29)=true := by decide +kernel
theorem row30 : RHFastWindow256CompactReference.checked (832+30)=true := by decide +kernel
theorem row31 : RHFastWindow256CompactReference.checked (832+31)=true := by decide +kernel
end RHFastWindow256CompactBlock26Checks

theorem solution : RHFastWindow256CompactReference.block 832 32=true := by
 simp only [RHFastWindow256CompactReference.block,List.range_succ,List.range_zero,
  List.all_append,List.all_cons,List.all_nil,Bool.and_true,
  RHFastWindow256CompactBlock26Checks.row00,
  RHFastWindow256CompactBlock26Checks.row01,
  RHFastWindow256CompactBlock26Checks.row02,
  RHFastWindow256CompactBlock26Checks.row03,
  RHFastWindow256CompactBlock26Checks.row04,
  RHFastWindow256CompactBlock26Checks.row05,
  RHFastWindow256CompactBlock26Checks.row06,
  RHFastWindow256CompactBlock26Checks.row07,
  RHFastWindow256CompactBlock26Checks.row08,
  RHFastWindow256CompactBlock26Checks.row09,
  RHFastWindow256CompactBlock26Checks.row10,
  RHFastWindow256CompactBlock26Checks.row11,
  RHFastWindow256CompactBlock26Checks.row12,
  RHFastWindow256CompactBlock26Checks.row13,
  RHFastWindow256CompactBlock26Checks.row14,
  RHFastWindow256CompactBlock26Checks.row15,
  RHFastWindow256CompactBlock26Checks.row16,
  RHFastWindow256CompactBlock26Checks.row17,
  RHFastWindow256CompactBlock26Checks.row18,
  RHFastWindow256CompactBlock26Checks.row19,
  RHFastWindow256CompactBlock26Checks.row20,
  RHFastWindow256CompactBlock26Checks.row21,
  RHFastWindow256CompactBlock26Checks.row22,
  RHFastWindow256CompactBlock26Checks.row23,
  RHFastWindow256CompactBlock26Checks.row24,
  RHFastWindow256CompactBlock26Checks.row25,
  RHFastWindow256CompactBlock26Checks.row26,
  RHFastWindow256CompactBlock26Checks.row27,
  RHFastWindow256CompactBlock26Checks.row28,
  RHFastWindow256CompactBlock26Checks.row29,
  RHFastWindow256CompactBlock26Checks.row30,
  RHFastWindow256CompactBlock26Checks.row31]
#print axioms solution
