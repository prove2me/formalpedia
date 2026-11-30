-- Prove2me | solution 1 for TaoFivePrimes.rh_fast_window256_compact_block10
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T11:45:04.85084+00:00
-- url     : https://prove2.me/submissions/3dcb3115-16c2-4bf2-827a-e06897c286ce

import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RHFastWindow256CompactBlock10Checks
theorem row00 : RHFastWindow256CompactReference.checked (320+0)=true := by decide +kernel
theorem row01 : RHFastWindow256CompactReference.checked (320+1)=true := by decide +kernel
theorem row02 : RHFastWindow256CompactReference.checked (320+2)=true := by decide +kernel
theorem row03 : RHFastWindow256CompactReference.checked (320+3)=true := by decide +kernel
theorem row04 : RHFastWindow256CompactReference.checked (320+4)=true := by decide +kernel
theorem row05 : RHFastWindow256CompactReference.checked (320+5)=true := by decide +kernel
theorem row06 : RHFastWindow256CompactReference.checked (320+6)=true := by decide +kernel
theorem row07 : RHFastWindow256CompactReference.checked (320+7)=true := by decide +kernel
theorem row08 : RHFastWindow256CompactReference.checked (320+8)=true := by decide +kernel
theorem row09 : RHFastWindow256CompactReference.checked (320+9)=true := by decide +kernel
theorem row10 : RHFastWindow256CompactReference.checked (320+10)=true := by decide +kernel
theorem row11 : RHFastWindow256CompactReference.checked (320+11)=true := by decide +kernel
theorem row12 : RHFastWindow256CompactReference.checked (320+12)=true := by decide +kernel
theorem row13 : RHFastWindow256CompactReference.checked (320+13)=true := by decide +kernel
theorem row14 : RHFastWindow256CompactReference.checked (320+14)=true := by decide +kernel
theorem row15 : RHFastWindow256CompactReference.checked (320+15)=true := by decide +kernel
theorem row16 : RHFastWindow256CompactReference.checked (320+16)=true := by decide +kernel
theorem row17 : RHFastWindow256CompactReference.checked (320+17)=true := by decide +kernel
theorem row18 : RHFastWindow256CompactReference.checked (320+18)=true := by decide +kernel
theorem row19 : RHFastWindow256CompactReference.checked (320+19)=true := by decide +kernel
theorem row20 : RHFastWindow256CompactReference.checked (320+20)=true := by decide +kernel
theorem row21 : RHFastWindow256CompactReference.checked (320+21)=true := by decide +kernel
theorem row22 : RHFastWindow256CompactReference.checked (320+22)=true := by decide +kernel
theorem row23 : RHFastWindow256CompactReference.checked (320+23)=true := by decide +kernel
theorem row24 : RHFastWindow256CompactReference.checked (320+24)=true := by decide +kernel
theorem row25 : RHFastWindow256CompactReference.checked (320+25)=true := by decide +kernel
theorem row26 : RHFastWindow256CompactReference.checked (320+26)=true := by decide +kernel
theorem row27 : RHFastWindow256CompactReference.checked (320+27)=true := by decide +kernel
theorem row28 : RHFastWindow256CompactReference.checked (320+28)=true := by decide +kernel
theorem row29 : RHFastWindow256CompactReference.checked (320+29)=true := by decide +kernel
theorem row30 : RHFastWindow256CompactReference.checked (320+30)=true := by decide +kernel
theorem row31 : RHFastWindow256CompactReference.checked (320+31)=true := by decide +kernel
end RHFastWindow256CompactBlock10Checks

theorem solution : RHFastWindow256CompactReference.block 320 32=true := by
 simp only [RHFastWindow256CompactReference.block,List.range_succ,List.range_zero,
  List.all_append,List.all_cons,List.all_nil,Bool.and_true,
  RHFastWindow256CompactBlock10Checks.row00,
  RHFastWindow256CompactBlock10Checks.row01,
  RHFastWindow256CompactBlock10Checks.row02,
  RHFastWindow256CompactBlock10Checks.row03,
  RHFastWindow256CompactBlock10Checks.row04,
  RHFastWindow256CompactBlock10Checks.row05,
  RHFastWindow256CompactBlock10Checks.row06,
  RHFastWindow256CompactBlock10Checks.row07,
  RHFastWindow256CompactBlock10Checks.row08,
  RHFastWindow256CompactBlock10Checks.row09,
  RHFastWindow256CompactBlock10Checks.row10,
  RHFastWindow256CompactBlock10Checks.row11,
  RHFastWindow256CompactBlock10Checks.row12,
  RHFastWindow256CompactBlock10Checks.row13,
  RHFastWindow256CompactBlock10Checks.row14,
  RHFastWindow256CompactBlock10Checks.row15,
  RHFastWindow256CompactBlock10Checks.row16,
  RHFastWindow256CompactBlock10Checks.row17,
  RHFastWindow256CompactBlock10Checks.row18,
  RHFastWindow256CompactBlock10Checks.row19,
  RHFastWindow256CompactBlock10Checks.row20,
  RHFastWindow256CompactBlock10Checks.row21,
  RHFastWindow256CompactBlock10Checks.row22,
  RHFastWindow256CompactBlock10Checks.row23,
  RHFastWindow256CompactBlock10Checks.row24,
  RHFastWindow256CompactBlock10Checks.row25,
  RHFastWindow256CompactBlock10Checks.row26,
  RHFastWindow256CompactBlock10Checks.row27,
  RHFastWindow256CompactBlock10Checks.row28,
  RHFastWindow256CompactBlock10Checks.row29,
  RHFastWindow256CompactBlock10Checks.row30,
  RHFastWindow256CompactBlock10Checks.row31]
#print axioms solution
