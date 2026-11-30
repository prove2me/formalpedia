-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_new256_compact_block31
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T16:42:19.578081+00:00
-- url     : https://prove2.me/submissions/8de29919-5fcd-456b-b79c-3eb158076f92

import Definitions.hex_7c.hex_d5.Def_TaoFivePrimes_RHBatch01New256CompactReference
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RHBatch01New256Block31Checks
theorem row00 : RHBatch01New256CompactReference.checked (992+0)=true := by decide +kernel
theorem row01 : RHBatch01New256CompactReference.checked (992+1)=true := by decide +kernel
theorem row02 : RHBatch01New256CompactReference.checked (992+2)=true := by decide +kernel
theorem row03 : RHBatch01New256CompactReference.checked (992+3)=true := by decide +kernel
theorem row04 : RHBatch01New256CompactReference.checked (992+4)=true := by decide +kernel
theorem row05 : RHBatch01New256CompactReference.checked (992+5)=true := by decide +kernel
theorem row06 : RHBatch01New256CompactReference.checked (992+6)=true := by decide +kernel
theorem row07 : RHBatch01New256CompactReference.checked (992+7)=true := by decide +kernel
theorem row08 : RHBatch01New256CompactReference.checked (992+8)=true := by decide +kernel
theorem row09 : RHBatch01New256CompactReference.checked (992+9)=true := by decide +kernel
theorem row10 : RHBatch01New256CompactReference.checked (992+10)=true := by decide +kernel
theorem row11 : RHBatch01New256CompactReference.checked (992+11)=true := by decide +kernel
theorem row12 : RHBatch01New256CompactReference.checked (992+12)=true := by decide +kernel
theorem row13 : RHBatch01New256CompactReference.checked (992+13)=true := by decide +kernel
theorem row14 : RHBatch01New256CompactReference.checked (992+14)=true := by decide +kernel
theorem row15 : RHBatch01New256CompactReference.checked (992+15)=true := by decide +kernel
theorem row16 : RHBatch01New256CompactReference.checked (992+16)=true := by decide +kernel
theorem row17 : RHBatch01New256CompactReference.checked (992+17)=true := by decide +kernel
theorem row18 : RHBatch01New256CompactReference.checked (992+18)=true := by decide +kernel
theorem row19 : RHBatch01New256CompactReference.checked (992+19)=true := by decide +kernel
theorem row20 : RHBatch01New256CompactReference.checked (992+20)=true := by decide +kernel
theorem row21 : RHBatch01New256CompactReference.checked (992+21)=true := by decide +kernel
theorem row22 : RHBatch01New256CompactReference.checked (992+22)=true := by decide +kernel
theorem row23 : RHBatch01New256CompactReference.checked (992+23)=true := by decide +kernel
theorem row24 : RHBatch01New256CompactReference.checked (992+24)=true := by decide +kernel
theorem row25 : RHBatch01New256CompactReference.checked (992+25)=true := by decide +kernel
theorem row26 : RHBatch01New256CompactReference.checked (992+26)=true := by decide +kernel
theorem row27 : RHBatch01New256CompactReference.checked (992+27)=true := by decide +kernel
theorem row28 : RHBatch01New256CompactReference.checked (992+28)=true := by decide +kernel
theorem row29 : RHBatch01New256CompactReference.checked (992+29)=true := by decide +kernel
theorem row30 : RHBatch01New256CompactReference.checked (992+30)=true := by decide +kernel
theorem row31 : RHBatch01New256CompactReference.checked (992+31)=true := by decide +kernel
end RHBatch01New256Block31Checks

theorem solution : RHBatch01New256CompactReference.block 992 32=true := by
 simp only [RHBatch01New256CompactReference.block,List.range_succ,List.range_zero,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
  RHBatch01New256Block31Checks.row00,RHBatch01New256Block31Checks.row01,RHBatch01New256Block31Checks.row02,RHBatch01New256Block31Checks.row03,RHBatch01New256Block31Checks.row04,RHBatch01New256Block31Checks.row05,RHBatch01New256Block31Checks.row06,RHBatch01New256Block31Checks.row07,RHBatch01New256Block31Checks.row08,RHBatch01New256Block31Checks.row09,RHBatch01New256Block31Checks.row10,RHBatch01New256Block31Checks.row11,RHBatch01New256Block31Checks.row12,RHBatch01New256Block31Checks.row13,RHBatch01New256Block31Checks.row14,RHBatch01New256Block31Checks.row15,RHBatch01New256Block31Checks.row16,RHBatch01New256Block31Checks.row17,RHBatch01New256Block31Checks.row18,RHBatch01New256Block31Checks.row19,RHBatch01New256Block31Checks.row20,RHBatch01New256Block31Checks.row21,RHBatch01New256Block31Checks.row22,RHBatch01New256Block31Checks.row23,RHBatch01New256Block31Checks.row24,RHBatch01New256Block31Checks.row25,RHBatch01New256Block31Checks.row26,RHBatch01New256Block31Checks.row27,RHBatch01New256Block31Checks.row28,RHBatch01New256Block31Checks.row29,RHBatch01New256Block31Checks.row30,RHBatch01New256Block31Checks.row31]
#print axioms solution
