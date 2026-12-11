-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_c5_mode_pi5_det_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:31:56.958921+00:00
-- url     : https://prove2.me/submissions/2671385a-aac1-40ea-9d5f-5dbd59d706c9

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_d3.hex_e7.Thm_CoadjointFlagSync_pi5_det_zero_core

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) :
    let u := (g + D) * g
    let hdiag := ZSqrt5.mk (-5 * u) u
    let offSq := ZSqrt5.mk (30 * u * u) (-10 * u * u)
    ZSqrt5.sub (ZSqrt5.mul hdiag hdiag) offSq = ZSqrt5.ofInt 0 :=
  pi5_det_zero_core ((g + D) * g)
