-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_c5_mode_pi5_det_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:42:00.019165+00:00
-- url     : https://prove2.me/submissions/51d65a9d-4814-4489-83eb-4d009ccf9106

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) :
    let u := (g + D) * g
    let hdiag := ZSqrt5.mk (-5 * u) u
    let offSq := ZSqrt5.mk (30 * u * u) (-10 * u * u)
    ZSqrt5.sub (ZSqrt5.mul hdiag hdiag) offSq = ZSqrt5.ofInt 0 := by
  intro u hdiag offSq
  simp only [hdiag, offSq, ZSqrt5.sub, ZSqrt5.mul, ZSqrt5.ofInt]
  congr 1 <;> ring
