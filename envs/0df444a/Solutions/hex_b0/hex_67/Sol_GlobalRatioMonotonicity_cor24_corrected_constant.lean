-- Prove2me | solution 1 for GlobalRatioMonotonicity.cor24_corrected_constant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:35:41.931204+00:00
-- url     : https://prove2.me/submissions/5b78276a-d0e6-4662-9fa3-0ce1c6208ed7

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution :
    let invz : Rat := 1 / 20
    let pref : Rat := 1 + invz / 2 + (3 / 8) * invz * invz
    let cross : Rat := (51 / 256 : Rat) + (45 / 1024 : Rat) * invz
    let num : Rat := pref * (102 / 100) + (84 / 100) + cross
    let den : Rat := 97 / 100
    cross = (825 / 4096 : Rat) ∧
    num / den = (5344953 / 2483200 : Rat) ∧
    num / den < (216 / 100 : Rat) ∧ (216 / 100 : Rat) < (5 / 2 : Rat) := by
  intro invz pref cross num den
  simp only [invz, pref, cross, num, den]; norm_num
