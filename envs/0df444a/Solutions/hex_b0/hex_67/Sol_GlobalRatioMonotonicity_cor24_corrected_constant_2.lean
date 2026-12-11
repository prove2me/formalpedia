-- Prove2me | solution 2 for GlobalRatioMonotonicity.cor24_corrected_constant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:39:13.368703+00:00
-- url     : https://prove2.me/submissions/b8f25425-0668-4c6e-a6d2-9e5831e6ada6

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
  grind
