-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n9_xconv_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:44:52.866748+00:00
-- url     : https://prove2.me/submissions/75313445-c6bc-4b15-9c27-30b47aa8fac7

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    ((9 : Int) * 3 * 3 - 4 * (9 - 2) * 3 - (9 - 4) < 0) ∧
    0 < evalPolyInt [1, -81, 2592, -42336, 381024, -1905120, 5080320, -6531840, 3265920, -362880] 27 ∧
    0 < evalPolyInt [9, -648, 18144, -254016, 1905120, -7620480, 15240960, -13063680, 3265920] 27 ∧
    0 < evalPolyInt [72, -4536, 108864, -1270080, 7620480, -22861440, 30481920, -13063680] 27 ∧
    0 < evalPolyInt [504, -27216, 544320, -5080320, 22861440, -45722880, 30481920] 27 ∧
    0 < evalPolyInt [3024, -136080, 2177280, -15240960, 45722880, -45722880] 27 ∧
    0 < evalPolyInt [15120, -544320, 6531840, -30481920, 45722880] 27 ∧
    0 < evalPolyInt [60480, -1632960, 13063680, -30481920] 27 ∧
    0 < evalPolyInt [181440, -3265920, 13063680] 27 ∧
    0 < evalPolyInt [362880, -3265920] 27 := by
  decide
