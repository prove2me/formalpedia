-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n10_xconv_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:45:09.869327+00:00
-- url     : https://prove2.me/submissions/6a9ccea1-cfd8-4d11-86ef-200cfec6bd4c

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    ((10 : Int) * 16 * 16 - 4 * (10 - 2) * 16 * 5 - (10 - 4) * 25 < 0) ∧
    0 < evalPolyInt [1, -100, 4050, -86400, 1058400, -7620480, 31752000, -72576000, 81648000, -36288000, 3628800] 32 ∧
    0 < evalPolyInt [10, -900, 32400, -604800, 6350400, -38102400, 127008000, -217728000, 163296000, -36288000] 32 ∧
    0 < evalPolyInt [90, -7200, 226800, -3628800, 31752000, -152409600, 381024000, -435456000, 163296000] 32 ∧
    0 < evalPolyInt [720, -50400, 1360800, -18144000, 127008000, -457228800, 762048000, -435456000] 32 ∧
    0 < evalPolyInt [5040, -302400, 6804000, -72576000, 381024000, -914457600, 762048000] 32 ∧
    0 < evalPolyInt [30240, -1512000, 27216000, -217728000, 762048000, -914457600] 32 ∧
    0 < evalPolyInt [151200, -6048000, 81648000, -435456000, 762048000] 32 ∧
    0 < evalPolyInt [604800, -18144000, 163296000, -435456000] 32 ∧
    0 < evalPolyInt [1814400, -36288000, 163296000] 32 ∧
    0 < evalPolyInt [3628800, -36288000] 32 := by
  decide
