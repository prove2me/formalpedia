-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n5_xconv_lt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:43:06.251626+00:00
-- url     : https://prove2.me/submissions/1dc36b98-af58-4d05-be1a-329c271f1d9b

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    evalPolyZSqrt 41 [1, -25, 200, -600, 600, -120] (6, 1) = (-979, -79) := by
  decide
