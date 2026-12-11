-- Prove2me | solution 2 for ExteriorOperatorJensen.unit_spectral_gap_cert_d4_r2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:06:59.939648+00:00
-- url     : https://prove2.me/submissions/fd81a01b-a4c6-422c-ad3a-fa19a26089db

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    160 * 42 + 160 * 5 = 47 * 160 ∧ 47 > 42 := by
  decide
