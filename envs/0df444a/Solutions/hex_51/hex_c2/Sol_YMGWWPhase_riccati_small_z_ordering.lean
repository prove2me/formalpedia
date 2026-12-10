-- Prove2me | solution 1 for YMGWWPhase.riccati_small_z_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:49:21.45028+00:00
-- url     : https://prove2.me/submissions/dbd5c6b8-af6b-49cb-b9a0-93bba257411b

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (k : Nat) (_hk : k >= 1) : 2 * k < 2 * (k + 1) := by omega
