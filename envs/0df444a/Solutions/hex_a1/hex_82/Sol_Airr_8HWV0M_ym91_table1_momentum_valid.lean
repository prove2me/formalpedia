-- Prove2me | solution 1 for Airr_8HWV0M.ym91_table1_momentum_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:23:17.039093+00:00
-- url     : https://prove2.me/submissions/059af03e-30c0-4a59-b8ed-1f506d7ce649

import Definitions.hex_fb.hex_f4.Def_MesonDispersionCerts_8HWV0M

open Airr_8HWV0M

theorem solution : allCheck checkMom table1 = true := rfl
