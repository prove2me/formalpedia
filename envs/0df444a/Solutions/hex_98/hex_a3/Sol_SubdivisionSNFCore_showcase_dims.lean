-- Prove2me | solution 1 for SubdivisionSNFCore.showcase_dims
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:24:19.476977+00:00
-- url     : https://prove2.me/submissions/f4904635-3319-43fa-974b-b5ed8801c92f

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution :
    (2 * 10 + 2 * 4 = 28) ∧ (3 * 6 + 4 = 22) ∧ (18 + 3 + 3 + 1 = 25) := by
  decide
