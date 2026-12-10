-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.block_diagonal_center_cmi_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:59:20.116296+00:00
-- url     : https://prove2.me/submissions/585027ce-9fd9-4cf7-afc1-2f64598473b2

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution
    (hAB hBC hB hABC qAB qBC qB qABC : Int) :
    (hAB + qAB) + (hBC + qBC) - (hB + qB) - (hABC + qABC) =
    (hAB + hBC - hB - hABC) + (qAB + qBC - qB - qABC) := by
  omega
