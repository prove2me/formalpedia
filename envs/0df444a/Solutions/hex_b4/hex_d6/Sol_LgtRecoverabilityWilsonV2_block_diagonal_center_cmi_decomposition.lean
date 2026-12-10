-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.block_diagonal_center_cmi_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:46.591769+00:00
-- url     : https://prove2.me/submissions/79d0f946-d9f5-497f-8977-d9016754bf31

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution
    (hAB hBC hB hABC qAB qBC qB qABC : Int) :
    (hAB + qAB) + (hBC + qBC) - (hB + qB) - (hABC + qABC) =
    (hAB + hBC - hB - hABC) + (qAB + qBC - qB - qABC) := by
  omega
