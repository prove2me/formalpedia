-- Prove2me | solution 1 for FirstPassageLinearTransport.timeSupportCriticalExponent_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:38:52.817997+00:00
-- url     : https://prove2.me/submissions/e009b0dc-b121-4fb9-a9a1-eb4d067d8f63

import Definitions.hex_97.hex_c6.Def_FirstPassageLinearTransport_ShrinkingHighDensity
import Definitions.hex_39.hex_e2.Def_FirstPassageLinearTransport_FixedPolylogParameters
import Definitions.hex_c0.hex_bd.Def_FirstPassageLinearTransport_ShrinkingParameters
import Theorems.hex_7f.hex_d1.Thm_FirstPassageLinearTransport_fixedPolylogCriticalExponent_gt_one


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    1 / 2 < timeSupportCriticalExponent := by
  unfold timeSupportCriticalExponent
  linarith [fixedPolylogCriticalExponent_gt_one]
end FirstPassageLinearTransport
