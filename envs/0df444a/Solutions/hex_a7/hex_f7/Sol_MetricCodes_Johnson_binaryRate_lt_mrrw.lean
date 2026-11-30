-- Prove2me | solution 1 for MetricCodes.Johnson.binaryRate_lt_mrrw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:32.365393+00:00
-- url     : https://prove2.me/submissions/968231f6-7bff-44aa-957f-51ed1c8fed04

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_65.hex_09.Thm_MetricCodes_MRRW_strict_mrrw2
import Theorems.hex_69.hex_4a.Thm_MetricCodes_Johnson_binaryRate_le_combinedVariationalRate

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Topology
open MetricCodes.Johnson.Asymptotics
namespace MetricCodes.Johnson
theorem _root_.solution
    {d : ℝ} (hd : 0 < d) (hdhalf : d < (1 : ℝ) / 2) :
    MetricCodes.Hamming.binaryRate d < mrrwRate d := by
  exact (binaryRate_le_combinedVariationalRate hd hdhalf).trans_lt
    (MetricCodes.MRRW.strict_mrrw2 hd hdhalf)
end MetricCodes.Johnson
