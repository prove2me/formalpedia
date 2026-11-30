-- Prove2me | solution 1 for MetricCodes.Spherical.HigherHierarchy.localizedRowRate_lt_localizedLevelRate_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:40.232469+00:00
-- url     : https://prove2.me/submissions/9bbbbd1d-e27c-4da0-9952-d327820ad877

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_96.hex_b7.Thm_MetricCodes_Spherical_HigherHierarchy_localized_row_lt_level_zero

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
namespace MetricCodes.Spherical.HigherHierarchy
theorem _root_.solution
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    localizedRowRate s < localizedLevelRate 0 s := by
  unfold localizedRowRate localizedLevelRate
  exact localized_row_lt_level_zero hs hs'
end MetricCodes.Spherical.HigherHierarchy
