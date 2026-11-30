-- Prove2me | solution 1 for MetricCodes.Spherical.HigherHierarchy.levelRate_nonneg_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:37.685478+00:00
-- url     : https://prove2.me/submissions/f2959af7-7276-493d-bfb4-82c359f5863f

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_e4.hex_02.Thm_MetricCodes_Spherical_HigherHierarchy_Interlacing_Phi_nonneg_refinement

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
theorem _root_.solution {r : ℕ} {s : ℝ}
    (h : (levelRateSet r s).Nonempty) :
    0 ≤ levelRate r s := by
  unfold levelRate
  apply le_csInf h
  rintro _ ⟨a, b, hinterlacing, _, rfl⟩
  exact hinterlacing.Phi_nonneg_refinement
end MetricCodes.Spherical.HigherHierarchy
