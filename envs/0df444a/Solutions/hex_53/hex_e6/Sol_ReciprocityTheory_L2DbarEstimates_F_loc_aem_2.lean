-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.loc_aem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:47.788649+00:00
-- url     : https://prove2.me/submissions/bfd44300-80fd-45a6-bc4a-199073ea8966

import Mathlib
import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_52.hex_aa.Def_ReciprocityTheory_L2DbarEstimates_Localization_LocalizeA
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
theorem solution {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] (μ : Measure M)
    (a : M → E) (h : AEStronglyMeasurable a μ) :
    AEMeasurable (fun x => ENNReal.ofReal (‖a x‖ ^ 2 * Real.exp (-(fun _ : M => (0 : ℝ)) x))) μ := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
