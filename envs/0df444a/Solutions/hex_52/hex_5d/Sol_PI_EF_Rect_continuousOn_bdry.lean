-- Prove2me | solution 1 for PI.EF.Rect.continuousOn_bdry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:17.459465+00:00
-- url     : https://prove2.me/submissions/d2a9f7af-859e-4819-9b5e-e0d55aca4b08

import Mathlib
import Definitions.hex_2f.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectIntEqZeroOfDifferentiableOn
import Theorems.hex_14.hex_cc.Thm_PI_EF_Rect_rectBdry_subset
import Theorems.hex_c2.hex_da.Thm_PI_EF_Rect_le_of_mem_rectOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF PI.EF.Rect
open Complex MeasureTheory intervalIntegral Set Filter Topology Real
namespace PI.EF.Rect
theorem _root_.solution {h : ℂ → ℂ} {z w p : ℂ} (hp : p ∈ rectOpen z w)
    (hh : DifferentiableOn ℂ h (rectClosed z w)) : ContinuousOn h (rectBdry z w) :=
  hh.continuousOn.mono (rectBdry_subset (le_of_mem_rectOpen hp).1 (le_of_mem_rectOpen hp).2)
end PI.EF.Rect
