-- Prove2me | solution 1 for GlobalTheory.twEst_deriv_cut_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:41:43.614243+00:00
-- url     : https://prove2.me/submissions/1c7d8863-b3f1-4f49-a08f-2f64142e59f3

import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_31.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffHoloSmoothDbarFormulaStatement
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLogTwistInequalitiesStatement
import Definitions.hex_3f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormTwistedWeightLowerBoundStatement
import Definitions.hex_df.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseAbsorptionTwistedStatement
import Definitions.hex_5d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExtensionEtaleSteinSqIntegrable
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory
theorem _root_.solution (T : ℝ) (θ : ℝ → ℝ) (hθ : IsCut T θ) (s : ℝ)
    (hs : ¬ (-T - 1 ≤ s ∧ s ≤ -T + 1)) : deriv θ s = 0  := by
  rcases not_and_or.1 hs with h | h
  · have e : θ =ᶠ[nhds s] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds (show s ∈ Set.Iio (-T - 1) from not_le.1 h)] with x hx
      exact hθ.2.1 x (le_of_lt hx)
    rw [e.deriv_eq, deriv_const]
  · have e : θ =ᶠ[nhds s] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Set.Ioi (-T + 1) from not_le.1 h)] with x hx
      exact hθ.2.2.1 x (le_of_lt hx)
    rw [e.deriv_eq, deriv_const]

