-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.splitT_ac
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:38:10.024838+00:00
-- url     : https://prove2.me/submissions/6714bca4-8915-4272-91e1-bac11c7942e1

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_33.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_Localization_SplitTest
import Theorems.hex_d4.hex_f9.Thm_ReciprocityTheory_L2DbarEstimates_F_splitT_meas_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {z : M → V n}
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (ph : M → ℝ) (hph : Continuous ph) : vol n z ≪ wvol n z ph := by
  unfold wvol
  refine withDensity_absolutelyContinuous' (splitT_meas_dens ph hph).aemeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.exp_pos]
end ReciprocityTheory.L2DbarEstimates.F
