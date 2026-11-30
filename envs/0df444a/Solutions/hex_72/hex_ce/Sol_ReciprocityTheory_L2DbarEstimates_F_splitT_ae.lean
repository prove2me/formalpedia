-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.splitT_ae
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:44:10.374015+00:00
-- url     : https://prove2.me/submissions/09c4814b-ffaf-4350-adad-8e2d3214b424

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_33.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_Localization_SplitTest
import Theorems.hex_b3.hex_19.Thm_ReciprocityTheory_L2DbarEstimates_F_splitT_ac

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
theorem _root_.solution {X : Type*} (ph : M → ℝ) (hph : Continuous ph) {F G : M → X}
    (h : F =ᵐ[wvol n z ph] G) : F =ᵐ[vol n z] G := (splitT_ac ph hph).ae_le h
end ReciprocityTheory.L2DbarEstimates.F
