-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.cs_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:02:59.836261+00:00
-- url     : https://prove2.me/submissions/0505eb47-0061-4a94-b6af-6b78ef55d3d6

import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_53.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPf
import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution {ι : Type*} (u v : ι → ℝ≥0∞) :
    ∑' i, u i * v i ≤ (∑' i, u i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' i, v i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ i ∈ s, u i * v i
      ≤ (∑ i ∈ s, u i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑ i ∈ s, v i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        first
          | exact ENNReal.inner_le_Lp_mul_Lq s u v .two_two
          | exact ENNReal.inner_le_Lp_mul_Lq s u v Real.HolderConjugate.two_two
    _ ≤ _ := by
        gcongr
        · exact ENNReal.sum_le_tsum s
        · exact ENNReal.sum_le_tsum s
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
