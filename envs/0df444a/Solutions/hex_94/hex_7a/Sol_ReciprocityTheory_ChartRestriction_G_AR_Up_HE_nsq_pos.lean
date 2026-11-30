-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.nsq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:44:16.966121+00:00
-- url     : https://prove2.me/submissions/6fae97c7-c436-4264-a987-861b42132060

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution {s : Fin n → V n → ℂ} {y : V n} {k : Fin n} (h : s k y ≠ 0) : 0 < nsq s y := by
  unfold nsq
  exact lt_of_lt_of_le (Complex.normSq_pos.2 h)
    (Finset.single_le_sum (f := fun j => Complex.normSq (s j y)) (fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ k))
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
