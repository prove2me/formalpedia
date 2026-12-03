-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.lint_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:40.762759+00:00
-- url     : https://prove2.me/submissions/c649f953-f69e-4944-9966-f9f18797d952

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Theorems.hex_86.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_vol_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
theorem _root_.solution (X : Data E r) (S : Set (V (Module.finrank ℂ (Frame X.Ψ r))))
    (g : V (Module.finrank ℂ (Frame X.Ψ r)) → ℝ≥0∞) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∫⁻ y in S, g y = c * ∫⁻ x in (chartE X) ⁻¹' S, g (chartE X x) := by
  obtain ⟨c, hc, hv⟩ := vol_eq X
  refine ⟨c, hc, ?_⟩
  rw [hv, Measure.restrict_smul, lintegral_smul_measure, MeasurableEquiv.restrict_map, lintegral_map_equiv]
  rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
