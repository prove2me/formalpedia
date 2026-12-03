-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.vol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:04.296346+00:00
-- url     : https://prove2.me/submissions/e9a398a4-fe0e-4db6-be06-19612f29fb00

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Theorems.hex_9f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_haar_frame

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
theorem _root_.solution (X : Data E r) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) =
      c • Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume := by
  haveI := haar_frame X
  haveI : (Measure.map (chartE X) (volume : Measure (Frame X.Ψ r))).IsAddHaarMeasure :=
    (chartE X).isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r))))
    (Measure.map (chartE X) (volume : Measure (Frame X.Ψ r)))
  refine ⟨(volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))).addHaarScalarFactor
    (Measure.map (chartE X) volume), ENNReal.coe_lt_top, ?_⟩
  calc (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) = _ := h
    _ = _ := by rw [ENNReal.smul_def]; rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
