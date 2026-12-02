-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.vol_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:34:06.56795+00:00
-- url     : https://prove2.me/submissions/71dd005c-ac02-4e44-9f34-e3240da5ee6c

import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
theorem _root_.solution (X : Data E r) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) =
      c • Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume  := by
  haveI h1 : (volume : Measure ℂ).IsAddHaarMeasure := inferInstance
  haveI h2 : (volume : Measure (Fin r → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure ℂ))
  haveI h3 : (volume : Measure (Fin r → Fin r → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure (Fin r → ℂ)))
  haveI h4 : (volume : Measure (Frame X.Ψ r)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : X.Ψ => (volume : Measure (Fin r → Fin r → ℂ)))
  haveI h5 : (Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))).IsAddHaarMeasure :=
    (chartE X).isAddHaarMeasure_map volume
  refine ⟨(Measure.addHaarScalarFactor (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) (Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume) : ℝ≥0∞), ENNReal.coe_lt_top, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul _ _

