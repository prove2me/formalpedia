-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.lint_transfer
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:35:47.163735+00:00
-- url     : https://prove2.me/submissions/4fcb96a1-6a07-4579-bbe2-c20a1468f4f0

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
theorem _root_.solution (X : Data E r) (S : Set (V (Module.finrank ℂ (Frame X.Ψ r))))
    (g : V (Module.finrank ℂ (Frame X.Ψ r)) → ℝ≥0∞) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∫⁻ y in S, g y = c * ∫⁻ x in (chartE X) ⁻¹' S, g (chartE X x)  := by
  haveI h1 : (volume : Measure ℂ).IsAddHaarMeasure := inferInstance
  haveI h2 : (volume : Measure (Fin r → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure ℂ))
  haveI h3 : (volume : Measure (Fin r → Fin r → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure (Fin r → ℂ)))
  haveI h4 : (volume : Measure (Frame X.Ψ r)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : X.Ψ => (volume : Measure (Fin r → Fin r → ℂ)))
  haveI h5 : (Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))).IsAddHaarMeasure :=
    (chartE X).isAddHaarMeasure_map volume
  have hv : (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) =
      (Measure.addHaarScalarFactor (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) (Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume) : ℝ≥0∞) •
        Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨(Measure.addHaarScalarFactor (volume : Measure (V (Module.finrank ℂ (Frame X.Ψ r)))) (Measure.map (chartE X).toHomeomorph.toMeasurableEquiv volume) : ℝ≥0∞), ENNReal.coe_lt_top, ?_⟩
  have e1 := congrArg (fun μ : Measure (V (Module.finrank ℂ (Frame X.Ψ r))) => ∫⁻ y in S, g y ∂μ) hv
  simp only at e1
  rw [e1, Measure.restrict_smul, lintegral_smul_measure, MeasurableEquiv.restrict_map,
    lintegral_map_equiv, smul_eq_mul]
  rfl

