-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CosetIntegralMeasure.lint_nuG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:08:49.459824+00:00
-- url     : https://prove2.me/submissions/51cab147-2a5b-42b6-abf5-dc0b7d416d8c

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_d1.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CosetIntegralMeasure
import Theorems.hex_e9.hex_0a.Thm_PositivityTheory_AdelicQuotientData_CosetIntegralMeasure_meas_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CosetIntegralMeasure
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution (Γ : Set (GL (Fin k) E)) (d : ℕ) (F : GA E k → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F h ∂nuG Γ d = ∑' γ : Γ, ∫⁻ h, F (ratGL E k γ * h) ∂nuD E k d := by
  rw [nuG, lintegral_sum_measure]
  refine tsum_congr fun γ => ?_
  exact lintegral_map hF (meas_mul _)
