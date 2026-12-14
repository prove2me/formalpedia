-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.WeightCoefficients.measI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:32:01.619213+00:00
-- url     : https://prove2.me/submissions/c8b08042-a913-42ee-a873-aea2c2109df5

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
theorem solution {ν : Measure (GA E k)} [SFinite ν] {β : GA E k → ℝ≥0∞} (hβ : Measurable β) (g : GA E k) :
    Measurable fun r : GA E k => ∫⁻ h, β (r⁻¹ * h * g) ∂ν := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
