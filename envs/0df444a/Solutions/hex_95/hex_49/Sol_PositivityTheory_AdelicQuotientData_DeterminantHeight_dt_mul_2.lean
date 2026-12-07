-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.DeterminantHeight.dt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:21:26.051108+00:00
-- url     : https://prove2.me/submissions/639606eb-c8e3-4769-bf42-fba23488452a

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_66.hex_73.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_DeterminantHeight
import Theorems.hex_cc.hex_99.Thm_PositivityTheory_AdelicQuotientData_DeterminantHeight_dt_eq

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
open PositivityTheory.AdelicQuotientData.DeterminantHeight
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution (g h : GA E k) : Dt (g * h) = Dt g * Dt h := by
  rw [dt_eq, dt_eq, dt_eq, map_mul, map_mul, Positive.val_mul]
