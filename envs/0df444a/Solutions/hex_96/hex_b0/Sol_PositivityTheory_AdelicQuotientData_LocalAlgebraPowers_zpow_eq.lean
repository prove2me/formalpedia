-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.LocalAlgebraPowers.zpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:24.50706+00:00
-- url     : https://prove2.me/submissions/5ed3ccb1-0f99-4e49-aa03-8b4bb8fe03a5

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_86.hex_63.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LocalAlgebraPowers
import Theorems.hex_f9.hex_fa.Thm_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_cast_eq_exp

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
open PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
variable {E : Type} [Field E] [NumberField E] {S : Finset (Pl E)}
theorem solution (w : Off E S) (j : ℤ) : (nq w : ℂ) ^ j = Complex.exp (j * Real.log (nq w)) := by
  rw [cast_eq_exp, ← Complex.exp_int_mul]
