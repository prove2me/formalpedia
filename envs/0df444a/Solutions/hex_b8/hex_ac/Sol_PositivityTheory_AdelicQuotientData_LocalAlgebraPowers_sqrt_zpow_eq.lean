-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.LocalAlgebraPowers.sqrt_zpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:01.078272+00:00
-- url     : https://prove2.me/submissions/d81167c6-9aeb-47f3-a40c-95fe878159ba

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_86.hex_63.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LocalAlgebraPowers
import Theorems.hex_70.hex_1e.Thm_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_sqrtQ_eq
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
open PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
variable {E : Type} [Field E] [NumberField E] {S : Finset (Pl E)}
namespace PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
theorem _root_.solution (w : Off E S) (j : ℤ) :
    sqrtQ (w.1.adicCompletion E) ^ j = Complex.exp (j * (Real.log (nq w) / 2 : ℝ)) := by
  rw [sqrtQ_eq, ← Complex.exp_int_mul]
end PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
