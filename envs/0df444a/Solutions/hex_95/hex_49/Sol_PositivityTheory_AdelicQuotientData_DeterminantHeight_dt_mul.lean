-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.DeterminantHeight.dt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:52.010938+00:00
-- url     : https://prove2.me/submissions/691b6316-50db-469e-aa84-9ba707956b13

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_66.hex_73.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_DeterminantHeight
import Theorems.hex_cc.hex_99.Thm_PositivityTheory_AdelicQuotientData_DeterminantHeight_dt_eq
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
namespace PositivityTheory.AdelicQuotientData.DeterminantHeight
theorem _root_.solution (g h : GA E k) : Dt (g * h) = Dt g * Dt h := by
  rw [dt_eq, dt_eq, dt_eq, map_mul, map_mul, Positive.val_mul]
end PositivityTheory.AdelicQuotientData.DeterminantHeight
