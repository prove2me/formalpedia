-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKEq1.law_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:23.907525+00:00
-- url     : https://prove2.me/submissions/8ae15ecd-2010-4bd8-84a9-33302078e3ce

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_d2.hex_48.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_lr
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
namespace PositivityTheory.AdelicQuotientData.PKEq1
theorem _root_.solution (hk : 1 ≤ k) (g : GA E k) (i : Fin k) : pInf E (lastRow g i) = (cInf g).val ⟨k - 1, by omega⟩ i :=
  law_lr hk (pInf E) g.val i
end PositivityTheory.AdelicQuotientData.PKEq1
