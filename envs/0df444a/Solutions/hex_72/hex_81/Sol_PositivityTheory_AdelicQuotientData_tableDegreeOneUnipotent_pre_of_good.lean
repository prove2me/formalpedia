-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent.pre_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:20.235685+00:00
-- url     : https://prove2.me/submissions/12d26a45-4a4e-4a26-b341-a32fa29e51cd

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_ec.hex_6d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TableDegreeOneUnipotent
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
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
open PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent
namespace PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent
theorem _root_.solution {E : Type} [Field E] [NumberField E] {k : ℕ} {ψ : AddChar (Ad E) ℂ} {m : ℕ}
    {f : GA E k → ℂ} (h : Good ψ m f) : Pre ψ m f :=
  ⟨h.cont, h.left, h.law⟩
end PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent
