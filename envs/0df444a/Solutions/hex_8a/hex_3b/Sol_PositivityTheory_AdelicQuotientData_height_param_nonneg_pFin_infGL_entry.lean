-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.pFin_infGL_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:11:42.268727+00:00
-- url     : https://prove2.me/submissions/4fddc14b-4225-440d-affd-4f062c66cd4f

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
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
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution (x : GL (Fin k) (Cinf E)) (i j : Fin k) :
    pFin E ((infGL E k x : GA E k) i j) = (1 : GL (Fin k) (Af E)) i j :=
  congrArg (fun y : GL (Fin k) (Af E) => y i j) (pFin_infGL (E := E) x)
end PositivityTheory.AdelicQuotientData.height_param_nonneg
