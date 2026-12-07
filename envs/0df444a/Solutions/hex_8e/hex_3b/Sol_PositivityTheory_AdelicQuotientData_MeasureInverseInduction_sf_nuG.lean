-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.MeasureInverseInduction.sf_nuG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:09:22.021484+00:00
-- url     : https://prove2.me/submissions/6bf005f7-bb5d-425f-ac21-2fcdf958c1d4

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_45.hex_c8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_MeasureInverseInduction
import Theorems.hex_03.hex_b3.Thm_PositivityTheory_AdelicQuotientData_MeasureInverseInduction_countGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open PositivityTheory.AdelicQuotientData.MeasureInverseInduction
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.MeasureInverseInduction
theorem _root_.solution (Γ : Set (GL (Fin k) E)) (d : ℕ) [SFinite (nuD E k d)] : SFinite (nuG Γ d) := by
  haveI : Countable (GL (Fin k) E) := countGL
  rw [nuG]; infer_instance
end PositivityTheory.AdelicQuotientData.MeasureInverseInduction
