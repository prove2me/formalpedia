-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.VectorMeasureTranspose.Dt_trM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:15.67217+00:00
-- url     : https://prove2.me/submissions/f6574175-da3b-435d-8d2d-f0b9f7330bd7

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_3e.hex_56.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_VectorMeasureTranspose
import Theorems.hex_86.hex_ee.Thm_PositivityTheory_AdelicQuotientData_VectorMeasureTranspose_det_trM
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
open PositivityTheory.AdelicQuotientData.VectorMeasureTranspose
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.VectorMeasureTranspose
theorem _root_.solution (g : GA E k) : Dt (trM g) = Dt g := by
  unfold Dt
  rw [det_trM]
end PositivityTheory.AdelicQuotientData.VectorMeasureTranspose
