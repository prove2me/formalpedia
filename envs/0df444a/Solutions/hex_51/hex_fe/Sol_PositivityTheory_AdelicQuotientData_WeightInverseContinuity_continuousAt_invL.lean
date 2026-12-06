-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightInverseContinuity.continuousAt_invL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:58.479907+00:00
-- url     : https://prove2.me/submissions/b4bc445e-ae40-4c29-807c-7f141721000e

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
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
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.AdelicQuotientData.WeightInverseContinuity
theorem _root_.solution : ContinuousAt (invL (E := E) (a := a)) (oneL E a) := by
  have h : ContinuousAt (fun z : Matrix (Fin a) (Fin a) (Cinf E) => z⁻¹) 1 :=
    continuousAt_matrix_inv _ (by
      rw [Matrix.det_one]
      exact NormedRing.inverse_continuousAt (1 : (Cinf E)ˣ))
  exact h
end PositivityTheory.AdelicQuotientData.WeightInverseContinuity
