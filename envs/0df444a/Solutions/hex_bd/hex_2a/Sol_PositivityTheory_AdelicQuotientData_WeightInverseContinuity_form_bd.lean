-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightInverseContinuity.form_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:17.661541+00:00
-- url     : https://prove2.me/submissions/bfc74f60-a0ff-44d6-9b5f-12ad218d4cd9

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
variable [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.WeightInverseContinuity
theorem _root_.solution (hG : CuspDecayShortRowColumn) (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) {π : CuspSub E a} (hπ : IsNormalised π)
    {θ : Sm E a} (hθ : θ ∈ π.V) : ∃ C, ∀ g, ‖θ.1 g‖ ≤ C * wt M g := by
  have h := (hG E a hk π hπ θ hθ 1).1
  have e : (fun g => θ.1 (g * 1)) = θ.1 := funext fun g => by rw [mul_one]
  rw [e] at h
  exact (hK1 E a hk).2.2.2.2.2 _ h M
end PositivityTheory.AdelicQuotientData.WeightInverseContinuity
