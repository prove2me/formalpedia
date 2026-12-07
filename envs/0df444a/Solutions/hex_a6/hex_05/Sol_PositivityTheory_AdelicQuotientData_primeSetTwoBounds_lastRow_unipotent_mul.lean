-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.lastRow_unipotent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:12.749973+00:00
-- url     : https://prove2.me/submissions/7bb775c5-0e1d-470e-9ade-d0c9641ef18f

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_29.hex_8b.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_unipotent_last_row_identity
import Theorems.hex_68.hex_7c.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_mul_row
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
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution (u g : GA E k) (hu : UU 0 u) : lastRow (u * g) = lastRow g := by
  funext c
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Units.val_mul, mul_row _ _ i (fun l => unipotent_last_row_identity hu i l hi)]
  · rfl
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds
