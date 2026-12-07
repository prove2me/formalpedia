-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.cubicPeriodConstant.blkU_unipotent_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:04.331047+00:00
-- url     : https://prove2.me/submissions/9e46f8c1-ad33-4d14-90e9-789ceb63591b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_77.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CubicPeriodConstant
import Theorems.hex_e7.hex_93.Thm_PositivityTheory_AdelicQuotientData_cubicPeriodConstant_blkU_low
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open PositivityTheory.AdelicQuotientData.cubicPeriodConstant
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.cubicPeriodConstant
theorem _root_.solution {j : ℕ} (x : UnipotentBlockColumnIndex k j j → Ad E) : UU 0 (blkU x : GA E k) := by
  refine ⟨fun i c h => ?_, fun i => ?_, fun i c h => absurd h (Nat.not_lt_zero _)⟩
  · rw [blkU_low x i c h.le, Matrix.one_apply_ne (ne_of_gt h)]
  · rw [blkU_low x i i le_rfl, Matrix.one_apply_eq]
end PositivityTheory.AdelicQuotientData.cubicPeriodConstant
