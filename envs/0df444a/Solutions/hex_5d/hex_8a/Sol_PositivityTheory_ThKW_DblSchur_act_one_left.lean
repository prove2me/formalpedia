-- Prove2me | solution 1 for PositivityTheory.ThKW.DblSchur.act_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:55:29.980716+00:00
-- url     : https://prove2.me/submissions/f0b48dea-e227-468c-9764-d32f6f0f70c2

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
import Definitions.hex_9e.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ComplexConjugate Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.DblSchur
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.DblTargetDelta PositivityTheory.ThKW.Dbl GlobalTheory.ThetaSchurF
open GlobalTheory.WeilSchrodinger.DblTargetF (dblG)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.DblSchur
theorem _root_.solution {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (h : GAF σ J) (x : WOF F E nS m) :
    actOF σ JS J 1 h x = (mtF σ J h * x : Matrix (Fin m) (Fin nS) (AEF F E)) := by
  unfold actOF
  rw [inv_one, show mtF σ JS 1 = 1 from rfl, Matrix.mul_one]
end PositivityTheory.ThKW.DblSchur
