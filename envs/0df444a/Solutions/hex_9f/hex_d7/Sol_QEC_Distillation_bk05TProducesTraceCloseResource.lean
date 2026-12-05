-- Prove2me | solution 1 for QEC.Distillation.bk05TProducesTraceCloseResource
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:38:00.903576+00:00
-- url     : https://prove2.me/submissions/9e160dc8-65bc-4ec3-b351-6e9b9988150b

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
import Theorems.hex_5a.hex_3d.Thm_QEC_Distillation_BK05T_bk05TFidelityError_lt_threshold_iff

import Theorems.hex_5a.hex_3d.Thm_QEC_Distillation_BK05T_bk05TFidelityError_lt_threshold_iff
import Theorems.hex_6a.hex_27.Thm_QEC_Distillation_BK05T_bk05TFidelityDistillation
import Theorems.hex_c6.hex_e1.Thm_QEC_Distillation_bk05TCompleteSemanticSchedule_rootOutput_eq_diagonalInput
import Theorems.hex_f9.hex_c1.Thm_QEC_Distillation_tDiagonalInput_traceNorm_sub_tMagicState_le
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
private theorem countFiveAryLeaves
    (rho : DensityOperator QubitSpace)
    (hthreshold : tInitialError rho < BK05T.bk05TThreshold) (rounds : Nat) :
    BK05TSemanticSchedule.leafCount
        (bk05TCompleteSemanticSchedule rho hthreshold rounds) = 5 ^ rounds := by
  induction rounds with
  | zero => rfl
  | succ depth ih =>
      simp [bk05TCompleteSemanticSchedule, BK05TSemanticSchedule.leafCount, ih,
        Nat.pow_succ, Nat.mul_comm]
theorem solution
    (rho : DensityOperator QubitSpace)
    (hfidelity : BK05T.bk05TFidelityThreshold < tFidelity rho)
    (eta : Real) (heta : 0 < eta) :
    ∃ rounds : Nat,
      traceNorm
        ((BK05TSemanticSchedule.rootOutput
          (bk05TCompleteSemanticSchedule rho
            ((BK05T.bk05TFidelityError_lt_threshold_iff rho).mpr hfidelity)
            rounds)).toOperator - tMagicState.toOperator) < eta /\
      BK05TSemanticSchedule.leafCount
        (bk05TCompleteSemanticSchedule rho
          ((BK05T.bk05TFidelityError_lt_threshold_iff rho).mpr hfidelity)
          rounds) = 5 ^ rounds := by
  let hthreshold : tInitialError rho < BK05T.bk05TThreshold :=
    (BK05T.bk05TFidelityError_lt_threshold_iff rho).mpr hfidelity
  have hdistillation :=
    BK05T.bk05TFidelityDistillation rho hfidelity (eta / 2) (by linarith)
  obtain ⟨rounds, hrounds⟩ := hdistillation.2.2
  refine ⟨rounds, ?_, countFiveAryLeaves rho hthreshold rounds⟩
  calc
    traceNorm
        ((BK05TSemanticSchedule.rootOutput
          (bk05TCompleteSemanticSchedule rho hthreshold rounds)).toOperator -
          tMagicState.toOperator) =
      traceNorm
        ((BK05T.tDiagonalInput (tIteration rho rounds)
          (tIteration_bounds rho hthreshold rounds).1
          (tIteration_le_one rho hthreshold rounds)).toOperator -
          tMagicState.toOperator) := by
        rw [bk05TCompleteSemanticSchedule_rootOutput_eq_diagonalInput
          rho hthreshold rounds]
    _ <= 2 * tIteration rho rounds :=
      tDiagonalInput_traceNorm_sub_tMagicState_le (tIteration rho rounds)
        (tIteration_bounds rho hthreshold rounds).1
        (tIteration_le_one rho hthreshold rounds)
    _ < eta := by linarith
