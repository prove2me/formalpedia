-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_totalMass
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:21.935739+00:00
-- url     : https://prove2.me/submissions/1e53f008-99ce-43d6-90cb-ac0df85bfdd5

/-
SPDX-License-Identifier: Apache-2.0

Adapted from timmy's public Prove2Me submission
7aa2a4a0-e321-43a1-a1db-5368e452dcd4 (2026-11-30).
Original proof retrieved from:
https://prove2.me/api/v1/submissions/7aa2a4a0-e321-43a1-a1db-5368e452dcd4/solution

Modified on 2026-12-03: explicitly import the already proved theorem
QEC.Semantics.FiniteInstrument.sum_branchOperator_eq_inducedMap.
The original mathematical argument is retained. Revision 2 also supplies
a local two-case proof enumerating all one-check measurement syndromes.
Imported theorem ID: fe9569eb-893f-4e91-88f4-bd4c1b9e8534.
Its first accepted proof was submitted by marwahaha.

Public contributions are licensed under Apache-2.0 under the Prove2Me
terms effective 2026-09-24: https://prove2.me/terms
A copy of the license is distributed as LICENSE and by Prove2Me at
https://prove2.me/license
-/

import Theorems.hex_fe.hex_95.Thm_QEC_Semantics_FiniteInstrument_sum_branchOperator_eq_inducedMap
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
open AdaptiveIdealClifford PhaseInjection
open QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem hPhaseRaw_trace_one (h : DensityOperator QubitSpace) :
    LinearMap.trace Complex QubitSpace (hPhaseRaw h) = 1 := by
  rw [hPhaseRaw, UnitaryTransport.trace_conjOperator, h.trace_one]
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem observedRetrySyndromes_ne :
    observedRetrySyndrome true ≠ observedRetrySyndrome false := by
  intro h
  have hzero := congrFun h 0
  simp [observedRetrySyndrome, observedRetryOutcome] at hzero
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
/-- Every syndrome of the one-check measurement is one of its two outcomes. -/
private theorem retrySyndrome_univ :
    (Finset.univ : Finset (JointSyndrome (Fin 1))) =
      {observedRetrySyndrome true, observedRetrySyndrome false} := by
  classical
  ext syndrome
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hs : syndrome (0 : Fin 1) with
  | positive =>
      left
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [observedRetrySyndrome, observedRetryOutcome, hi] using hs
  | negative =>
      right
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [observedRetrySyndrome, observedRetryOutcome, hi] using hs
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem phaseBranchRaw_trace_sum
    (resource data : Operator QubitSpace) :
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
      LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
  let input := injectedInputRaw data resource
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
        LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input) +
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) := by
          simp [phaseBranchRaw, input, oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
          rw [← map_add, hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input
    _ = LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
          simp [input, injectedInputRaw, UnitaryTransport.trace_conjOperator,
            LinearMap.trace_tensorProduct']
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem rawMass_append (left right : List BK05RawLeaf) :
    rawMass (left ++ right) = rawMass left + rawMass right := by
  simp [rawMass]
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem hRetry_rawMass_eq_trace {q : Nat}
    (h : DensityOperator QubitSpace) (target : ZMod q) (remaining : Nat) :
    ∀ (position : ZMod q) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      rawMass (hRetry h target remaining position ledger history data) =
        (LinearMap.trace Complex QubitSpace data).re := by
  induction remaining with
  | zero =>
      intro position ledger history data
      by_cases htarget : position = target
      · simp [hRetry, htarget, rawMass, rawWeight]
      · simp [hRetry, htarget, rawMass, rawWeight]
  | succ remaining ih =>
      intro position ledger history data
      by_cases htarget : position = target
      · simp [hRetry, htarget, rawMass, rawWeight]
      · rw [hRetry, if_neg htarget, rawMass_append]
        rw [ih, ih]
        change
          (LinearMap.trace Complex QubitSpace (hStepRaw h true data)).re +
              (LinearMap.trace Complex QubitSpace (hStepRaw h false data)).re =
            (LinearMap.trace Complex QubitSpace data).re
        change
          (LinearMap.trace Complex QubitSpace
              (phaseBranchRaw (hPhaseRaw h) data true)).re +
              (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw (hPhaseRaw h) data false)).re =
            (LinearMap.trace Complex QubitSpace data).re
        have hsplit := congrArg Complex.re
          (phaseBranchRaw_trace_sum (hPhaseRaw h) data)
        rw [hPhaseRaw_trace_one] at hsplit
        simpa using hsplit
end QEC.Distillation.BK05TSemanticSchedule

theorem solution (h : DensityOperator QubitSpace) (target : ZMod 8) (blocks : Nat)
    (rho : DensityOperator QubitSpace) :
    rawMass (hActualRawTree h target blocks rho) = 1 := by
  rw [hActualRawTree, hRetry_rawMass_eq_trace, rho.trace_one]
  norm_num
