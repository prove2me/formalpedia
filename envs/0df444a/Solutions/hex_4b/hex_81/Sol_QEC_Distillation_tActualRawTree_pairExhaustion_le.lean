-- Prove2me | solution 1 for QEC.Distillation.tActualRawTree_pairExhaustion_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:08:49.734005+00:00
-- url     : https://prove2.me/submissions/d2966455-f9f7-4fe9-b69a-cac5fa7fe03e

import Mathlib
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
import Theorems.hex_2c.hex_95.Thm_QEC_Distillation_tRejectedDataRaw_discardsFullPair
import Theorems.hex_fe.hex_95.Thm_QEC_Semantics_FiniteInstrument_sum_branchOperator_eq_inducedMap
import Theorems.hex_f7.hex_55.Thm_QEC_Semantics_ThermalEncoding_tensorMap_positive
import Theorems.hex_d8.hex_c5.Thm_QEC_Distillation_OneQubitMagic_sourceTDensity_eq_tMagicState
import Theorems.hex_d4.hex_69.Thm_QEC_Semantics_QuditSubsystem_conjOperator_rankOne
import Theorems.hex_b3.hex_0b.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_branchOperator
import Theorems.hex_7e.hex_10.Thm_QEC_Semantics_DensityOperator_comp_pureOfNonzero_adjoint
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_22.hex_8e.Thm_QEC_Distillation_TwoQubit_zzOddBranchDensity_toOperator
import Theorems.hex_d6.hex_2a.Thm_QEC_Distillation_PhaseInjection_jointProjector_negative
import Theorems.hex_a7.hex_d5.Thm_QEC_Distillation_TwoQubit_zzOddBranchState_rescale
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

-- Adapted from https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean
namespace QEC.Distillation.PairExhaustionProof

-- Universality.lean, lines 931–959
private theorem retrySyndrome_univ :
    (Finset.univ : Finset (JointSyndrome (Fin 1))) =
      {observedRetrySyndrome true, observedRetrySyndrome false} := by
  ext syndrome
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
  have hcases : syndrome = observedRetrySyndrome true ∨
      syndrome = observedRetrySyndrome false := by
    cases h : syndrome 0 with
    | positive =>
        left
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
    | negative =>
        right
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
  constructor
  · intro _
    exact hcases
  · intro _
    trivial

private theorem observedRetrySyndromes_ne :
    observedRetrySyndrome true ≠ observedRetrySyndrome false := by
  intro h
  have hzero := congrFun h 0
  simp [observedRetrySyndrome, observedRetryOutcome] at hzero

-- Universality.lean, lines 963–997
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

-- Universality.lean, lines 1031–1045
private theorem injectedInputRaw_positive (data resource : Operator QubitSpace)
    (hdata : LinearMap.IsPositive data) (hresource : LinearMap.IsPositive resource) :
    LinearMap.IsPositive (injectedInputRaw data resource) := by
  unfold injectedInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive data resource hdata hresource

private theorem phaseBranchRaw_positive (resource data : Operator QubitSpace)
    (hresource : LinearMap.IsPositive resource) (hdata : LinearMap.IsPositive data)
    (coin : Bool) :
    LinearMap.IsPositive (phaseBranchRaw resource data coin) := by
  unfold phaseBranchRaw
  apply oneShotPostprocess.map_positive
  apply zzMeasurement.instrument.branchOperator_positive
  exact injectedInputRaw_positive data resource hdata hresource

-- Universality.lean, lines 1057–1085
private theorem tPairInputRaw_positive (t : DensityOperator QubitSpace) :
    LinearMap.IsPositive (tPairInputRaw t) := by
  unfold tPairInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive t.toOperator t.toOperator t.positive t.positive

private theorem tPairBranchRaw_positive (t : DensityOperator QubitSpace) (coin : Bool) :
    LinearMap.IsPositive (tPairBranchRaw t coin) := by
  unfold tPairBranchRaw
  apply zzMeasurement.instrument.branchOperator_positive
  exact tPairInputRaw_positive t

private theorem tAcceptedPhaseRaw_positive (t : DensityOperator QubitSpace) :
    LinearMap.IsPositive (tAcceptedPhaseRaw t) := by
  unfold tAcceptedPhaseRaw
  apply (QuantumChannel.unitaryConj hadamardTransport).map_positive
  apply oneShotPostprocess.map_positive
  exact tPairBranchRaw_positive t true

private theorem tRejectedDataRaw_positive (data : Operator QubitSpace)
    (t : DensityOperator QubitSpace) (hdata : LinearMap.IsPositive data) :
    LinearMap.IsPositive (tRejectedDataRaw data t) := by
  unfold tRejectedDataRaw
  change LinearMap.IsPositive
    ((partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
      (TensorProduct.map data (tPairBranchRaw t false)))
  apply (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).map_positive
  exact ThermalEncoding.tensorMap_positive data (tPairBranchRaw t false) hdata
    (tPairBranchRaw_positive t false)

-- Universality.lean, lines 1799–1857
private theorem tSupply_outcome_data_positive
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) :
    ∀ (ledger : ResourceLedger BK05ResourceToken) (history : List Bool)
      (data : Operator QubitSpace),
      LinearMap.IsPositive data → ∀ outcome,
        outcome ∈ tSupply t pairAttempts ledger history data →
          LinearMap.IsPositive
            (match outcome with
              | .accepted _ _ nextData _ => nextData
              | .exhausted _ _ nextData => nextData) := by
  induction pairAttempts with
  | zero =>
      intro ledger history data hdata outcome hmem
      simp [tSupply] at hmem
      subst outcome
      exact hdata
  | succ attempts ih =>
      intro ledger history data hdata outcome hmem
      let nextLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      rw [tSupply] at hmem
      change outcome ∈
        .accepted nextLedger (true :: history) data (tAcceptedPhaseRaw t) ::
          tSupply t attempts nextLedger (false :: history) (tRejectedDataRaw data t) at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · subst outcome
        exact hdata
      · exact ih nextLedger (false :: history) (tRejectedDataRaw data t)
          (tRejectedDataRaw_positive data t hdata) outcome htail

private theorem tSupply_accepted_phase_positive
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) :
    ∀ (ledger : ResourceLedger BK05ResourceToken) (history : List Bool)
      (data : Operator QubitSpace) (nextLedger : ResourceLedger BK05ResourceToken)
      (nextHistory : List Bool) (nextData phaseResource : Operator QubitSpace),
      BK05TSupplyOutcome.accepted nextLedger nextHistory nextData phaseResource ∈
        tSupply t pairAttempts ledger history data →
          LinearMap.IsPositive phaseResource := by
  induction pairAttempts with
  | zero =>
      intro ledger history data nextLedger nextHistory nextData phaseResource hmem
      simp [tSupply] at hmem
  | succ attempts ih =>
      intro ledger history data nextLedger nextHistory nextData phaseResource hmem
      let supplierLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      rw [tSupply] at hmem
      change BK05TSupplyOutcome.accepted nextLedger nextHistory nextData phaseResource ∈
        .accepted supplierLedger (true :: history) data (tAcceptedPhaseRaw t) ::
          tSupply t attempts supplierLedger (false :: history) (tRejectedDataRaw data t) at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · have hphase : phaseResource = tAcceptedPhaseRaw t := by
          have hprojected := congrArg (fun outcome : BK05TSupplyOutcome =>
            match outcome with
            | .accepted _ _ _ resource => resource
            | .exhausted _ _ _ => 0) hhead
          simpa using hprojected
        rw [hphase]
        exact tAcceptedPhaseRaw_positive t
      · exact ih supplierLedger (false :: history) (tRejectedDataRaw data t)
          nextLedger nextHistory nextData phaseResource htail

-- Universality.lean, lines 2200–2204
private theorem rawMassOfKind_append (kind : BK05RawLeafKind)
    (left right : List BK05RawLeaf) :
    rawMassOfKind kind (left ++ right) =
      rawMassOfKind kind left + rawMassOfKind kind right := by
  simp [rawMassOfKind, rawMass]

-- Universality.lean, lines 2577–2581
private def tSupplyExhaustedMass (outcomes : List BK05TSupplyOutcome) : Real :=
  (outcomes.map fun outcome =>
    match outcome with
    | .accepted _ _ _ _ => 0
    | .exhausted _ _ data => (LinearMap.trace Complex QubitSpace data).re).sum

-- Universality.lean, lines 2585–2592
private def tSupplyAcceptedPhaseMass (coin : Bool)
    (outcomes : List BK05TSupplyOutcome) : Real :=
  (outcomes.map fun outcome =>
    match outcome with
    | .accepted _ _ data phaseResource =>
        (LinearMap.trace Complex QubitSpace
          (phaseBranchRaw phaseResource data coin)).re
    | .exhausted _ _ _ => 0).sum

-- Universality.lean, lines 1456–1495
private theorem tPairBranchRaw_trace_sum (t : DensityOperator QubitSpace) :
    LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) +
        LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false) = 1 := by
  let input := tPairInputRaw t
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
    LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) +
        LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
            rw [← map_add]
            change
              LinearMap.trace Complex TwoQubit.TwoQubitSpace
                (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
                  zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) = _
            rw [hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input
    _ = 1 := by
          simp [input, tPairInputRaw, UnitaryTransport.trace_conjOperator,
            LinearMap.trace_tensorProduct', t.trace_one]

private theorem tAcceptedPhaseRaw_trace (t : DensityOperator QubitSpace) :
    LinearMap.trace Complex QubitSpace (tAcceptedPhaseRaw t) =
      LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) := by
  change
    LinearMap.trace Complex QubitSpace
        (hadamardTransport.conjOperator (oneShotPostprocess (tPairBranchRaw t true))) = _
  rw [UnitaryTransport.trace_conjOperator]
  exact oneShotPostprocess.trace_map _

-- Universality.lean, lines 2009–2018
private theorem rankOne_smul_self_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    (scalar : Complex) (psi : H) :
    (InnerProductSpace.rankOne Complex (scalar • psi) (scalar • psi)).toLinearMap =
      (star scalar * scalar) •
        (InnerProductSpace.rankOne Complex psi psi).toLinearMap := by
  ext x
  simp [InnerProductSpace.rankOne_apply]
  rw [smul_smul]
  rw [mul_comm scalar (starRingEnd Complex scalar)]

-- Universality.lean, lines 2374–2381
private theorem tPairInputRaw_tMagicState_eq_source :
    tPairInputRaw tMagicState =
      (InnerProductSpace.rankOne Complex
        sourceTTwoQubitState sourceTTwoQubitState).toLinearMap := by
  unfold tPairInputRaw
  rw [← sourceTDensity_eq_tMagicState, sourceTDensity_toOperator,
    DensityOperator.tensorMap_rankOne, QuditSubsystem.conjOperator_rankOne]
  rfl

-- Universality.lean, lines 2385–2410
private theorem tPairBranchRaw_tMagicState_eq_rankOne (coin : Bool) :
    tPairBranchRaw tMagicState coin =
      (InnerProductSpace.rankOne Complex
        (jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute
          (observedRetrySyndrome coin) sourceTTwoQubitState)
        (jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute
          (observedRetrySyndrome coin) sourceTTwoQubitState)).toLinearMap := by
  change (jointStabilizerInstrument zzMeasurement.checks zzMeasurement.commute).branchOperator
    _ _ = _
  rw [jointStabilizerInstrument_branchOperator,
    tPairInputRaw_tMagicState_eq_source]
  have hne : sourceTTwoQubitState ≠ 0 := by
    intro hzero
    have hnorm := sourceTTwoQubitState_norm
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  let projector := jointStabilizerProjector zzMeasurement.checks
    zzMeasurement.commute (observedRetrySyndrome coin)
  have hcomp := DensityOperator.comp_pureOfNonzero_adjoint projector
    sourceTTwoQubitState hne
  rw [DensityOperator.pureOfNonzero_toOperator,
    inner_self_eq_norm_sq_to_K, sourceTTwoQubitState_norm] at hcomp
  norm_num at hcomp
  dsimp [projector] at hcomp
  rw [jointStabilizerProjector_adjoint] at hcomp
  exact hcomp

-- Universality.lean, lines 2447–2480
private theorem tPairBranchRaw_tMagicState_false :
    tPairBranchRaw tMagicState false =
      (TwoQubit.zzOddWeight sourceTTwoQubitState : Complex) •
        sourceTOddBranch.toOperator := by
  rw [tPairBranchRaw_tMagicState_eq_rankOne]
  have hweight : 0 < TwoQubit.zzOddWeight sourceTTwoQubitState := by
    rw [sourceTOddWeight_eq_one_third]
    norm_num
  have hbranch : sourceTOddBranch.toOperator =
      (InnerProductSpace.rankOne Complex
        (TwoQubit.zzOddBranchState sourceTTwoQubitState hweight)
        (TwoQubit.zzOddBranchState sourceTTwoQubitState hweight)).toLinearMap := by
    unfold sourceTOddBranch
    rw [TwoQubit.zzOddBranchDensity_toOperator]
  change (InnerProductSpace.rankOne Complex
      (jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute
        negativeSyndrome sourceTTwoQubitState)
      (jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute
        negativeSyndrome sourceTTwoQubitState)).toLinearMap = _
  rw [jointProjector_negative]
  rw [hbranch, ← TwoQubit.zzOddBranchState_rescale sourceTTwoQubitState hweight]
  rw [rankOne_smul_self_local]
  have hsquare : Real.sqrt (TwoQubit.zzOddWeight sourceTTwoQubitState) *
      Real.sqrt (TwoQubit.zzOddWeight sourceTTwoQubitState) =
        TwoQubit.zzOddWeight sourceTTwoQubitState := by
    rw [← pow_two, Real.sq_sqrt]
    rw [sourceTOddWeight_eq_one_third]
    norm_num
  have hscalar : star (Real.sqrt (TwoQubit.zzOddWeight sourceTTwoQubitState) : Complex) *
      (Real.sqrt (TwoQubit.zzOddWeight sourceTTwoQubitState) : Complex) =
        (TwoQubit.zzOddWeight sourceTTwoQubitState : Complex) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hsquare
  rw [hscalar]

-- Universality.lean, lines 2500–2507
private theorem tMagicRejectedDataRaw_eq (data : Operator QubitSpace) :
    tRejectedDataRaw data tMagicState = (1 / 3 : Complex) • data := by
  rw [tRejectedDataRaw_discardsFullPair, tPairBranchRaw_tMagicState_false,
    map_smul]
  simp only [DensityOperator.trace_one, mul_one]
  rw [sourceTOddWeight_eq_one_third]
  norm_num

private theorem rejected_trace (data : Operator QubitSpace) :
    (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data tMagicState)).re =
      (1 / 3 : Real) * (LinearMap.trace Complex QubitSpace data).re := by
  rw [tMagicRejectedDataRaw_eq, map_smul]
  simp [Complex.mul_re]

private theorem accepted_trace_sum (data : Operator QubitSpace) :
    (LinearMap.trace Complex QubitSpace (phaseBranchRaw (tAcceptedPhaseRaw tMagicState) data true)).re +
    (LinearMap.trace Complex QubitSpace (phaseBranchRaw (tAcceptedPhaseRaw tMagicState) data false)).re =
      (2 / 3 : Real) * (LinearMap.trace Complex QubitSpace data).re := by
  have h := tPairBranchRaw_trace_sum tMagicState
  rw [tPairBranchRaw_tMagicState_false, map_smul, DensityOperator.trace_one,
    sourceTOddWeight_eq_one_third] at h
  have heven : LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw tMagicState true) = 2 / 3 := by
    simp only [smul_eq_mul, mul_one] at h
    push_cast at h
    linear_combination h
  rw [← Complex.add_re, phaseBranchRaw_trace_sum, tAcceptedPhaseRaw_trace, heven]
  simp [Complex.mul_re] <;> ring

-- Universality.lean, lines 2645–2667
private theorem tSupply_exhaustedMass_eq (attempts : Nat) :
    ∀ (ledger : ResourceLedger BK05ResourceToken) (history : List Bool)
      (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      tSupplyExhaustedMass (tSupply tMagicState attempts ledger history data) =
        (1 / 3 : Real) ^ attempts *
          (LinearMap.trace Complex QubitSpace data).re := by
  induction attempts with
  | zero =>
      intro ledger history data _
      simp [tSupply, tSupplyExhaustedMass]
  | succ attempts ih =>
      intro ledger history data hdata
      let nextLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      rw [tSupply]
      simp only [tSupplyExhaustedMass, List.map_cons, List.sum_cons, zero_add]
      change tSupplyExhaustedMass
          (tSupply tMagicState attempts (ledger + ({.t, .t} : ResourceLedger BK05ResourceToken))
            (false :: history) (tRejectedDataRaw data tMagicState)) = _
      rw [ih nextLedger (false :: history) (tRejectedDataRaw data tMagicState)
        (tRejectedDataRaw_positive data tMagicState hdata)]
      rw [rejected_trace, pow_succ]
      ring

private theorem accepted_total (attempts : Nat) (ledger : ResourceLedger BK05ResourceToken)
    (history : List Bool) (data : Operator QubitSpace) :
    tSupplyAcceptedPhaseMass true (tSupply tMagicState attempts ledger history data) +
    tSupplyAcceptedPhaseMass false (tSupply tMagicState attempts ledger history data) =
      (1 - (1 / 3 : Real) ^ attempts) * (LinearMap.trace Complex QubitSpace data).re := by
  induction attempts generalizing ledger history data with
  | zero => simp [tSupply, tSupplyAcceptedPhaseMass]
  | succ attempts ih =>
    let next := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
    let rest := tSupply tMagicState attempts next (false :: history) (tRejectedDataRaw data tMagicState)
    rw [tSupply]
    change (_ + tSupplyAcceptedPhaseMass true rest) + (_ + tSupplyAcceptedPhaseMass false rest) = _
    rw [add_add_add_comm, accepted_trace_sum, ih next (false :: history) (tRejectedDataRaw data tMagicState),
      rejected_trace, pow_succ]
    ring

-- Universality.lean, lines 2720–2730
private theorem rawMassOfKind_flatMap (kind : BK05RawLeafKind)
    (outcomes : List BK05TSupplyOutcome)
    (continuation : BK05TSupplyOutcome → List BK05RawLeaf) :
    rawMassOfKind kind (outcomes.flatMap continuation) =
      (outcomes.map fun outcome =>
        rawMassOfKind kind (continuation outcome)).sum := by
  induction outcomes with
  | nil => simp [rawMassOfKind, rawMass]
  | cons outcome outcomes ih =>
      rw [List.flatMap_cons, rawMassOfKind_append, ih]
      simp

-- Universality.lean, lines 3079–3088
private theorem List.map_sum_le_map_sum_of_mem
    {α : Type*} (items : List α) (left right : α → Real)
    (hitem : ∀ item, item ∈ items → left item ≤ right item) :
    (items.map left).sum ≤ (items.map right).sum := by
  induction items with
  | nil => simp
  | cons item items ih =>
      simp only [List.mem_cons, List.map_cons, List.sum_cons]
      exact add_le_add (hitem item (by simp))
        (ih (fun item hmem => hitem item (by simp [hmem])))

-- Universality.lean, lines 3090–3109
private theorem tSupplyAcceptedAndExhaustedMass_combination
    (outcomes : List BK05TSupplyOutcome) (acceptedCoeff : Real) :
    (outcomes.map fun outcome =>
      match outcome with
      | .accepted _ _ data phaseResource =>
          acceptedCoeff *
            ((LinearMap.trace Complex QubitSpace
              (phaseBranchRaw phaseResource data true)).re +
              (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw phaseResource data false)).re)
      | .exhausted _ _ data => (LinearMap.trace Complex QubitSpace data).re).sum =
        acceptedCoeff *
          (tSupplyAcceptedPhaseMass true outcomes +
            tSupplyAcceptedPhaseMass false outcomes) +
          tSupplyExhaustedMass outcomes := by
  induction outcomes with
  | nil => simp [tSupplyAcceptedPhaseMass, tSupplyExhaustedMass]
  | cons outcome outcomes ih =>
      cases outcome <;>
        simp [tSupplyAcceptedPhaseMass, tSupplyExhaustedMass, ih] <;> ring

-- Universality.lean, lines 3113–3225
private theorem tRetry_pairExhaustion_mass_le
    (pairAttempts : Nat) (target : ZMod 12) (remaining : Nat) :
    ∀ (position : ZMod 12) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      rawMassOfKind .tPairExhausted
        (tRetry tMagicState pairAttempts target remaining position ledger history data) ≤
        (remaining : Real) * (1 / 3 : Real) ^ pairAttempts *
          (LinearMap.trace Complex QubitSpace data).re := by
  induction remaining with
  | zero =>
      intro position ledger history data _
      by_cases htarget : position = target <;>
        simp [tRetry, htarget, rawMassOfKind, rawMass, rawWeight]
  | succ remaining ih =>
      intro position ledger history data hdata
      have htrace : 0 ≤ (LinearMap.trace Complex QubitSpace data).re := by
        exact (Complex.nonneg_iff.mp hdata.trace_nonneg).1
      have hreject : 0 ≤ (1 / 3 : Real) ^ pairAttempts :=
        pow_nonneg (by norm_num) _
      by_cases htarget : position = target
      · have hbound : 0 ≤
            ((remaining + 1 : Nat) : Real) * (1 / 3 : Real) ^ pairAttempts *
              (LinearMap.trace Complex QubitSpace data).re := by
            exact mul_nonneg
              (mul_nonneg (by positivity) hreject) htrace
        simpa [tRetry, htarget, rawMassOfKind, rawMass, rawWeight] using hbound
      · rw [tRetry, if_neg htarget]
        let continuation : BK05TSupplyOutcome → List BK05RawLeaf := fun supplied =>
          match supplied with
          | .accepted nextLedger nextHistory nextData phaseResource =>
              tRetry tMagicState pairAttempts target remaining (position + 1) nextLedger
                  (true :: nextHistory) (phaseBranchRaw phaseResource nextData true)
                ++
              tRetry tMagicState pairAttempts target remaining (position - 1) nextLedger
                  (false :: nextHistory) (phaseBranchRaw phaseResource nextData false)
          | .exhausted nextLedger nextHistory nextData =>
              [⟨.tPairExhausted, nextHistory, nextLedger, nextData⟩]
        let acceptedCoeff : Real := (remaining : Real) * (1 / 3 : Real) ^ pairAttempts
        let continuationBound : BK05TSupplyOutcome → Real := fun supplied =>
          match supplied with
          | .accepted _ _ nextData phaseResource =>
              acceptedCoeff *
                ((LinearMap.trace Complex QubitSpace
                  (phaseBranchRaw phaseResource nextData true)).re +
                  (LinearMap.trace Complex QubitSpace
                    (phaseBranchRaw phaseResource nextData false)).re)
          | .exhausted _ _ nextData =>
              (LinearMap.trace Complex QubitSpace nextData).re
        change rawMassOfKind .tPairExhausted
          ((tSupply tMagicState pairAttempts ledger history data).flatMap continuation) ≤ _
        have hcontinuation : ∀ supplied,
            supplied ∈ tSupply tMagicState pairAttempts ledger history data →
            rawMassOfKind .tPairExhausted (continuation supplied) ≤
              continuationBound supplied := by
          intro supplied hsupply
          cases supplied with
          | accepted nextLedger nextHistory nextData phaseResource =>
              have hnextData := tSupply_outcome_data_positive tMagicState pairAttempts
                ledger history data hdata
                (.accepted nextLedger nextHistory nextData phaseResource) hsupply
              have hphase := tSupply_accepted_phase_positive tMagicState pairAttempts
                ledger history data nextLedger nextHistory nextData phaseResource hsupply
              simp only [continuation, continuationBound]
              rw [rawMassOfKind_append]
              calc
                rawMassOfKind .tPairExhausted
                    (tRetry tMagicState pairAttempts target remaining (position + 1) nextLedger
                      (true :: nextHistory) (phaseBranchRaw phaseResource nextData true)) +
                    rawMassOfKind .tPairExhausted
                      (tRetry tMagicState pairAttempts target remaining (position - 1) nextLedger
                        (false :: nextHistory) (phaseBranchRaw phaseResource nextData false)) ≤
                    acceptedCoeff * (LinearMap.trace Complex QubitSpace
                      (phaseBranchRaw phaseResource nextData true)).re +
                      acceptedCoeff * (LinearMap.trace Complex QubitSpace
                        (phaseBranchRaw phaseResource nextData false)).re := by
                      apply add_le_add
                      · exact ih (position + 1) nextLedger (true :: nextHistory)
                          (phaseBranchRaw phaseResource nextData true)
                          (phaseBranchRaw_positive phaseResource nextData hphase hnextData true)
                      · exact ih (position - 1) nextLedger (false :: nextHistory)
                          (phaseBranchRaw phaseResource nextData false)
                          (phaseBranchRaw_positive phaseResource nextData hphase hnextData false)
                _ = acceptedCoeff *
                    ((LinearMap.trace Complex QubitSpace
                      (phaseBranchRaw phaseResource nextData true)).re +
                      (LinearMap.trace Complex QubitSpace
                        (phaseBranchRaw phaseResource nextData false)).re) := by ring
          | exhausted nextLedger nextHistory nextData =>
              simp [continuation, continuationBound, rawMassOfKind, rawMass, rawWeight]
        calc
          rawMassOfKind .tPairExhausted
              ((tSupply tMagicState pairAttempts ledger history data).flatMap continuation) =
              ((tSupply tMagicState pairAttempts ledger history data).map fun supplied =>
                rawMassOfKind .tPairExhausted (continuation supplied)).sum :=
            rawMassOfKind_flatMap .tPairExhausted _ _
          _ ≤ ((tSupply tMagicState pairAttempts ledger history data).map
                continuationBound).sum :=
            List.map_sum_le_map_sum_of_mem _ _ _ hcontinuation
          _ = acceptedCoeff *
                (tSupplyAcceptedPhaseMass true
                  (tSupply tMagicState pairAttempts ledger history data) +
                  tSupplyAcceptedPhaseMass false
                    (tSupply tMagicState pairAttempts ledger history data)) +
                tSupplyExhaustedMass
                  (tSupply tMagicState pairAttempts ledger history data) :=
            tSupplyAcceptedAndExhaustedMass_combination _ acceptedCoeff
          _ ≤ ((remaining + 1 : Nat) : Real) * (1 / 3 : Real) ^ pairAttempts *
                (LinearMap.trace Complex QubitSpace data).re := by
            rw [accepted_total, tSupply_exhaustedMass_eq pairAttempts ledger history data hdata]
            dsimp [acceptedCoeff]
            push_cast
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg remaining) hreject) hreject) htrace]

-- Universality.lean, lines 3254–3269
theorem _root_.solution
    (target : ZMod 12) (pairAttempts blocks : Nat) (rho : DensityOperator QubitSpace) :
    rawMassOfKind .tPairExhausted
      (tActualRawTree tMagicState pairAttempts target blocks rho) ≤
      (12 * blocks : Real) * (1 / 3 : Real) ^ pairAttempts := by
  change rawMassOfKind .tPairExhausted
      (tRetry tMagicState pairAttempts target (12 * blocks) 0 0 [] rho.toOperator) ≤ _
  calc
    rawMassOfKind .tPairExhausted
        (tRetry tMagicState pairAttempts target (12 * blocks) 0 0 [] rho.toOperator) ≤
        ((12 * blocks : Nat) : Real) * (1 / 3 : Real) ^ pairAttempts *
          (LinearMap.trace Complex QubitSpace rho.toOperator).re :=
      tRetry_pairExhaustion_mass_le pairAttempts target (12 * blocks)
        0 0 [] rho.toOperator rho.positive
    _ = (12 * blocks : Real) * (1 / 3 : Real) ^ pairAttempts := by
      simp [rho.trace_one]

end QEC.Distillation.PairExhaustionProof
