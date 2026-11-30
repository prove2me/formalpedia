-- Prove2me | solution 3 for QEC.Distillation.tActualRawTree_ledger_le
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T17:43:23.537697+00:00
-- url     : https://prove2.me/submissions/2ee5340b-83e8-4a61-acc9-51dd88b99188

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
private theorem tSupply_outcome_ledger_card_le
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) :
    ∀ (ledger : ResourceLedger BK05ResourceToken) (history : List Bool)
      (data : Operator QubitSpace) (outcome : BK05TSupplyOutcome),
      outcome ∈ tSupply t pairAttempts ledger history data →
        (match outcome with
          | .accepted nextLedger _ _ _ => nextLedger
          | .exhausted nextLedger _ _ => nextLedger).card ≤
          ledger.card + 2 * pairAttempts := by
  induction pairAttempts with
  | zero =>
      intro ledger history data outcome hmem
      simp [tSupply] at hmem
      subst outcome
      simp
  | succ attempts ih =>
      intro ledger history data outcome hmem
      let nextLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      rw [tSupply] at hmem
      change outcome ∈
        .accepted nextLedger (true :: history) data (tAcceptedPhaseRaw t) ::
          tSupply t attempts nextLedger (false :: history) (tRejectedDataRaw data t) at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · subst outcome
        dsimp [nextLedger]
        simp [Multiset.card_add]
        omega
      · have hle := ih nextLedger (false :: history) (tRejectedDataRaw data t) outcome htail
        dsimp [nextLedger] at hle ⊢
        simp [Multiset.card_add] at hle ⊢
        omega
end QEC.Distillation.BK05TSemanticSchedule

namespace QEC.Distillation.BK05TSemanticSchedule
private theorem tRetry_ledger_card_le {q : Nat}
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod q)
    (remaining : Nat) :
    ∀ (position : ZMod q) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace) (leaf : BK05RawLeaf),
      leaf ∈ tRetry t pairAttempts target remaining position ledger history data →
        leaf.ledger.card ≤ ledger.card + 2 * pairAttempts * remaining := by
  induction remaining with
  | zero =>
      intro position ledger history data leaf hmem
      by_cases htarget : position = target
      · simp [tRetry, htarget] at hmem
        subst leaf
        simp
      · simp [tRetry, htarget] at hmem
        subst leaf
        simp
  | succ remaining ih =>
      intro position ledger history data leaf hmem
      by_cases htarget : position = target
      · simp [tRetry, htarget] at hmem
        subst leaf
        simpa using Nat.le_add_right ledger.card (2 * pairAttempts * (remaining + 1))
      · rw [tRetry, if_neg htarget] at hmem
        obtain ⟨outcome, houtcome, hleaf⟩ := List.mem_flatMap.mp hmem
        have hsupply := tSupply_outcome_ledger_card_le t pairAttempts ledger history data
          outcome houtcome
        cases outcome with
        | accepted nextLedger nextHistory nextData phaseResource =>
            simp only [List.mem_append] at hleaf
            rcases hleaf with hleft | hright
            · have hrec := ih (position + 1) nextLedger (true :: nextHistory)
                  (phaseBranchRaw phaseResource nextData true) leaf hleft
              calc
                leaf.ledger.card ≤ nextLedger.card + 2 * pairAttempts * remaining := hrec
                _ ≤ (ledger.card + 2 * pairAttempts) +
                    2 * pairAttempts * remaining := Nat.add_le_add_right hsupply _
                _ = ledger.card + 2 * pairAttempts * (remaining + 1) := by ring
            · have hrec := ih (position - 1) nextLedger (false :: nextHistory)
                  (phaseBranchRaw phaseResource nextData false) leaf hright
              calc
                leaf.ledger.card ≤ nextLedger.card + 2 * pairAttempts * remaining := hrec
                _ ≤ (ledger.card + 2 * pairAttempts) +
                    2 * pairAttempts * remaining := Nat.add_le_add_right hsupply _
                _ = ledger.card + 2 * pairAttempts * (remaining + 1) := by ring
        | exhausted nextLedger nextHistory nextData =>
            simp only [List.mem_singleton] at hleaf
            subst leaf
            calc
              nextLedger.card ≤ ledger.card + 2 * pairAttempts := hsupply
              _ ≤ ledger.card + 2 * pairAttempts * (remaining + 1) := by
                apply Nat.add_le_add_left
                exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
end QEC.Distillation.BK05TSemanticSchedule

theorem solution (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12)
    (blocks : Nat) (rho : DensityOperator QubitSpace) (leaf : BK05RawLeaf)
    (hmem : leaf ∈ tActualRawTree t pairAttempts target blocks rho) :
    leaf.ledger.card ≤ 2 * pairAttempts * 12 * blocks := by
  have hle := tRetry_ledger_card_le t pairAttempts target (12 * blocks)
    0 0 [] rho.toOperator leaf (by simpa [tActualRawTree] using hmem)
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hle
