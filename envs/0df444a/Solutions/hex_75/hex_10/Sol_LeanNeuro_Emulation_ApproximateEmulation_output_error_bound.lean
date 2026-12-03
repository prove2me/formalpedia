-- Prove2me | solution 1 for LeanNeuro.Emulation.ApproximateEmulation.output_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:54:32.569921+00:00
-- url     : https://prove2.me/submissions/8303f2b1-0dd7-4b4e-89f9-63d744d8efb0

/-
Copyright (c) 2026 Yasufumi Nakata.
SPDX-License-Identifier: Apache-2.0
Adapted from LeanNeuro/Emulation/Approximate.lean at
aad22db00bf62187b5485c3b6ce523c950db1301.
-/
import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

set_option autoImplicit false

open LeanNeuro.Dynamics LeanNeuro.Emulation

private theorem errorBudget_mono_local (amplification perStepError : ℝ)
    (amplification_nonneg : 0 ≤ amplification) (n : ℕ)
    {first second : ℝ} (initial_le : first ≤ second) :
    errorBudget amplification perStepError n first ≤
      errorBudget amplification perStepError n second := by
  induction n with
  | zero => exact initial_le
  | succ n inductionHypothesis =>
      exact add_le_add
        (mul_le_mul_of_nonneg_left inductionHypothesis amplification_nonneg) (le_refl perStepError)

private theorem errorBudget_step_initial_local (amplification perStepError initialError : ℝ)
    (n : ℕ) :
    errorBudget amplification perStepError n (amplification * initialError + perStepError) =
      errorBudget amplification perStepError (n + 1) initialError := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      change amplification * errorBudget amplification perStepError n
        (amplification * initialError + perStepError) + perStepError =
          amplification * errorBudget amplification perStepError (n + 1) initialError + perStepError
      rw [inductionHypothesis]

universe u₁ u₂ v w

variable {SourceState : Type u₁} {TargetState : Type u₂}
variable {Input : Type v} {Output : Type w} [MetricSpace TargetState]
variable {source : DiscreteSystem SourceState Input Output}
variable {target : DiscreteSystem TargetState Input Output}

private theorem state_error_bound_local (emulation : ApproximateEmulation source target)
    (sourceInitial : SourceState) (targetInitial : TargetState) (inputs : List Input) :
    dist (target.run targetInitial inputs) (emulation.encode (source.run sourceInitial inputs)) ≤
      errorBudget emulation.amplification emulation.perStepError inputs.length
        (dist targetInitial (emulation.encode sourceInitial)) := by
  induction inputs generalizing sourceInitial targetInitial with
  | nil => exact le_refl _
  | cons input inputs inductionHypothesis =>
      simp only [DiscreteSystem.run, List.length_cons]
      calc
        dist (target.run (target.step targetInitial input) inputs)
            (emulation.encode (source.run (source.step sourceInitial input) inputs)) ≤
            errorBudget emulation.amplification emulation.perStepError inputs.length
              (dist (target.step targetInitial input)
                (emulation.encode (source.step sourceInitial input))) :=
          inductionHypothesis (source.step sourceInitial input) (target.step targetInitial input)
        _ ≤ errorBudget emulation.amplification emulation.perStepError inputs.length
              (emulation.amplification * dist targetInitial (emulation.encode sourceInitial) +
                emulation.perStepError) :=
          errorBudget_mono_local _ _ emulation.amplification_nonneg _
            (emulation.step_error sourceInitial targetInitial input)
        _ = _ := errorBudget_step_initial_local _ _ _ _

theorem solution [MetricSpace Output]
    (emulation : ApproximateEmulation source target) (outputFactor : ℝ)
    (outputFactor_nonneg : 0 ≤ outputFactor)
    (observe_lipschitz : ∀ first second,
      dist (target.observe first) (target.observe second) ≤ outputFactor * dist first second)
    (observe_encode : ∀ state, target.observe (emulation.encode state) = source.observe state)
    (sourceInitial : SourceState) (targetInitial : TargetState) (inputs : List Input) :
    dist (target.observe (target.run targetInitial inputs))
      (source.observe (source.run sourceInitial inputs)) ≤
        outputFactor * errorBudget emulation.amplification emulation.perStepError inputs.length
          (dist targetInitial (emulation.encode sourceInitial)) := by
  rw [← observe_encode]
  exact (observe_lipschitz _ _).trans
    (mul_le_mul_of_nonneg_left
      (state_error_bound_local emulation sourceInitial targetInitial inputs) outputFactor_nonneg)
