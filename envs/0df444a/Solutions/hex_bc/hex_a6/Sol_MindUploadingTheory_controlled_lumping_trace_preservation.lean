-- Prove2me | solution 1 for MindUploadingTheory.controlled_lumping_trace_preservation
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:47:06.46788+00:00
-- url     : https://prove2.me/submissions/51ff24bd-840a-46be-b837-b5111e9e9686

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MindUploadingTheory

theorem solution
    {S A W Y : Type} [Fintype S] [Fintype A] [Fintype W]
    [DecidableEq W] [DecidableEq Y]
    (P : A → S → S → ℝ) (Q : A → W → W → ℝ)
    (ω : S → W) (readout : W → Y)
    (_hP : controlledKernel P) (_hQ : controlledKernel Q)
    (hblock : ∀ a s w, Q a (ω s) w = blockMass P ω a s w)
    (μ : S → ℝ) (_hμ : IsFiniteLaw μ)
    (π : List Y → A → ℝ) (_hπ : ∀ history, IsFiniteLaw (π history)) :
    ∀ ys : List Y,
      observedTraceLaw P (readout ∘ ω) μ π ys =
      observedTraceLaw Q readout (lumpedInitial ω μ) π ys := by
  have group (p : S → ℝ) (g : W → ℝ) :
      ∑ w, (∑ s, if ω s = w then p s else 0) * g w = ∑ s, p s * g (ω s) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have tail (ys history : List Y) (s : S) :
      controlledTraceTail P (readout ∘ ω) π s history ys =
      controlledTraceTail Q readout π (ω s) history ys := by
    induction ys generalizing history s with
    | nil => rfl
    | cons y ys ih =>
      rw [controlledTraceTail, controlledTraceTail]
      apply Finset.sum_congr rfl
      intro a _
      apply congrArg (fun z => π history a * z)
      simp_rw [Function.comp_apply, ih, hblock, blockMass]
      exact (group (P a s) (fun w => if readout w = y then
        controlledTraceTail Q readout π w (history ++ [y]) ys else 0)).symm
  intro ys
  cases ys with
  | nil => rfl
  | cons y ys =>
    rw [observedTraceLaw, observedTraceLaw]
    simp_rw [Function.comp_apply, tail, lumpedInitial]
    exact (group μ (fun w => if readout w = y then
      controlledTraceTail Q readout π w [y] ys else 0)).symm
