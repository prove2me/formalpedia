-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:43.144605+00:00
-- url     : https://prove2.me/submissions/8f804eb7-9047-4f2f-ac71-1675978b8895

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification

noncomputable section

section
/-! Independent verification is sampled after a fixed decoder guess. The
proof averages the finite two-universal collision bound against the arbitrary
full density, retaining Eve and every continuous honest correlation. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Z F T E : Type*} [MeasurableSpace X] [Fintype Z] [Fintype F]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace (Option Z)] [MeasurableSingletonClass (Option Z)]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
  {μ : Measure X}

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
private theorem verificationBadWeight_le_seed (p : F → ℝ) (raw : X → Z)
    (guess : X → Option Z) (hash : F → Z → T) (a : F → X → ℝ)
    (hp : ∀ f, 0 ≤ p f) (ha : ∀ f x, a f x ≤ 1) (f : F) (x : X) :
    verificationBadWeight p raw guess hash a f x ≤ p f := by
  classical
  unfold verificationBadWeight
  by_cases hx : x ∈ wrongVerificationSet raw guess hash f
  · simp only [Set.indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (ha f x) (hp f)).trans_eq (mul_one _)
  · simp [hx, hp]
end CVQKD.Parallel.Reconciliation
end

/-! Independent verification is sampled after a fixed decoder guess. The
proof averages the finite two-universal collision bound against the arbitrary
full density, retaining Eve and every continuous honest correlation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Z F T E : Type*} [MeasurableSpace X] [Fintype Z] [Fintype F]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace (Option Z)] [MeasurableSingletonClass (Option Z)]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
  {μ : Measure X}

theorem solution
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (raw : X → Z) (guess : X → Option Z) (hash : F → Z → T)
    (a : F → X → ℝ) (ha : ∀ f x, a f x ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h2 : ∀ z z' : Z, z ≠ z' →
      (∑ f, if hash f z = hash f z' then p f else 0) ≤ ε) (x : X) :
    (∑ f, verificationBadWeight p raw guess hash a f x) ≤ ε := by
  classical
  cases hg : guess x with
  | none =>
      simpa [verificationBadWeight, wrongVerificationSet, hg] using hε
  | some z =>
      by_cases hz : raw x = z
      · simpa [verificationBadWeight, wrongVerificationSet, hg, hz] using hε
      · calc
          _ ≤ ∑ f, if hash f (raw x) = hash f z then p f else 0 := by
            apply Finset.sum_le_sum
            intro f _
            by_cases hc : hash f (raw x) = hash f z
            · simpa only [if_pos hc] using
                verificationBadWeight_le_seed p raw guess hash a hp ha f x
            · simp [verificationBadWeight, wrongVerificationSet, hg, hz, hc]
          _ ≤ ε := h2 (raw x) z hz
