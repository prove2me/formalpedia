-- Prove2me | solution 1 for IsENet.image_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:03.529145+00:00
-- url     : https://prove2.me/submissions/a97fc1b7-541c-43ba-b45b-d73b1202a052

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
namespace IsENet
theorem _root_.solution [DecidableEq B] {L : ℝ} (hL : 0 ≤ L) {f : A → B}
    (hf : ∀ x y : A, dist (f x) (f y) ≤ L * dist x y)
    {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) :
    IsENet (t.image f) (L * eps) (f '' s) := by
  intro y hy
  rw [Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx_cover := hnet hx
  rw [Set.mem_iUnion₂] at hx_cover
  obtain ⟨z, hz_mem, hx_ball⟩ := hx_cover
  rw [Set.mem_iUnion₂]
  refine ⟨f z, Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall] at hx_ball ⊢
  calc dist (f x) (f z) ≤ L * dist x z := hf x z
    _ ≤ L * eps := mul_le_mul_of_nonneg_left hx_ball hL
end IsENet
