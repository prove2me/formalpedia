-- Prove2me | solution 1 for closedBall_half_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:52:36.384697+00:00
-- url     : https://prove2.me/submissions/ad3357c0-ff44-4c1f-900a-87f845ca5f35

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
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution {E : Type*} [PseudoMetricSpace E] {x y : E} {eps : ℝ}
    (_heps : 0 ≤ eps) (hsep : eps < dist x y) :
    Disjoint (Metric.closedBall x (eps / 2)) (Metric.closedBall y (eps / 2)) := by
  apply Metric.closedBall_disjoint_closedBall
  calc eps / 2 + eps / 2 = eps := by ring
    _ < dist x y := hsep
