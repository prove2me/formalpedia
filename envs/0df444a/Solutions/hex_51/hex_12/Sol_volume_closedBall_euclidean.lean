-- Prove2me | solution 1 for volume_closedBall_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:23.721141+00:00
-- url     : https://prove2.me/submissions/26201a84-6b8b-4ab8-a1c8-0572cce72b80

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
theorem _root_.solution (x : EuclideanSpace ℝ ι) (r : ℝ) :
    MeasureTheory.volume (Metric.closedBall x r) =
    ENNReal.ofReal r ^ (Fintype.card ι) *
      ENNReal.ofReal (Real.pi.sqrt ^ Fintype.card ι /
        Real.Gamma (Fintype.card ι / 2 + 1)) :=
  EuclideanSpace.volume_closedBall ι x r
