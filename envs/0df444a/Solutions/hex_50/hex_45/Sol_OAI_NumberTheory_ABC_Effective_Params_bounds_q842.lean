-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Params.bounds_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:05.344564+00:00
-- url     : https://prove2.me/submissions/ef80efa3-bc50-453c-a156-7e8d7f90d680

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section
-- module Solutions.OAIQ842AE.ABC_Effective_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A few convenient parameter bounds
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

/-- Collected parameter facts for automation (e.g.,
`scl only [P.bounds]`, with Transcendence.Arith.Scl imported). -/
lemma bounds_q842_oai :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp ((P.s : ℝ) ^ 300) ≤ P.k ∧
    exp ((P.k : ℝ) ^ 10000) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 :=
  ⟨P.s_lo, P.k_lo, P.X_lo, P.H_eq, P.q_lo, P.q_hi, P.T_eq, rfl, rfl, rfl⟩

end OAI.NumberTheory.ABC.Effective.Params
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Params.bounds_q842_oai := @OAI.NumberTheory.ABC.Effective.Params.bounds_q842_oai
