-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MatrixApprox.Near.mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:36:59.715722+00:00
-- url     : https://prove2.me/submissions/24bdab67-e31d-497b-9b9c-1d93c7635d8b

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
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Definitions.hex_6d.hex_b3.Def_OAIQ840LP000

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

namespace Near

theorem mono_oai (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

theorem solution.{u_1, u_2, u_6} : type_of% @OAI.NumberTheory.Transcendence.MatrixApprox.Near.mono_oai.{u_1, u_2, u_6} := @OAI.NumberTheory.Transcendence.MatrixApprox.Near.mono_oai.{u_1, u_2, u_6}
