-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Mat.adj_mul_self_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:36:12.137839+00:00
-- url     : https://prove2.me/submissions/9858b31a-4dce-4356-bad6-2c932caf3d57

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002

section
-- module Solutions.OAIQ852BL.Beal_Klein_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Elementary identities in 3-space

Part of the finite exclusion of (3,4,7).

Scalar and cross product identities are also in Mathlib, for its
own data types (see `Mathlib.LinearAlgebra.CrossProduct`).
We prove them directly for our raw formulas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

variable {R S : Type}

namespace Vec

variable [CommRing R]

lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring

lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring

@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]

@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]

end Vec

namespace Mat

variable [CommRing R]

lemma transpose_mulVec (A : Mat R) (v : Vec R) :
    A.transpose.mulVec v = ⟨A.a.dot v, A.b.dot v, A.c.dot v⟩ := by
  ext <;> simp [Vec.dot, mulVec, transpose, mul_comm]

lemma adj_mul_self_q852_oai (A : Mat R) : A.adj * A = scale A.det 1 := by
  have h₁ := Vec.dot_cross_rotate A.a A.b A.c
  have h₂ := Vec.dot_cross_rotate A.c A.a A.b
  ext <;> simp [adj, det, transpose_mulVec, Vec.dot_comm (Vec.cross _ _), ← h₁, h₂]

end Mat

end OAI.NumberTheory.Beal.Klein
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Mat.adj_mul_self_q852_oai := @OAI.NumberTheory.Beal.Klein.Mat.adj_mul_self_q852_oai
