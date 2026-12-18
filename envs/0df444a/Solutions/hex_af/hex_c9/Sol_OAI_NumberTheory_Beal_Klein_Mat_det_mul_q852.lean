-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Mat.det_mul_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:36:14.603687+00:00
-- url     : https://prove2.me/submissions/09248138-3c1c-4d4a-8640-a35549a66c2c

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
import Theorems.hex_99.hex_84.Thm_OAI_NumberTheory_Beal_Klein_Mat_adj_mul_self_q852
import Theorems.hex_85.hex_91.Thm_OAI_NumberTheory_Beal_Klein_Mat_dot_mulVec_q852
import Theorems.hex_70.hex_00.Thm_OAI_NumberTheory_Beal_Klein_Mat_mulVec_cross_q852
import Theorems.hex_f9.hex_4c.Thm_OAI_NumberTheory_Beal_Klein_Mat_scale_mulVec_q852
import Theorems.hex_d2.hex_a3.Thm_OAI_NumberTheory_Beal_Klein_Vec_scale_dot_q852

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

namespace Mat

variable [CommRing R]

lemma det_mul_q852_oai (A B : Mat R) : (A * B).det = A.det * B.det := by
  rw [det, mul_a, mul_b, mul_c, mulVec_cross_q852, dot_mulVec_q852, transpose_transpose, mulVec_mulVec,
    adj_mul_self_q852, scale_mulVec_q852, one_mulVec, Vec.scale_dot_q852]
  rfl

end Mat

end OAI.NumberTheory.Beal.Klein
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Mat.det_mul_q852_oai := @OAI.NumberTheory.Beal.Klein.Mat.det_mul_q852_oai
