-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:06.539739+00:00
-- url     : https://prove2.me/submissions/51b9cd57-2d11-48b6-ba5a-9722372d941b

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
import Theorems.hex_8b.hex_0e.Thm_OAI_NumberTheory_ABC_Effective_Params_one_le_k_q842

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

lemma k_pow_le : (P.k : ℝ) ^ 10000 ≤ P.X :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.X_lo)

lemma k_le_X_q842_oai : (P.k : ℝ) ≤ P.X :=
  (le_self_pow₀ P.one_le_k_q842 (by decide)).trans P.k_pow_le

end OAI.NumberTheory.ABC.Effective.Params
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842_oai := @OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842_oai
