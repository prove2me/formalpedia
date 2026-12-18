-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Pair.Ranges.verified_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T05:19:19.841214+00:00
-- url     : https://prove2.me/submissions/e3a7d8d6-fc35-4b1d-ad46-612e1e07bd2c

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
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_85.hex_81.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_sieve_four_q852
import Theorems.hex_9c.hex_2e.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_sieve_three_q852
import Theorems.hex_b2.hex_38.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_q852

section
-- module Solutions.OAIQ852BL.Beal_Pair_Verify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sieve computation

Discharge each finite-verification goal from `Ranges.lean` by
`decide +kernel`. Each use automatically makes an auxiliary lemma;
this way each batch is checked in a separate declaration.
-/

section
namespace OAI.NumberTheory.Beal.Pair.Ranges

-- Substantial computation; run synchronously to bound peak memory.
set_option Elab.async false
set_option maxHeartbeats 0

theorem verified_three_five : Job 3 5 (exps 7 103) (2^75) (2^102) := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

theorem verified_q852_oai : Run :=
  ⟨verified_sieve_four_q852, verified_sieve_three_q852, verified_three_five, verified_wheel_q852⟩

end OAI.NumberTheory.Beal.Pair.Ranges
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Pair.Ranges.verified_q852_oai := @OAI.NumberTheory.Beal.Pair.Ranges.verified_q852_oai
