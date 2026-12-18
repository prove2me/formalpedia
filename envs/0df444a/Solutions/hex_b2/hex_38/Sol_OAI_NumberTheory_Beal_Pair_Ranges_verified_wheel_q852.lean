-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T05:19:27.168487+00:00
-- url     : https://prove2.me/submissions/9ed55df8-49cd-45a9-b0bf-f053c46c3b97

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
import Theorems.hex_e2.hex_63.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_3_q852
import Theorems.hex_0e.hex_96.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_4_q852
import Theorems.hex_d5.hex_a5.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_5_q852
import Theorems.hex_b4.hex_a6.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_6_q852
import Theorems.hex_14.hex_72.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_7_q852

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

theorem verified_wheel_0 :
    Split (fun r => (exps 7 103).all fun k =>
      (2^99).ble ((2^15)^k) && scan (fun z => Wheel.check (z^k)) k (2^99) (2^8) 15 (r+1)) 5 0 := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

theorem verified_wheel_1 :
    Split (fun r => (exps 7 103).all fun k =>
      (2^99).ble ((2^15)^k) && scan (fun z => Wheel.check (z^k)) k (2^99) (2^8) 15 (r+1)) 5 32 := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

theorem verified_wheel_2 :
    Split (fun r => (exps 7 103).all fun k =>
      (2^99).ble ((2^15)^k) && scan (fun z => Wheel.check (z^k)) k (2^99) (2^8) 15 (r+1)) 5 64 := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

theorem verified_wheel_q852_oai : Batches (fun k z => Wheel.check (z^k)) (exps 7 103) (2^99) 8 :=
  ⟨⟨⟨verified_wheel_0, verified_wheel_1⟩, ⟨verified_wheel_2, verified_wheel_3_q852⟩⟩,
   ⟨⟨verified_wheel_4_q852, verified_wheel_5_q852⟩, ⟨verified_wheel_6_q852, verified_wheel_7_q852⟩⟩⟩

end OAI.NumberTheory.Beal.Pair.Ranges
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_q852_oai := @OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_q852_oai
