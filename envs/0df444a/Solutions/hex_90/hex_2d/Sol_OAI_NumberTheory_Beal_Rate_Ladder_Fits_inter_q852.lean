-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:58:30.964355+00:00
-- url     : https://prove2.me/submissions/964c2399-d50f-432d-9055-b0361da88125

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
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
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006

section
-- module Solutions.OAIQ852BL.Beal_Rate_Upper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

namespace U

variable {s : Rate} {x y : ℝ}

variable {u v : U}

theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal interval arithmetic lemmas for the rates tactic. -/

section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

variable {s}

theorem inter_q852_oai {x a b} (ha : Fits s x a) (hb : Fits s x b) :
    Fits s x (a.inter b) :=
  ⟨ha.1.min_same hb.1, ha.2.min_same hb.2⟩

end Fits

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852_oai := @OAI.NumberTheory.Beal.Rate.Ladder.Fits.inter_q852_oai
