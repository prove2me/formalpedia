-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T18:04:56.707965+00:00
-- url     : https://prove2.me/submissions/ce7d1a36-32a2-4497-b4ad-d40042f127b4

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
import Mathlib.Computability.PartrecCode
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
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)


namespace Tactic

theorem viaSemi_s844_oai (s : EEnv) (e : EProg) (p q : Prop)
    (h : Runs s e (semi q)) (eqn : q ↔ p) : Runs s e (semi p) :=
  (propext eqn) ▸ h


end Tactic


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

end OAI.NumberTheory.Transcendence.Effective
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844_oai := @OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844_oai
