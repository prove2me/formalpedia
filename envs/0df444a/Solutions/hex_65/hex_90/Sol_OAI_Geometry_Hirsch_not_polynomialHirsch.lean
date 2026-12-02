-- Prove2me | solution 1 for OAI.Geometry.Hirsch.not_polynomialHirsch
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:46:26.487294+00:00
-- url     : https://prove2.me/submissions/a2b86cf9-5e74-4199-a226-69b75eef51ff

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes
import Definitions.hex_16.hex_f6.Def_OAIQ553HIB000
import Theorems.hex_51.hex_b8.Thm_OAI_Geometry_Hirsch_main

section
-- module Solutions.OAIQ553HI.Hirsch_Statements
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem not_polynomialHirsch_of_main (main : MainTheorem) : ¬ PolynomialHirsch := by
  rintro ⟨coeff, power, bound⟩
  have sub : Subpolynomial (fun _ => 1) := by
    intro eps he
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn) he.le
  obtain ⟨family, hf, _, hg, _⟩ := main _ (fun _ => Nat.zero_lt_one) sub
  obtain ⟨n, ⟨hs, hc, he⟩, hd, hn⟩ :=
    (hf.and ((hg (power + 1 : ℕ)).and (eventually_gt_atTop (coeff * 2 ^ power)))).exists
  rw [Real.rpow_natCast] at hd
  have lower : n ^ (power + 1) ≤ (family n).poly.dist 1 (family n).obj.high (family n).obj.low := by
    exact_mod_cast hd
  have upper := bound _ hs hc (family n).obj.high (family n).obj.low
  rw [he] at upper
  have hpos : 0 < n := by omega
  apply (lower.trans upper).not_gt
  calc
    coeff * (n + 1) ^ power ≤ coeff * (2 * n) ^ power := by gcongr; omega
    _ = (coeff * 2 ^ power) * n ^ power := by rw [mul_pow, mul_assoc]
    _ < n * n ^ power := Nat.mul_lt_mul_of_pos_right hn (pow_pos hpos _)
    _ = n ^ (power + 1) := by rw [pow_succ']

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Superpolynomial graph diameter of simple polytopes

Theorem 1.1 gives one family for each prescribed subpolynomial face-move allowance.
Specializing to edges gives `graph_diameter_beats_polynomials`, where the same family
works for every real polynomial. Theorem 1.2 instead prescribes dimension and facet excess.

The construction and its numerical layer bound follow *Superpolynomial graph diameter of
simple polytopes*.
-/

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

/-- No polynomial in the facet count bounds all vertex–edge distances, even
on bounded simple rational polytopes with connected graphs. -/
theorem not_polynomialHirsch_oai :
  ¬ (∃ coeff power : ℕ, ∀ poly : Polytope, Simple poly.body → (graph poly.body 1).Connected →
    ∀ first last : poly.V, poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power) := not_polynomialHirsch_of_main main

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.not_polynomialHirsch_oai := @OAI.Geometry.Hirsch.not_polynomialHirsch_oai
