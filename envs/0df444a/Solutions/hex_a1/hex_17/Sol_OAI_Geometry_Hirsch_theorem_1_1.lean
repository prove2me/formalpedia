-- Prove2me | solution 1 for OAI.Geometry.Hirsch.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:46:28.376161+00:00
-- url     : https://prove2.me/submissions/8c5fd3b6-54db-45cc-9e5d-73482beec19a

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
-- module Solutions.OAIQ553HI.Hirsch_Regular
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space]
variable (sys : System Space Row)

variable {sys} {point : Space} {rows : Set Row}

variable [Finite Row]

theorem finite_vertices (sys : System Space Row) : (sys.body.extremePoints ℝ).Finite := by
  apply (Set.toFinite (sys.active '' sys.body.extremePoints ℝ)).of_finite_image
  intro first hf last hl he
  have hd := sub_mem_directions (sys := sys) (first := first) Subset.rfl he.subset
  rw [(vertex_iff hf.1).mp hf] at hd
  exact sub_eq_zero.mp hd

end OAI.Geometry.Hirsch.System
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Graph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space]

omit [FiniteDimensional ℝ Space] in
theorem graph_mono (body : Set Space) {small large : ℕ} (hm : small ≤ large) :
    graph body small ≤ graph body large := by
  rintro _ _ ⟨hn, face, hf, hd, hx, hy⟩
  exact ⟨hn, face, hf, hd.trans hm, hx, hy⟩

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Polytope
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

attribute [instance] Polytope.group Polytope.moduleSpace Polytope.finiteDim Polytope.finiteRow

namespace Polytope

variable (poly : Polytope)

instance instFiniteV : Finite poly.V := poly.sys.finite_vertices.to_subtype

end Polytope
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

/-- Theorem 1.1 with mathlib's undirected graph diameter. The objective and both
asymptotic bounds refer to the same family, chosen before the separation exponent. -/
theorem theorem_1_1_oai (moves : ℕ → ℕ) (positive : ∀ n, 0 < moves n) (sub : Subpolynomial moves) :
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (graph (family n).poly.body (moves n)).diam) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ)^(-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ)^exponent ≤ (family n).poly.dist (moves n) first last := by
  obtain ⟨F,hF,hd,hh,hs⟩ := main moves positive sub
  refine ⟨F,hF,hd,fun exponent => ?_,hs⟩
  filter_upwards [hF,hh exponent] with n hn hl
  have conn := hn.2.1.mono (graph_mono (F n).poly.body (positive n))
  exact hl.trans (Nat.cast_le.mpr (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)))

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.theorem_1_1_oai := @OAI.Geometry.Hirsch.theorem_1_1_oai
