-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Gauss.existence_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:56:59.72494+00:00
-- url     : https://prove2.me/submissions/88dffa49-28e0-4c19-a1f8-2e6d4169c95f

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_c1.hex_29.Def_OAIQ852BL015
import Theorems.hex_25.hex_1b.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Height_exists_price_q852

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

namespace Stage

variable {K}

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

variable {K} {p : Option Nat.Primes}

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  ext t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Batch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Body.Gen.batch {L : PriceModel} {b : Body L X} {t : Fam L.K X} (h : b.Gen t)
    {n : ℕ} (s : Finset (Fin n → X)) : (b.batch s).Gen (t.batch s) :=
  Body.gen_sum (fun _ => h.comap _)

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}

variable {n : ℕ}

theorem total_batch_encode (t : Fam K X) (h : V.Separates) {s : Finset (Fin n → X)}
    (w : Fin n → X) (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single (⟨w,hw⟩ : s)]
  · simp
  · intro v _ hv
    have hne : ∃ i, V.encode (v.val i) ≠ V.encode (w i) := by
      by_contra! k
      exact hv (Subtype.ext (funext fun i => h.injective (k i)))
    obtain ⟨i, hi⟩ := hne
    dsimp only [batch,tpi,comap,tmul,view,basis]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
  · simp

theorem total_batch_ne (t : Fam K X) {s : Finset (Fin n → X)}
    (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) :
    ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp only [batch,tpi,comap,tmul,view,basis]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])

variable {K' : Type} [CommSemiring K']

theorem total_view_tmul_map (t : Fam K X) (φ : K →+* K') (j : V.Space × t.idx) :
    ((view K' V).tmul (t.mapCoeff φ)).total j =
      φ (((view K V).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map (t : Fam K X) (φ : K →+* K') (s : Finset (Fin n → X))
    (j : Fin n → V.Space × t.idx) :
    (((view K' V).tmul (t.mapCoeff φ)).batch s).total j =
      φ ((((view K V).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]

end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Convexity
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

variable {X Y : Type} [Finite X]

variable {L : PriceModel}

theorem Costs.stage_antitone [Costs] [Nonempty X] {b : Body L X} (R : Rows X) (hb : b.Sep) :
    Antitone (fun r => (b.backed R r).ord - r * R.base) :=
  antitone_of_convex_bdd (b.stage_convex_of_slide R Costs.ord_slide)
    (Costs.tendsto_cost R hb).isBoundedUnder_le

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Monomial
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Monomials
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

variable {ν A B : Type}

theorem mon_mul [CommMonoid A] (d : ν →₀ ℕ) (x y : ν → A) :
    mon d (x*y) = mon d x * mon d y := by
  simp only [mon, Finsupp.prod, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem mon_map [CommMonoid A] [CommMonoid B] (d : ν →₀ ℕ) (x : ν → A)
    {F : Type*} [FunLike F A B] [MonoidHomClass F A B] (f : F) :
    f (mon d x) = mon d (f ∘ x) := by
  simp only [mon, Finsupp.prod, Function.comp_apply, map_prod, map_pow]

theorem mon_exp (d : ν →₀ ℕ) (w : ν → ℝ) :
    mon d (Real.exp ∘ w) = Real.exp (wt d w) := by
  simp [mon, Finsupp.prod, wt, Finsupp.sum, Real.exp_sum, Real.exp_nat_mul]

theorem mon_radius [CommMonoid A] {F : Type*} [FunLike F A ℝ] [MonoidHomClass F A ℝ]
    {f : F} {x : ν → A} {w : ν → ℝ} (h : ∀ j, f (x j) = Real.exp (w j)) (d : ν →₀ ℕ) :
    f (mon d x) = Real.exp (wt d w) := by
  rw [mon_map, show f ∘ x = Real.exp ∘ w from funext h, mon_exp]

open MvPolynomial
variable [CommSemiring A] [CommSemiring B]

theorem expand {P : MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (h : P.support ⊆ D) (f : A →+* B) (x : ν → B) :
    eval₂Hom f x P = ∑ d : D, mon d.val x * f (P.coeff d.val) := by
  change eval₂ _ _ _ = _
  rw [eval₂_eq, Finset.sum_subset h _, ← Finset.sum_attach]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro d _ hd
    simp [not_not.mp (mt mem_support_iff.mpr hd)]

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PriceAt
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)

variable {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)

theorem scale_val : (p.scale hg).price.val L T =
    scaleBot g⁻¹ (p.price.val (L.map (g • ·)) T) := by unfold scale; rfl

theorem scale_real : (p.scale hg).price.real L T =
    g⁻¹ * p.price.real (L.map (g • ·)) T := by
  rw [FlexPrice.real, scale_val, FlexPrice.real]
  cases p.price.val _ T <;> simp [scaleBot_coe]

end Cone.PriceAt
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal

namespace Mean

variable {X Y : Type*}

variable (m : Mean X)

lemma le_const {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, f x ≤ c) : m f ≤ c :=
  (m.mono hf (.const c) h).trans (m.const c).le

/-! Helper forms of linearity for rewriting expressions under binders. -/

lemma sub (f g : X → ℝ) : m (fun x => f x - g x) = m f - m g := map_sub m f g

lemma sum {I : Type*} (s : Finset I) (f : I → X → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr
  ext x
  simp

end Mean
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_System
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

namespace Arena
variable (a : Arena A B)

theorem scale_var (g r : ℝ) (n : ℕ) : (a.scale g).var r n = a.var (g*r) n := rfl

variable {ν : Type} [Finite ν]

theorem scale_eval (g : ℝ) (w : ν → ℝ) : (a.scale g).eval w = a.eval (g • w) := rfl

theorem Generic.av_x {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    (w : ν → ℝ) (j : ν) : p.av (a.x w j) = Real.exp (-w j) := h _ _

theorem Generic.scale {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    {g : ℝ} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  congr 1
  field_simp

end Arena

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Lift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

theorem coeff_mem {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) : d ∈ D := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
  exact hD x (MvPolynomial.mem_support_iff.mpr hx)

theorem eval_ne {a : Arena A B} [Finite ν] {w : ν → ℝ}
    (h : Function.Injective (a.eval w))
    {P : X → MvPolynomial ν A} (hP : P ≠ 0) : a.eval w ∘ P ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero_iff _ h).mpr hx⟩

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Regular
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Regular means

We can arrange that means on compact spaces work like regular probabilities for
taking a descending limit of continuous functions. Used to do the monotone
convergence step with rear prices.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology
variable {X : Type*} [TopologicalSpace X]

variable [CompactSpace X]

theorem bdd_of_continuous {f : X → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨c,hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨c,fun x => hc ⟨x,rfl⟩⟩

theorem exists_regular (m : Mean X) :
    ∃ n : Mean X, n.Regular ∧ ∀ f : X → ℝ, Continuous f → n f = m f := by
  let S : Set (X → ℝ) :=
    {f | Bdd f ∧ ∃ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) ∧ Antitone g ∧
      (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) ∧ ∀ t, 0 ≤ m (g t)}
  have single (f : X → ℝ) (hf : Continuous f) (h : 0 ≤ m f) : f ∈ S :=
    ⟨bdd_of_continuous hf, fun _ => f, fun _ => hf, antitone_const,
      fun _ => tendsto_const_nhds, fun _ => h⟩
  have addS : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S := by
    rintro f ⟨b,g,c,a,l,h⟩ f' ⟨b',g',c',a',l',h'⟩
    exact ⟨b.add b', g + g', fun t => (c t).add (c' t), fun _ _ le x => add_le_add (a le x) (a' le x),
      fun x => (l x).add (l' x),
      fun t => by rw [Pi.add_apply,map_add]; exact add_nonneg (h t) (h' t)⟩
  have wit : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed (A t) := isClosed_le continuous_const (c t)
    have mono {s t} (hst : s ≤ t) : A t ⊆ A s := fun x hx => le_trans hx (a hst x)
    have ne t : (A t).Nonempty := by
      by_contra hempty
      have low := m.le_const (bdd_of_continuous (c t))
        (fun x => le_of_not_ge (fun hx => hempty ⟨x,hx⟩))
      exact (neg_lt_zero.mpr hε).not_ge ((h t).trans low)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
      (fun s t => ⟨max s t, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      ne (fun t => (cl t).isCompact) cl
    exact ⟨x, neg_le_iff_add_nonneg.mp (ge_of_tendsto' (l x) (Set.mem_iInter.mp hx))⟩
  obtain ⟨n,hn⟩ := solve S (single 0 continuous_const (map_zero m).ge)
    (fun _ h _ h' => ⟨_,addS _ h _ h',fun _ => le_rfl⟩) wit (fun _ h => h.1)
  have ge (f : X → ℝ) (c : Continuous f) : m f ≤ n f := by
    have pos := hn _ (single _ (c.sub (continuous_const (y := m f))) (by simp))
    simpa only [map_sub,n.const,sub_nonneg] using pos
  have eq (f : X → ℝ) (c : Continuous f) : n f = m f :=
    le_antisymm (by simpa only [map_neg, neg_le_neg_iff] using ge (-f) c.neg) (ge f c)
  refine ⟨n, ?_, eq⟩
  intro g c a f b l
  have bg t := bdd_of_continuous (c t)
  rw [tendsto_order]
  constructor
  · intro _ h
    refine Eventually.of_forall fun t => h.trans_le (n.mono b (bg t) fun x => ?_)
    exact le_of_tendsto (l x) ((eventually_ge_atTop t).mono fun _ ht => a ht x)
  · intro r hr
    obtain ⟨t,ht⟩ : ∃ t, n (g t) < r := by
      by_contra! h
      have mem : (fun x => f x - r) ∈ S :=
        ⟨b.sub (.const _), fun t x => g t x - r, fun t => (c t).sub continuous_const,
          fun _ _ le x => sub_le_sub_right (a le x) _, fun x => (l x).sub_const r,
          fun t => by rw [m.sub,m.const, ← eq _ (c t)]; exact sub_nonneg.mpr (h t)⟩
      apply hr.not_ge
      simpa only [n.sub,n.const,sub_nonneg] using hn _ mem
    exact (eventually_ge_atTop t).mono fun s hs =>
      lt_of_le_of_lt (n.mono (bg s) (bg t) (a hs)) ht

end OAI.NumberTheory.Beal.Mean
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Arch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}

private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

private theorem cauchy_aux [Fintype X]
    (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ ?_
    intro z hz
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [mon_mul]; dsimp only [b] <;> ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz

variable [Fintype X]

theorem anorm_nonneg (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :
    0 ≤ anorm σ z P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem anorm_tpi {J : Type} [Fintype J] [DecidableEq J] (σ : A →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν A) :
    anorm σ z (tpi P) = ∏ j, anorm σ z (P j) := by
  unfold anorm
  rw [Fintype.prod_sum]
  simp [tpi, norm_prod]

theorem anorm_tpow (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) (n : ℕ) :
    anorm σ z (tpow P n) = anorm σ z P ^ n := by
  simp [tpow, anorm_tpi]

variable {P : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ} {M : (K →+* ℂ) → ℝ}

theorem PolyArch.pow (h : PolyArch i P r M) (n : ℕ) :
    PolyArch i (tpow P n) r (fun σ => n * M σ) := by
  intro σ z hz
  rw [anorm_tpow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h σ z hz) n

theorem PolyArch.cauchy (h : PolyArch i P r M) (d : ν →₀ ℕ) :
    Arch i (coeff P d) (fun σ => M σ - wt d (r σ)) := by
  classical
  intro σ
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h σ z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Integral
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Polynomials with integral coefficients. -/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open MvPolynomial

variable {ν A : Type} [Field A]

theorem intPoly_coeff {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) (d : ν →₀ ℕ) :
    IsIntegral ℤ (f.coeff d) := by
  obtain ⟨g, rfl⟩ := hf
  rw [coeff_map]
  exact (g.coeff d).2

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Sum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

/-- Entry upper bound extends to price with overhead width × log-dimension. -/
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h

lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))

end MvPolynomial
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Coefficients
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]

variable {P : X → MvPolynomial ν A} {L : Layout Plane X}

omit [Finite ν] [Finite X] in
theorem int_coeff_pow (hi : ∀ x, P x ∈ intPoly ν A) (n : ℕ) (d : ν →₀ ℕ)
    (x : Fin n → X) : IsIntegral ℤ (coeff (tpow P n) d x) :=
  intPoly_coeff ((intPoly ν A).prod_mem fun _ _ => hi _) _

omit [Finite ν] [Finite X] in
private theorem eval_pow (f : MvPolynomial ν A →+* B) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x; simp [tpow, tpi]

private theorem small_overhead (P : X → MvPolynomial ν A) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually_le_const hε)).exists
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine ⟨n,hn,D,fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩, ?_⟩
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    apply Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.degree_le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)

omit [Finite ν] in
private theorem expand_price (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (hn : MvPolynomial.eval₂Hom e z ∘ P ≠ 0)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {D : Finset (ν →₀ ℕ)} (hD : ∀ x, (P x).support ⊆ D) :
    ∃ d, coeff P d ≠ 0 ∧
      p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real L (e ∘ coeff P d) - wt d w + Flat.width s * Real.log D.card := by
  have dec : MvPolynomial.eval₂Hom e z ∘ P =
      ∑ d : D, mon d.val z • (e ∘ coeff P d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [dec] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs hL hn
  have hd : e ∘ coeff P d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← dec, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg] at h
  refine ⟨_, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]

theorem extract_eval (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (L : Layout Plane X)
    (hne : MvPolynomial.eval₂Hom e z ∘ P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real (L.pow n) (e ∘ coeff (tpow P n) d) - wt d w + n * ε := by
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨n,hn,D,hD,hsmall⟩ := small_overhead P (p.price.width_nonneg _ hs) hε
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨d,hd,h⟩ := expand_price p e z w hz (by rw [eval_pow]; exact tpow_ne_zero hne n)
    hs hL' hD
  rw [eval_pow, real_tpow _ _ hne] at h
  refine ⟨n,d,⟨hn,hd,?_⟩, h.trans (by gcongr)⟩
  have hP : P ≠ 0 := fun h => hne (by rw [h]; funext; exact map_zero _)
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hd
  rw [eval_pow, real_tpow _ _ (eval_ne (hg.inj w') hP)] at h'
  exact h'.trans (add_le_add le_rfl hsmall)

variable {a b : Arena A B} {p q : PriceAt B}

theorem Good.extract (hg : Good a p) (L : Layout Plane X)
    (hP : P ≠ 0) (w : ν → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * poly a p L P w ≤
      p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w + n * ε :=
  extract_eval p a.emb (a.x w) w (hg.generic.av_x w) L (eval_ne (hg.inj w) hP) hε

theorem Dominates.eval (h : Dominates a p b q) (hg : Good a p) (L : Layout Plane X)
    (hi : ∀ x, P x ∈ intPoly ν A)
    (z : ν → B) (w : ν → ℝ) (hz : ∀ j, q.av (z j) = Real.exp (-w j))
    (hne : MvPolynomial.eval₂Hom b.emb z ∘ P ≠ 0) :
    q.price.real L (MvPolynomial.eval₂Hom b.emb z ∘ P) ≤ poly a p L P w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,d,e,h₁⟩ := extract_eval _ _ _ _ hz L hne (half_pos hε)
  have h₂ := h (L.pow n) (int_coeff_pow hi n d)
  have h₃ := e.le hg w
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr e.pos)
  linarith only [h₁, h₂, h₃]

theorem Dominates.poly_le (h : Dominates a p b q) (hp : Good a p) (hq : Good b q)
    (L : Layout Plane X) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (w : ν → ℝ) :
    poly b q L P w ≤ poly a p L P w :=
  h.eval hp L hi _ _ (hq.generic.av_x w) (eval_ne (hq.inj w) hP)

theorem Good.scale (h : Good a p) {g : ℝ} (hg : 0 < g) :
    Good (a.scale g) (p.scale hg) where
  inj w := h.inj _
  generic := h.generic.scale hg
  lower := by
    classical
    intro ν X _ _ w L s hs hL P D hD d hd
    have hm : (L.map (g • ·)).supp ⊆ (s.image (g • ·) : Set Plane) := by
      rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    have h' := h.lower (g • w) (hs.image _) hm hD hd
    rw [map_smul, smul_eq_mul, width_scale _ hg.le] at h'
    rw [PriceAt.scale_real, PriceAt.scale_real, Arena.scale_eval, Arena.scale_emb]
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_sub, mul_inv_cancel_left₀ hg.ne', mul_add, mul_inv_cancel_left₀ hg.ne',
      ← mul_assoc]

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PolynomialFormula
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A}

variable {S : System i} {d : Params K ν} {M : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}

theorem PolynomialFormula.transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : PolynomialFormula S d (fun σ => n * M σ) g b) (hg : Bounded S g) (hf : Bounded S f)
    (hfg : ∀ (p : PriceAt S.B), Good S.arena p → ∀ w,
      g p w - b ≤ n * (f p w - c)) : PolynomialFormula S d M f c := by
  unfold PolynomialFormula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hg _ _ _))
    intro s
    change n * (c - _) ≤ b - _
    rw [← neg_sub, mul_neg, ← neg_sub (g _ _), neg_le_neg_iff]
    exact hfg _ (hs.good s) _
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    rw [mul_add, mul_add, mul_left_comm n d.t, mul_left_comm n d.q]
    exact add_le_add (add_le_add le_rfl (hfg _ hs.cold_good _))
      (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)

theorem pf_limit {I : Type} (l : Filter I) [l.NeBot]
    (R : I → (K →+* ℂ) → ℝ) (F : I → Profile S ν) (C : I → ℝ)
    (hR : ∀ σ, Tendsto (fun j => R j σ) l (𝓝 (M σ)))
    (hF : ∀ w, Tendsto (fun j => F j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun s => F j (S.lab s) d.w)) l
      (𝓝 (S.mean v d.t (fun s => f (S.lab s) d.w))))
    (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, PolynomialFormula S d (R j) (F j) (C j)) : PolynomialFormula S d M f c := by
  simp only [PolynomialFormula, Mean.sub, Mean.const, Finset.expect] at *
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · exact tendsto_finsetSum _ fun v _ => (hC.sub (hv v)).const_mul _
  · exact (tendsto_finsetSum _ fun σ _ =>
      (((hR σ).const_mul _).add ((hF _).sub hC)).add (((hF _).sub hC).const_mul _)
      ).const_smul _

theorem pf_eps (R : ℝ → (K →+* ℂ) → ℝ)
    (hR : ∀ σ, Tendsto (fun ε => R ε σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → PolynomialFormula S d (R ε) f (c - ε)) : PolynomialFormula S d M f c := by
  refine pf_limit (𝓝[>] 0) R (fun _ => f) (fun ε => c - ε) hR
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_sub c
  · exact eventually_nhdsWithin_of_forall h

namespace Core
variable (hs : Core S)
include hs

variable {X : Type} {T : X → A} (L : Layout Plane X) (m : ν →₀ ℕ)
    {P : X → MvPolynomial ν A}

theorem bdd_real [Finite X] (T : X → S.B) (v t) :
    Mean.Bdd (fun s : S.Ω v t => (S.lab s).price.real L T) := by
  obtain ⟨_,_,_,hc⟩ := hs.regular v t
  exact Mean.bdd_of_continuous (hc L T)

theorem bounded_mon [Finite X] : Bounded S (S.monProf L T m) :=
  fun v t _ => (hs.bdd_real L _ v t).sub (.const _)

theorem bounded_poly [Finite X] [Finite ν] : Bounded S (S.polyProf L P) :=
  fun v t _ => hs.bdd_real L _ v t

variable [Fintype X]

theorem pf_mon (hne : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (ha : Arch i T (fun σ => M σ - wt m (d.radius σ))) :
    PolynomialFormula S d M (S.monProf L T m) (S.monProf L T m S.cold d.w) := by
  simp only [PolynomialFormula, System.monProf, sub_sub_sub_cancel_right]
  apply (hs.pf L hne hi ha _ d.ht).trans_eq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hr : d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w) := by
    funext j; simp [Params.radius, mul_div_cancel₀ _ d.ht.ne']
  rw [mul_sub, ← smul_eq_mul d.t (wt m _), ← map_smul, hr,
    map_add, map_sub, map_smul, map_sub, smul_eq_mul]
  ring

theorem pf_poly [Finite ν] (hne : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (ha : PolyArch i P d.radius M) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  apply pf_eps (fun _ => M) (fun _ => tendsto_const_nhds)
  intro ε hε
  obtain ⟨n,m,e,h⟩ := hs.cold_good.extract L hne d.w (half_pos hε)
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr e.pos)
    (hs.pf_mon (L.pow n) m e.ne (int_coeff_pow hi n m) ((ha.pow n).cauchy m))
    (hs.bounded_mon _ _) (hs.bounded_poly _) ?_
  intro p hp w
  dsimp only [System.monProf, System.polyProf]
  linarith only [h, e.le hp w]

end Core
end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Sign
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

section
variable (s : ν → Bool)
open MvPolynomial

private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  apply DFunLike.congr_fun (f := (eval₂Hom e z).comp (reflect s)) _ f
  apply MvPolynomial.ringHom_ext
  · simp [reflect]
  · intro j
    cases h : s j <;> simp [reflect, signed, h]

private theorem reflect_twice (P : X → MvPolynomial ν A) :
    reflect s ∘ reflect s ∘ P = P := by
  have : (reflect (A := A) s).comp (reflect s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [reflect]
    · intro j
      cases h : s j <;> simp [reflect, signed, h]
  funext x
  exact DFunLike.congr_fun this (P x)

private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_
    (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _

variable {P : X → MvPolynomial ν A}

private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg

private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun _ => by
        simp only [Function.comp_apply]; unfold Arena.eval; exact reflect_eval s a.emb (a.x w) _
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)

private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end

variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}

theorem Core.pf_sign [Finite ν] [Nonempty J] {S : System i} (hs : Core S)
    (L : Layout Plane X) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    {d : Params K ν} {M} {sign : J → ν → Bool} (ha : SignArch i P d.radius M sign) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  classical
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let L' := Layout.pi (fun _ : J => L)
  have harch : PolyArch i Q d.radius (fun σ => Fintype.card J * M σ) := by
    intro σ z hz
    unfold Q
    rw [anorm_tpi]
    simpa only [R, anorm, Function.comp_apply, reflect_eval] using ha σ z hz
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hmul (p) (hg : Good S.arena p) (w) :
      S.polyProf L' Q p w = Fintype.card J * S.polyProf L P p w := by
    have e : S.arena.eval w ∘ Q = tpi (fun j => S.arena.eval w ∘ R j) := by
      funext x; simp [Q, tpi]
    rw [System.polyProf, poly, e,
      p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hP))]
    change ∑ j, poly S.arena p L (reflect (sign j) ∘ P) w = _
    simp [reflect_eq _ hg L w hP hi, System.polyProf]
  have hq := hs.pf_poly L' hne
    (fun _ => (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)) harch
  refine hq.transfer hs (by positivity) (hs.bounded_poly _) (hs.bounded_poly _) ?_
  intro p hg w
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Trial
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

namespace Trial

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl

end Trial
end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Valid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]

namespace Trial

variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem body_sep : (T.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _

end Trial

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_TensorTrials
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Tensor presentations of trials and batches

Place tap labels alongside tensor products of trial coefficients; the total
over assignments is the polynomial tensor used at a finite rear stage.
For batches take products first and sum only over prescribed assignment words.
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B ν X : Type} [Field A] [Field B]
    (T : Trial A ν X)

theorem gears_unit : ∃ k, ∀ x, T.gears.coeff x k = 1 := by
  choose k hk using T.unit
  exact ⟨k, fun x => Finset.prod_eq_one (fun s _ => hk s x)⟩

variable [Finite X] (R : Rows X) (r : ℝ)

omit [Finite X] in
theorem listen_sep : (T.listen R r).Separates := fun _ _ h =>
  T.sep _ _ fun a => (h a).1

variable {n : ℕ}

theorem tape_ne [Nonempty X] : (T.tape R r).total ≠ 0 := by
  obtain ⟨k,hk⟩ := T.gears_unit
  let x : X := Classical.ofNonempty
  unfold tape
  refine Function.ne_iff.mpr ⟨((T.listen R r).encode x, k), ?_⟩
  rw [Fam.total_view_tmul_encode _ (T.listen_sep R r), hk]
  exact one_ne_zero

theorem batchTape_ne {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (T.batchTape R r s).total ≠ 0 := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨k,hk⟩ := T.gears_unit
  unfold batchTape tape
  refine Function.ne_iff.mpr ⟨(fun i => ((T.listen R r).encode (w i), k)), ?_⟩
  rw [Fam.total_batch_encode _ (T.listen_sep R r) w hw (fun _ => k)]
  rw [Finset.prod_eq_one (fun i _ => hk (w i))]
  exact one_ne_zero

theorem tape_coeff_int (x : X) (i) : (T.tape R r).coeff x i ∈ intPoly ν A := by
  refine (intPoly ν A).mul_mem ?_ ((intPoly ν A).prod_mem (fun s _ => T.integral s _ _))
  simp only [Fam.view, Fam.basis]
  split
  · exact (intPoly ν A).one_mem
  · exact (intPoly ν A).zero_mem

theorem tape_int (i) : (T.tape R r).total i ∈ intPoly ν A := by
  let := Fintype.ofFinite X
  rw [Fam.total_apply]
  exact (intPoly ν A).sum_mem fun _ _ => T.tape_coeff_int ..

theorem batchTape_int (s : Finset (Fin n → X)) (i) :
    (T.batchTape R r s).total i ∈ intPoly ν A := by
  rw [Fam.total_apply]
  refine (intPoly ν A).sum_mem fun w _ => ?_
  change ∏ j, (T.tape R r).coeff (w.val j) (i j) ∈ _
  exact (intPoly ν A).prod_mem fun _ _ => T.tape_coeff_int ..

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

omit [Finite X] in
theorem gears_gen :
    (∑ s, (T.leg a p w s).atSite (T.site s)).Gen (T.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (T.gen_leg a p w s).atSite (T.site s)).reindex
    (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  intro x i
  exact (map_prod (a.eval w) _ _).symm

theorem tape_gen : ((T.body a p w).backed R r).Gen
    ((Fam.view _ (T.listen R r)).tmul (T.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed, body, add_right_comm, ← Body.view_sup]
  exact (Body.view_gen _ _).add (T.gears_gen ..)

variable [Costs]

theorem tape_ord :
    ((T.body a p w).backed R r).ord =
    poly a p (T.tape R r).lay (T.tape R r).total w := by
  rw [Costs.ord_eq (T.tape_gen ..)]
  exact congrArg (p.price.real (T.tape R r).lay)
    (funext fun _ => Fam.total_view_tmul_map T.gears (a.eval w) _)

theorem batchTape_ord (s : Finset (Fin n → X)) :
    (((T.body a p w).backed R r).batch s).ord =
    poly a p (T.batchTape R r s).lay (T.batchTape R r s).total w := by
  rw [Costs.ord_eq ((T.tape_gen ..).batch s)]
  exact congrArg (p.price.real (T.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map T.gears (a.eval w) s _)

end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_BatchArch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone
open scoped BigOperators

variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (T.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  obtain ⟨k,hk⟩ := T.gears_unit
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k
    rwa [hk, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.batchTape R r s).total a)‖ = 0 := by
    suffices (T.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) T.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (T.batchTape R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, T.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode T.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0

theorem Arch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {J : Type} [Fintype J] {sign : J → ν → Bool} {ρ M}
    (h : T.Arch i ρ M sign) {ε : ℝ} (hε : 0 < ε) (hs : Typical s ε) :
    SignArch i (T.batchTape R r s).total ρ
      (fun σ => n * ((1+ε) * M σ + T.dim)) sign := by
  intro σ z hz
  obtain ⟨b,hb,hm⟩ := h σ z hz
  have hk (j : J) (x) (k) :
      ‖MvPolynomial.eval₂Hom σ (signed (sign j) z) (T.gears.coeff x k)‖ ≤ Real.exp (b j x) := by
    change ‖MvPolynomial.eval₂Hom σ _ (∏ l, T.coeff l (k l) x)‖ ≤ _
    rw [map_prod, norm_prod]
    exact hb j x k
  apply (Finset.prod_le_prod (fun _ _ => anorm_nonneg ..)
    (fun j _ => batch_bound R r _ _ hs (b j) (hk j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
  grw [hm]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Limit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx

end Model

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

namespace Model

lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl

lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _

end Model

lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩

namespace Model

/-- Pointwise compactness (for nonempty site space). -/
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))

theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)

end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Limit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Compactness of price sets

Code in this file **adapted** from `OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Limit.lean` in this repository.
Modification: relax the "tracks" hypothesis to convergence (or just boundedness
for existence of limits), with a kernel inequality to handle the transition.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

private lemma av_limit {u : Ultrafilter I} (m : Model u φ)
    (hb : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) :
    ∃ v : AbsoluteValue A ℝ, ∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x)) := by
  have ha (x) : ∃ a, Tendsto (fun i => w i (φ i x)) u (𝓝 a) := by
    obtain ⟨b,hb⟩ := hb x
    have he : ∀ᶠ i in u, w i (φ i x) ∈ Set.Icc 0 b :=
      hb.mono fun i hi => ⟨(w i).nonneg _,hi⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun i => w i (φ i x))) (le_principal_iff.mpr he)
    exact ⟨a,ha⟩
  choose f hf using ha
  have fm (x y) : f (x*y) = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
      ((m.mul x y).mono fun i hi => by simp only [hi,map_mul])
  have f1 : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      (m.one.mono fun i hi => by simp only [hi,map_one])
  refine ⟨⟨⟨f,fm⟩,fun x => ge_of_tendsto' (hf x) (fun i => (w i).nonneg _),?_,?_⟩,hf⟩
  · intro x
    change f x = 0 ↔ _
    constructor
    · intro hz
      by_contra h
      rw [← mul_inv_cancel₀ h, fm, hz, zero_mul] at f1
      exact zero_ne_one f1
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (m.zero.mono fun i hi => by simp only [hi,map_zero])
  · intro x y
    apply le_of_tendsto_of_tendsto (hf _) ((hf x).add (hf y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (w i).add_le _ _

theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) (P : ∀ i, Price W (w i)) :
    ∃ v, ∃ Q : Price W v, (∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x))) ∧
      Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  obtain ⟨v,tr⟩ := av_limit m hbdd
  choose d hd using hbdd
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (d (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [eventually_all.mpr fun x => hd (T x)] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        (logBot_mono ((w i).nonneg _) (hi x)).trans (hb ⟨x,rfl⟩))⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨v,{
    toFlexPrice := flexPrice m tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, tr, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

open Filter

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Box
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor

variable {A B K X : Type} [Field A] [Field B] [Field K] [NumberField K]

variable {H : ColdPrice A} {a : Arena A B} {i : K →+* A} {t : ℝ} {v : FinPlace K}

private theorem Valid.limit {I : Type} {g : B → ℝ} {p : I → PriceAt B}
    (u : Ultrafilter I) (h : ∀ i, Valid H a g (p i)) :
    ∃ q : PriceAt B, Valid H a g q ∧
      (∀ y, Tendsto (fun i => (p i).av y) u (𝓝 (q.av y))) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → B),
        Tendsto (fun i => (p i).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (u : Filter I) (fun _ => @id B) := by constructor <;> simp
  obtain ⟨v,Q,hv,hQ⟩ := price_limit m (fun y => ⟨_,Eventually.of_forall (fun i => (h i).bdd y)⟩)
    (fun i => (p i).price)
  have gen (r n) : v (a.var r n) = Real.exp (-r) :=
    tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (Eventually.of_forall (fun i => (h i).good.generic r n))
  let q : PriceAt B := ⟨v,Q,fun x hx => ⟨a.var (-Real.log x) 0,
    by rw [gen,neg_neg,Real.exp_log hx]⟩⟩
  obtain ⟨i₀,_⟩ := (u : Filter I).eventually_true.exists
  refine ⟨q, ⟨⟨(h i₀).good.inj,gen,?_⟩,fun y => le_of_tendsto' (hv _) (fun i => (h i).bdd y),?_⟩,
    hv,hQ.real m⟩
  · intro ν X _ _ w L s hs hL T D hD d hd
    exact le_of_tendsto_of_tendsto' ((hQ.real m L _).sub_const _)
      ((hQ.real m L _).add_const _) (fun i => (h i).good.lower w hs hL hD hd)
  · intro X _ L T hT
    exact le_of_tendsto' (hQ.real m L _) (fun i => (h i).upper _ hT)

private theorem rd_code [Finite X] (L : Layout Plane X) (T : X → B) (p : PriceAt B) :
    rd L T (code p) = p.price.real L T :=
  p.price.real_comap _ _ _

private theorem existsValidBox (H : ColdPrice A) (a : Arena A B) (g : B → ℝ) :
    ∃ b : Box H a, ∀ p, Valid H a g p → ∃ s : b.Ω, code (b.lab s) = code p := by
  let S := code '' {p | Valid H a g p}
  choose lab h he using fun c : S => c.property
  have cpt : CompactSpace S := by
    constructor
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro u _
    obtain ⟨q,hq,hav,hpr⟩ := Valid.limit u h
    refine ⟨⟨code q, ⟨q,hq,rfl⟩⟩,trivial,?_⟩
    rw [nhds_subtype, ← map_le_iff_le_comap]
    refine Tendsto.congr he ?_
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr hav
    · exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun L =>
        tendsto_pi_nhds.mpr (hpr L)
  have ccode : Continuous (fun s => code (lab s)) := by simp_rw [he]; fun_prop
  refine ⟨⟨S,lab, fun s => (h s).good, fun s => Valid.upper (h s),
    fun y => (continuous_apply y).comp ccode.fst, ?_⟩, ?_⟩
  · intro X _ L T
    simp_rw [← rd_code]
    exact (show Continuous (rd L T) by unfold rd; fun_prop).comp ccode
  · intro p hp
    exact ⟨⟨code p,⟨p,hp,rfl⟩⟩, he _⟩

private theorem sample_dense [IsAlgClosed A]
    (ht : 0 < t) (p : H.Sample i t v) :
    DenseRange (fun x : Aˣ => Real.log (p.av x)) := by
  obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
  let a := i y
  have ha : 1 < p.av a := by rw [p.av_map]; exact Real.one_lt_rpow hy ht
  let b := Real.log (p.av a)
  have sur : Function.Surjective (· * b) :=
    fun x => ⟨_,div_mul_cancel₀ x (Real.log_pos ha).ne'⟩
  apply (sur.denseRange.comp Rat.denseRange_cast
    (continuous_id'.mul continuous_const)).mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
    exact not_lt_of_ge zero_le_one ha
  refine ⟨Units.mk0 (z ^ q.num) (zpow_ne_zero _ nz), ?_⟩
  change Real.log (p.av (z ^ q.num)) = (q : ℝ) * Real.log (p.av a)
  rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem denominator (x : A) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * x) := by
  simpa only [zsmul_eq_mul] using
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple

private theorem sample_bdd (H : ColdPrice A) (i : K →+* A) (v : FinPlace K)
    (d : ℝ) (x : A) : ∃ c : ℝ, ∀ t, 0 < t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c := by
  obtain ⟨z,hz,h⟩ := denominator x
  have hpos := v.abv.pos (show (z : K) ≠ 0 by exact_mod_cast hz)
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d)).bddAbove_image
    (f := fun t => (v.abv z ^ t)⁻¹) (by
      simp_rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
      fun_prop)
  refine ⟨c,fun t ht htd p => le_trans ?_ (hc ⟨t,⟨ht.le,htd⟩,rfl⟩)⟩
  have hb := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at hb
  dsimp only
  rw [← one_div]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hpos _)).mpr hb

theorem exists_box [IsAlgClosed A]
    (he : Extending a) (H : ColdPrice A) (i : K →+* A) (v : FinPlace K) (d : ℝ) :
    ∃ b : Box H a, ∀ t, 0 < t → t ≤ d → b.Covers i v t := by
  choose f hf using sample_bdd H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,hb⟩ := existsValidBox H a g
  refine ⟨b,fun t ht htd p => ?_⟩
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ :=
    hg _ p.price (fun x => hf x t ht htd p) (sample_dense ht p)
  have hq : Valid H a g q := by
    refine ⟨hgood,hbdd,?_⟩
    intro X _ L T hT
    rw [hpr]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (fun x => abv_le_one_of_isIntegral p.price.ultra (hT x))
  obtain ⟨s,hs⟩ := hb q hq
  refine ⟨s,fun x => (congrArg (fun c => c.1 (a.emb x)) hs).trans (hav x),?_⟩
  intro X _ L T
  rw [← rd_code,hs,rd_code,hpr]

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Generic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set

private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f)
    (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let l : Filter I := {
    sets := {p | ∃ s t, IsOpen s ∧ Dense s ∧ IsOpen t ∧ x ∈ t ∧
      ∀ i, f i ∈ s → f i ∈ t → i ∈ p}
    univ_sets := ⟨univ,univ,isOpen_univ,dense_univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ h
      exact ⟨s,t,a,b,c,d,fun i hs ht => h (e i hs ht)⟩
    inter_sets := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ ⟨s',t',a',b',c',d',e'⟩
      exact ⟨s ∩ s', t ∩ t', a.inter a', b.inter_of_isOpen_left b' a, c.inter c',
        ⟨d,d'⟩, fun i hs ht => ⟨e i hs.1 ht.1, e' i hs.2 ht.2⟩⟩
  }
  have : l.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨s,t,a,b,c,d,e⟩
    obtain ⟨i,ht,hs⟩ := hf.exists_mem_open (c.inter a) (b.inter_open_nonempty _ c ⟨x,d⟩)
    exact e i hs ht
  refine ⟨Ultrafilter.of l, ?_, ?_⟩
  · intro s hs
    rw [mem_map]
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact Ultrafilter.of_le l ⟨univ,t,isOpen_univ,dense_univ,ho,hx,fun _ _ h => ht h⟩
  · intro s ho hd
    exact Ultrafilter.of_le l ⟨s,univ,ho,hd,isOpen_univ,trivial,fun _ h _ => h⟩

variable {ν ι : Type}

private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩

variable {A : Type} [Field A] {I : Type}

theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) :=
    (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) :
      Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simp only [term,map_mul]
    exact (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm) (l := term i) (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Interpolate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Matrix

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}

section
variable {D : Type} [Fintype D] [DecidableEq D]

private theorem det_row {M : Matrix D D A} (h : IsUnit M.det)
    (d : D) (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  have hc : ∑ k, c k • M k = x := by
    have h1 : c ᵥ* M = x := by
      unfold c
      rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
    exact Eq.trans (funext fun _ => Finset.sum_apply _ _ _) h1
  exact (congrArg (fun y => (M.updateRow d y).det) hc.symm).trans
    (M.det_updateRow_sum d c)

private theorem matrix {S : Set (D → A)} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C : ℝ} (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t : ℝ} (ht : 1 < t) :
    ∃ M : Matrix D D A, (∀ j, M j ∈ S) ∧ IsUnit M.det ∧
      ∀ d j, r d * v (M⁻¹ d j) ≤ t := by
  have seed (s : Finset D) : ∃ M : Matrix D D A, IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M,hd,hrw⟩ := ih
      obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0 := by
        by_contra! hz
        have e := congrArg (fun m : Matrix D D A => m j j) (mul_nonsing_inv M hd)
        simp [Matrix.mul_apply,hz] at e
      obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 (mul_pos (hr d) (v.pos hn))
      refine ⟨M.updateRow j x, ?_, ?_⟩
      · rw [det_row hd]
        exact (isUnit_iff_ne_zero.mpr (fun e => hpos.ne' (v.eq_zero.mpr e))).mul hd
      · intro k hk
        by_cases e : k = j
        · rw [e, updateRow_self]
          exact hx
        rw [updateRow_ne e]
        exact hrw _ ((Finset.mem_insert.mp hk).resolve_left e)
  let R := (fun M : Matrix D D A => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R :=
    ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le (fun i => hb _ (hM i))⟩
  have hstart : ∃ a ∈ R, 0 < a := by
    obtain ⟨M,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨M, fun j => hM j (Finset.mem_univ _),rfl⟩,v.pos hd.ne_zero⟩
  obtain ⟨a,ha,hpos⟩ := hstart
  have hp : 0 < sSup R := hpos.trans_le (le_csSup b ha)
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (div_lt_self hp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun e =>
    ((div_pos hp ht0).trans hm).ne' (v.eq_zero.mpr e))
  refine ⟨M,hM,hd,fun d j => ?_⟩
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R := by
    apply le_csSup b
    refine ⟨_, ?_, rfl⟩
    intro k
    by_cases e : k = j
    · rw [e,updateRow_self]
      exact hx
    rw [updateRow_ne e]
    exact hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    ((mul_le_mul_of_nonneg_right hpos.le (v.nonneg _)).trans hle)

end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}

theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)} (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b : ℝ} (hb : Tendsto (fun i => p.real L (MvPolynomial.eval (x i) ∘ P)) u (𝓝 b)) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp (wt k.val w)
  let row i (k : D) := mon k.val (x i)
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  have he : ∀ᶠ i in u, ∀ k, v (row i k) ≤ C + 1 :=
    eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      (ge_mem_nhds (lt_of_le_of_lt (hC ⟨k,rfl⟩) (lt_add_one C)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}
  have hdom : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ y ∈ S, c < v (∑ k, y k * a k) := by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := ((he.and
      (hb.eventually (ge_mem_nhds (lt_add_of_pos_right b (half_pos hε))))).and
      (h.dom D a d c hc)).exists
    exact ⟨_,⟨i,⟨h1,h2⟩,rfl⟩,h3⟩
  obtain ⟨M,hM,hdet,hinv⟩ := matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; exact h1) hdom (Real.one_lt_exp_iff.mpr (half_pos hε))
  choose i hi hr using hM
  have recon : coeff P d = ∑ j, M⁻¹ d' j • T (i j) := by
    funext z
    rw [Finset.sum_apply]
    have hm : (fun j => T (i j) z) = M *ᵥ (fun k => (P z).coeff k.val) := by
      funext j
      rw [mulVec, ← hr j]
      exact expand (hD z) (RingHom.id _) _
    change (P z).coeff d = (M⁻¹ *ᵥ (fun j => T (i j) z)) d'
    rw [hm,mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have bound : p.real L (coeff P d) ≤
      (ε/2 - wt d w + (b + ε/2)) + Flat.width s * Real.log (Fintype.card D) := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, recon, WithBot.coe_add]
    refine p.val_sum_le hs hL (fun j => ?_)
    rw [p.val_smul, WithBot.coe_add]
    refine add_le_add ?_ ((p.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hi j).2))
    rw [← logBot_exp, Real.exp_sub]
    exact logBot_mono (v.nonneg _)
      ((le_div_iff₀' (Real.exp_pos _)).mpr (hinv d' j))
  rw [Fintype.card_coe] at bound
  linarith only [bound]

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Extend
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {ν A B : Type} [Field A] [Field B]

/-- Compose a ring model with passage to fractions. -/
private theorem model_fraction {I R : Type} [CommRing R] [IsDomain R]
    [Algebra R B] [IsFractionRing R B]
    (u : Ultrafilter I) (eval : I → R →+* A)
    (h : ∀ r, r ≠ 0 → ∀ᶠ i in u, eval i r ≠ 0) :
    ∃ φ : I → B → A, Price.Model u φ ∧
      ∀ r, ∀ᶠ i in u, φ i (algebraMap R B r) = eval i r := by
  let e : R →+* Germ (u : Filter I) A := {
    toFun r := ↑(fun i => eval i r)
    map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_one _)
    map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_zero _)
    map_add' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add _ _ _)
    map_mul' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul _ _ _)
  }
  have ie : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro r eq
    by_contra ne
    have hz : ∀ᶠ i in u, eval i r = 0 := Germ.coe_eq.mp eq
    obtain ⟨i, h1,h2⟩ := ((h _ ne).and hz).exists
    exact h1 h2
  let k : B →+* Germ (u : Filter I) A := IsFractionRing.lift ie
  have hrep (g : Germ (u : Filter I) A) : ∃ x : I → A, ↑x = g := by
    exact Germ.inductionOn g (fun x => ⟨x,rfl⟩)
  choose rep hr using fun b => hrep (k b)
  refine ⟨fun i b => rep b i, ⟨?_,?_,?_,?_⟩,?_⟩
  · exact Germ.coe_eq.mp ((hr _).trans (map_zero _))
  · exact Germ.coe_eq.mp ((hr _).trans (map_one _))
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x+y) : I → A) : Germ (u : Filter I) A) = ↑(rep x + rep y) by
      rw [Germ.coe_add,hr,hr,hr,map_add])
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x*y) : I → A) : Germ (u : Filter I) A) = ↑(rep x * rep y) by
      rw [Germ.coe_mul,hr,hr,hr,map_mul])
  · intro r
    exact Germ.coe_eq.mp ((hr _).trans (IsFractionRing.lift_algebraMap ie r))

open MvPolynomial
section

private theorem poly_upper (w : ν → ℝ) (f : A → ℝ) (P : MvPolynomial ν A) :
    ∃ b : ℝ, ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, v (eval (x i) P) ≤ b := by
  let r (d : ν →₀ ℕ) := Real.exp (wt d w) + 1
  refine ⟨∑ d : P.support, r d.val * f (P.coeff d.val), ?_⟩
  intro v h I u x hx
  have he (d : P.support) : ∀ᶠ i in u, v (mon d.val (x i)) ≤ r d.val :=
    (hx.mon_lim d.val).eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [eventually_all.mpr he] with i hi
  change v (eval₂Hom (RingHom.id _) (x i) P) ≤ _
  rw [expand (P := P) (D := P.support) (fun _ => id)]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, RingHom.id_apply]
  exact mul_le_mul (hi d) (h _) (v.nonneg _) ((v.nonneg _).trans (hi d))

private theorem poly_lower (w : ν → ℝ) (f : A → ℝ) {P : MvPolynomial ν A} (hP : P ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, b < v (eval (x i) P) := by
  obtain ⟨d,hd⟩ : ∃ d, P.coeff d ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.ext _ _ fun d => by simp [h])
  let c := P.coeff d
  let r := max (f c⁻¹) 0 + 1
  have rp : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨_, mul_pos (Real.exp_pos (wt d w)) (inv_pos.mpr rp), ?_⟩
  intro v h I u x hx
  have lt : (v c)⁻¹ < r := by
    rw [← map_inv₀]
    exact ((h _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  filter_upwards [hx.dom P.support (fun t => P.coeff t.val)
    ⟨d,mem_support_iff.mpr hd⟩ _
    (mul_lt_mul_of_pos_left ((inv_lt_comm₀ rp (v.pos hd)).mpr lt) (Real.exp_pos _))]
    with i hi
  change _ < v (eval₂Hom (RingHom.id _) (x i) P)
  rw [expand (P := P) (D := P.support) (fun _ => id)]
  exact hi

variable [Algebra (MvPolynomial ν A) B] [IsFractionRing (MvPolynomial ν A) B]

private theorem fraction_upper (w : ν → ℝ) (f : A → ℝ) (y : B) :
    ∃ b : ℝ, ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ φ : I → B → A, Price.Model u φ →
        (∀ P : MvPolynomial ν A, ∀ᶠ i in u, φ i (algebraMap _ B P) = eval (x i) P) →
        ∀ᶠ i in u, v (φ i y) ≤ b := by
  obtain ⟨P,Q,hQ,eq⟩ := IsFractionRing.div_surjective (MvPolynomial ν A) y
  have qne : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have rel : y * algebraMap _ B Q = algebraMap _ B P := by
    rw [← eq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ B)).mpr qne)]
  obtain ⟨b,hb⟩ := poly_upper w f P
  obtain ⟨c,hc0,hc⟩ := poly_lower w f qne
  refine ⟨b/c, ?_⟩
  intro v h I u x hx φ m a
  filter_upwards [hb h hx,hc h hx,m.mul y (algebraMap _ B Q),a P,a Q]
    with i hi hj hk hp hq
  rw [rel,hp,hq] at hk
  rw [hk,map_mul] at hi
  exact (le_div_iff₀ hc0).mpr ((mul_le_mul_of_nonneg_left hj.le (v.nonneg _)).trans hi)

end

section
variable [Algebra (MvPolynomial Vars A) B]

private theorem label_inj [Finite ν] (w : ν → ℝ) : Function.Injective (label w) :=
  fun _ _ h => (Arena.num ν).injective (congrArg Prod.snd h)

private theorem arena_eval [Finite ν] (w : ν → ℝ) (P : MvPolynomial ν A) :
    arena.eval w P = algebraMap _ B (rename (label w) P) := by
  have : arena.eval w = (algebraMap _ B).comp (rename (R := A) (label w)).toRingHom := by
    ext
    · simp [arena]
    · simp [arena, Arena.x, label]
  rw [this]; rfl

variable [IsFractionRing (MvPolynomial Vars A) B]

private theorem inj [Finite ν] (w : ν → ℝ) :
    Function.Injective ((arena : Arena A B).eval w) := by
  intro x y h
  rw [arena_eval, arena_eval] at h
  exact rename_injective _ (label_inj w) ((IsFractionRing.injective _ B) h)

private theorem extending : Extending (arena : Arena A B) := by
  let a : Arena A B := arena
  intro f
  choose g hg using fraction_upper (B := B) radius f
  refine ⟨g, fun v P vf vd => ?_⟩
  obtain ⟨u,hu⟩ := orthogonal_eval v P.ultra vd radius
  let x (i : Vars → Aˣ) (j : Vars) : A := i j
  have hx : Orthogonal v u x radius := hu id Function.injective_id
  have hne : ∀ R : MvPolynomial Vars A, R ≠ 0 → ∀ᶠ i in u, eval (x i) R ≠ 0 := by
    intro R hn
    obtain ⟨c,hc,h⟩ := poly_lower radius f hn
    exact (h vf hx).mono fun _ hi e => (hc.trans hi).ne' (v.eq_zero.mpr e)
  obtain ⟨φ,m,ev⟩ := model_fraction (B := B) u _ hne
  have b (y) := hg y vf hx φ m ev
  obtain ⟨z,Q,hz,hQ⟩ := price_limit m (fun y => ⟨_,b y⟩) (fun _ => P)
  have emb (y : A) : ∀ᶠ i in u, φ i (a.emb y) = y :=
    (ev (C y)).mono fun i hi => hi.trans (eval_C ..)
  have eq {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
      Q.real L (a.emb ∘ T) = P.real L T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hQ.real m L _) tendsto_const_nhds ?_
    filter_upwards [eventually_all.mpr (fun t => emb (T t))] with i hi
    rw [show φ i ∘ a.emb ∘ T = T from funext hi]
  have gen (s n) : z (a.var s n) = Real.exp (-s) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hz _) (hx.variable_lim (s,n)) ?_
    filter_upwards [ev (X (s,n))] with i hi
    exact congrArg v (hi.trans (eval_X ..))
  have onto (b : ℝ) (hb : 0 < b) : ∃ y, z y = b :=
    ⟨a.var (-Real.log b) 0, by rw [gen,neg_neg,Real.exp_log hb]⟩
  refine ⟨⟨z,Q,onto⟩, ⟨fun w => inj w,gen,?_⟩, fun y => le_of_tendsto (hz y) (b y),
    fun y => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
      ((emb y).mono fun i hi => congrArg v hi), eq⟩
  intro ν X _ _ w L s hs hL T D hD d hd
  have hxe : Orthogonal v u (fun i => x i ∘ label w) (-w) :=
    hu _ (label_inj w)
  have conv : Tendsto (fun i => P.real L (eval (x i ∘ label w) ∘ T)) u
      (𝓝 (Q.real L (a.eval w ∘ T))) := by
    refine (hQ.real m L _).congr' ?_
    filter_upwards [eventually_all.mpr (fun t => ev (rename (label w) (T t)))] with i hi
    congr 1
    ext t
    simp only [Function.comp_apply, a, arena_eval, hi, eval_rename]
  change Q.real L (a.emb ∘ _) - _ ≤ _
  rw [eq]
  simpa only [map_neg,sub_eq_add_neg] using hxe.interpolate P hs hL hD hd conv

end

theorem exists_extending (A : Type) [Field A] [CharZero A] :
    ∃ (B : Type) (_ : Field B) (_ : CharZero B) (a : Arena A B), Extending a :=
  ⟨FractionRing (MvPolynomial Vars A), inferInstance, inferInstance, arena, extending⟩

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Sampling
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface lemmas for the product formula
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence Tensor Arith

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]

/-- For any place, regardless of test, there exist samples. -/
lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩

/-- Product formula indexed by any finite type of distinct places. -/
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

attribute [local instance] primes_fact

lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

instance instNonemptyAbove (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

end Place

namespace FinPlace

open Place

variable (i : K →+* L) (v : FinPlace K)

instance instNonemptyAbove : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Descent
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Weight-descent code adapted from
`OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Descent.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators

variable {A K E X : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem down [Finite X] (i : K →+* A) (T : X → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (j : K →+* E) (k : E →+* A) (U : X → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨E, inferInstance, NumberField.of_module_finite K _, algebraMap _ _,
    E.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩

theorem finite_conjugates (a : A) :
    (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  obtain ⟨F,_,_,_,k,U,_,h⟩ := down (algebraMap ℚ A) (fun _ : Unit => a)
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, congrArg σ (congrFun h ()).symm⟩

omit [NumberField K] in
theorem exists_arch (i : K →+* A) [Fintype X] (T : X → A) : ∃ M, Arch i T M := by
  choose b hb using fun x => ((finite_conjugates (T x)).image (‖·‖)).bddAbove
  exact ⟨fun _ => ∑ x, b x, fun σ => le_trans (Finset.sum_le_sum fun x _ =>
    hb x ⟨_,⟨σ,rfl⟩,rfl⟩) (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))⟩

private theorem expect_infinite (f : InfinitePlace K → ℝ) :
    (𝔼 σ, f (.mk σ)) = ∑ v, (Place.inf v).weight * f v := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

variable [Fintype X]

private theorem arch_le (j : K →+* E) (k : E →+* A) {U : X → E} (hn : U ≠ 0)
    {M} (h : Arch (k.comp j) (k ∘ U) M) :
    Price.arch U ≤ 𝔼 σ, M σ := by
  rw [Price.arch, ← expect_infinite (fun v => Real.log (Price.archEu v U)), ← Emb.expect_comp j]
  refine Finset.expect_le_expect fun τ _ => ?_
  rw [Real.log_le_iff_le_exp (Price.archEu_pos _ hn)]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  refine le_trans ?_ (h σ)
  rw [Price.archEu,finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖σ ((k ∘ U) y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (σ (k (U x))))

private lemma weight_above (i : K →+* E) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    (i : K →+* A) (L : Layout Plane X) {T : X → A}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
    (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ := by
  classical
  obtain ⟨E,_,_,j,k,U,rfl,rfl⟩ := down i T
  have inj : Function.Injective
      (fun z : (Σ v : V, FinPlace.Above j v) => z.2.val) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hun : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hui (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  obtain ⟨P,hP⟩ := ColdPrice.ProductFormulaAt.query (pf k) L hun hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose w hw using fun v : V => Finite.exists_max (fun w =>
    (P ⟨v,w⟩).price.real L (k ∘ U))
  let q (v : V) : H.Sample (k.comp j) t v :=
    ⟨(P ⟨v,w v⟩).av, (P ⟨v,w v⟩).price,
      fun x => ((P ⟨v,w v⟩).av_map (j x)).trans (by
        change (w v).val.abv (j x) ^ t = _
        rw [← FinPlace.abv_comap, (w v).property]),
      (P ⟨v,w v⟩).upper⟩
  let p v : H.Sample (k.comp j) t v :=
    if hv : v ∈ V then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf _) ht v).some
  refine ⟨p, le_trans ?_ (mul_le_mul_of_nonneg_left (arch_le _ _ hun h) ht.le)⟩
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
  rw [← mul_neg, neg_sub, ← weight_above j v, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_MeanFormula
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}

namespace Box

section
omit [NumberField K]

private theorem nonneg (b : Box H a) (r : Test i) (s : b.Ω) : 0 ≤ b.loss r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)

private theorem continuous_loss (b : Box H a) (r : Test i) : Continuous (b.loss r) :=
  continuous_const.sub (b.continuous_price _ _)

private theorem loss_prod (b : Box H a) (r q : Test i) (s : b.Ω) :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0 := by simpa [funext_iff] using r.ne
  simp only [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul _ _ _,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) (ne q)]
  ring

end

private theorem slice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.Base i v t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  exact ⟨⟨s,fun x => (ha (i x)).trans (p.av_map x)⟩,ha,hq⟩

end Box

private theorem charge_mono (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    {V W : Finset (FinPlace K)} (h : V ⊆ W) (s : ∀ v, (b v).Ω) :
    charge t b r W s ≤ charge t b r V s :=
  sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
    fun v _ _ => mul_nonneg v.place.weight_pos.le ((b v).nonneg _ _))

private theorem charge_prod (t : ℝ) (b : FinPlace K → Box H a) (r q : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    charge t b (r.prod q) V s = charge t b r V s + charge t b q V s := by
  simp only [charge, Box.loss_prod, show (r.prod q).M = r.M + q.M from rfl,
    Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  ring

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : Test i) (V : Finset (FinPlace K)) :
    ∃ s, 0 ≤ charge t b r V s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch V ht
  choose s _ hs using fun v => hb v (p v)
  exact ⟨s,sub_nonneg.mpr (by simpa only [Box.loss, hs])⟩

private theorem pf_mean (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ PFMean i t b M := by
  classical
  let S := {f | ∃ (r : Test i) (V : Finset (FinPlace K)), f = charge t b r V}
  have hz : 0 ∈ S := ⟨unitTest i,∅,funext fun s => by simp [charge,unitTest]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    exact ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => (charge_prod ..).le.trans
      (add_le_add (charge_mono _ _ _ Finset.subset_union_left _)
        (charge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact (charge_witness pf ht b hb r V).imp fun _ h => add_nonneg h hε.le
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous (continuous_const.sub
      (continuous_finsetSum _ (fun v _ => continuous_const.mul
        (((b v).continuous_loss _).comp (continuous_apply _)))))
  obtain ⟨n,hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M,hr,fun r V => ?_⟩
  have h := hn _ ⟨r,V,rfl⟩
  unfold charge at h
  rw [n.sub, n.const, n.sum V (fun v s => v.place.weight * (b v).loss r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ ((b v).continuous_loss _), n.mul]
  rfl

variable [IsAlgClosed A]

private theorem thermal (pf : H.ProductFormula) (he : Extending a)
    (i : K →+* A) (t : ℝ) :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).Base i v t) ∧ PFMean i t b M) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
    by_cases h : 0 < t
    · exact ⟨t,h,fun _ => rfl⟩
    exact ⟨1,zero_lt_one,fun ht => (h ht).elim⟩
  choose b₀ hb₀ using fun v => exists_box he H i v u
  choose b hb base using fun v => Box.slice (hb₀ v u hu le_rfl)
  obtain ⟨M,hr,hm⟩ := pf_mean pf hu b hb
  exact ⟨b,M,hr,fun ht => by rw [eq ht]; exact ⟨base,hm⟩⟩

private theorem cold (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ p : PriceAt B, Good a p ∧ Exact H a p := by
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b hb using fun v => exists_box he H i v 1
  let S (r : Test i) := {s | (b v).loss r s ≤ 0}
  have dir : Directed (· ⊇ ·) S := by
    intro r q
    have h (s) (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q := by
      simp only [S,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
      constructor <;> linarith only [hs,(b v).nonneg r s,(b v).nonneg q s]
    exact ⟨r.prod q,fun s hs => (h s hs).1,fun s hs => (h s hs).2⟩
  have ne (r) : (S r).Nonempty := by
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s, v.place.weight * (b v).loss r s ≤ t * 𝔼 σ, r.M σ := by
      obtain ⟨s,hs⟩ := charge_witness pf ht b (fun u => hb u _ ht hle) r {v}
      exact ⟨s v, by simpa [charge] using hs⟩
    have : Nonempty (b v).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((b v).continuous_loss r).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * 𝔼 σ, r.M σ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0:ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const (𝔼 σ, r.M σ)
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x,hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v.place.weight_pos.le).trans hx
  have cl (r) : IsClosed (S r) := isClosed_le ((b v).continuous_loss _) continuous_const
  let : Nonempty (Test i) := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi)
    (sub_nonpos.mp (Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,h⟩))

omit [IsAlgClosed A] in
private theorem Exact.av {p : PriceAt B} (eq : Exact H a p) (x : A) :
    p.av (a.emb x) = trivAV A x := by
  have one (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : p.av (a.emb x) = 1 := by
    let L : Layout Plane Unit := .atom 0 _
    have he : logBot (p.av (a.emb x)) = logBot (trivAV A x) := by
      rw [← p.price.val_const L, ← H.val_const L, p.price.val_eq_real _
          (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
          H.val_eq_real _ (fun e => hn (congrFun e ()))]
      exact congrArg _ (eq L (fun _ => hi))
    simpa [expBot_logBot (p.av.nonneg _), trivAV_eq_one hn] using congrArg expBot he
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  obtain ⟨d,hd,hi⟩ := denominator x
  have nd : (d : A) ≠ 0 := by exact_mod_cast hd
  have e := one _ (mul_ne_zero nd hn) hi
  rw [map_mul,map_mul,one d nd (isIntegral_intCast _),one_mul] at e
  exact e.trans (trivAV_eq_one hn).symm

theorem core_of_prices [CharZero B] (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ S : System i, Core S := by
  obtain ⟨p,hp,eq⟩ := cold pf he i
  choose b M hr hm using thermal pf he i
  let S : System i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic
  }
  refine ⟨S,hp,fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)

private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]

/-- The archimedean term in product formula is invariant under field extension. -/
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl

end Price

namespace ColdPrice

variable [Finite X] {A : Type} [Field A]

private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

/-- Product formula test on a subfield, retaining samples above it. -/
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

namespace Tower

variable {I : Type} {F : I → Type} [∀ i, Field (F i)]

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}

lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩

lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)

variable [∀ i, NumberField (F i)]

lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩

lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩

variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}

lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)

/-- Abstract tower limit, assuming the fields grow sufficiently. -/
lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht
  -- Test at each sufficiently large stage.
  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht
  -- Choose samples `P i v` over the tower (dummy samples outside `B`).
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h
  -- For each v take a limit of samples.
  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)
  -- Pass the estimate itself through the limit.
  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩

end Tower

namespace Tower

open scoped Classical

attribute [local instance] Stage.fd

omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
lemma grows_project (σ : A →+* ℂ) : Grows (Ultrafilter.of atTop) (project σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dite_eq_left (h x)⟩

end Tower

open Tower

/-- Existence of an arithmetic price satisfying the product formula. -/
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_FlexTopology
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

open Filter

lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩

/-- A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Admissible
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

instance instCompactSpacePoints : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Score
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

variable {X Y : Type} [Finite X] [Finite Y]

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Schanuel_ThermalPrice_CompactSelection
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

variable [TopologicalSpace X] [CompactSpace X]

lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCoeFunPriceForallObjReal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)

namespace FlexPrice

variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- Concatenating wires. -/
lemma wire_triangle (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    p.real (Layout.wire a c X) (wire X K) ≤
      p.real (Layout.wire a b X) (wire X K) + p.real (Layout.wire b c X) (wire X K) := by
  classical
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom b X)
    (fun ((x, z), y) => ((x, y), (y, z))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.2, h.1.2⟩) (Layout.pure_const ..)
    (by simp) (by simp [wire])

end FlexPrice

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

variable (X) [Nonempty X]

private lemma wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp

private lemma wireBal_nonpos (a b : Plane) (p : C.Space) : C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos ..)

private lemma wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl

private lemma wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]

private lemma wire_penalty (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.score_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le

/-- Win on a test while simultaneously attaining wire prices. -/
theorem exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y)) :
    ∃ p : C.Space, 0 ≤ C.score L T p ∧ ∀ v, WireTight C.H (p v).val := by
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_score L T)
    (C.scoreSystem.score_approx (C.score_mem L hT ht))
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a b)
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

variable [NumberField K]

/-- Product formula from height and TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

/-- Existence of a cold price with the product formula inequality,
for each number field in ℂ containing `i`, from the height input. -/
theorem localProductFormula_of_height (h : Price.HeightInput) : Price.LocalProductFormula := by
  intro K _ hI
  obtain ⟨H, height, htp⟩ := h K hI
  exact ⟨H, thermalize H height htp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Arithmetic tensor price input over a single number field
in ℂ containing i. -/
theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price_q852

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_ConstantTensors
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A Gauss system satisfying product formula on constant tensors
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Gauss

theorem exists_core {A K : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) : ∃ S : System i, Core S := by
  obtain ⟨H,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf A
  obtain ⟨B,_,_,a,e⟩ := exists_extending A
  exact core_of_prices h e i

end OAI.NumberTheory.Beal.Gauss
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Scale
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaling trials
-/

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

variable {A B ν X : Type} [Field A] [Field B]

namespace MatchBody

variable {p q : PriceAt B}

theorem add {b b' : Body p.lab X} {c c' : Body q.lab X} :
    MatchBody b c → MatchBody b' c' → MatchBody (b+b') (c+c') := by
  rintro ⟨t,h,k⟩ ⟨t',h',k'⟩
  exact ⟨_,h.add h',k.add k'⟩

theorem sum {J : Type*} {b : J → Body p.lab X} {c : J → Body q.lab X}
    (s : Finset J) (h : ∀ j ∈ s, MatchBody (b j) (c j)) :
    MatchBody (∑ j ∈ s, b j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨_,Body.zero_gen,Body.zero_gen⟩
  | insert j s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leg {J : Type} [Finite J] {m : Leg p.lab X} {n : Leg q.lab X}
    {f : J → X → B} (hm : m.Gen f) (hn : n.Gen f) (a : Plane) :
    MatchBody (m.atSite a) (n.atSite a) :=
  ⟨_,hm.atSite a,hn.atSite a⟩

variable [Finite X]

theorem view (V : View Plane X) : MatchBody (Body.view p.lab V) (Body.view q.lab V) :=
  ⟨_,Body.view_gen _ _,Body.view_gen _ _⟩

variable [Costs] {g : ℝ} {hg : 0 < g}

theorem ord_scale {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) : b.ord = g⁻¹ * (c.map (g • ·)).ord := by
  obtain ⟨t,h,k⟩ := h
  rw [Costs.ord_eq h, Costs.ord_eq (k.map _)]
  exact PriceAt.scale_real _ _ _ _

theorem cost_scale [Nonempty X] {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) (hb : b.Sep) (hc : c.Sep) (E : Env X) :
    b.cost E = g⁻¹ * (c.map (g • ·)).cost E := by
  obtain ⟨R,rfl⟩ := E.rows_exists
  have ht : Tendsto (fun r => g*r) atTop atTop := tendsto_id.const_mul_atTop hg
  refine tendsto_nhds_unique (Costs.tendsto_cost R hb) ?_
  refine (((Costs.tendsto_cost R (hc.map _)).comp ht).const_mul g⁻¹).congr (fun r => ?_)
  have h' : MatchBody (b.backed R r) (c.backed R r) := h.add (view _)
  have e : (R.backs r).map (g • ·) = R.backs (g*r) := by
    simp only [Rows.backs, View.map_map, Function.comp_def, smul_smul]
  dsimp only [Function.comp_apply]
  rw [h'.ord_scale]
  simp only [Body.backed, Body.add_map, Body.map_view, e]
  rw [mul_sub, mul_assoc g r, inv_mul_cancel_left₀ hg.ne']

end MatchBody

variable [Costs] [Finite X] [Nonempty X]

theorem Trial.price_scale [Finite ν]
    (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
    {g : ℝ} (hg : 0 < g) :
    T.price (a.scale g) (p.scale hg) w = g⁻¹ * (T.scale g).price a p (g • w) := by
  have h : MatchBody (T.body (a.scale g) (p.scale hg) w) (T.body a p (g • w)) := by
    unfold body
    refine (MatchBody.view T.tap).add (MatchBody.sum _ fun s _ => ?_)
    exact MatchBody.leg (T.gen_leg _ _ _ _) (T.gen_leg _ _ _ _) _
  have e : (T.body a p (g • w)).map (g • ·) = (T.scale g).body a p (g • w) := by
    simp only [body, Body.add_map, Body.sum_map, Body.map_view, Leg.map_atSite]; rfl
  rw [Trial.price, h.cost_scale (T.body_sep ..) (T.body_sep ..), e]
  rfl

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Mirror
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A lower bound by reflection

Slide the tap view to its reflection; the midpoint cost is zero.
Used for boundedness in empirical product formula.
-/

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Body OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X : Type} [Finite X]

theorem slide_view (L : PriceModel) (V : View Plane X)
    (f g : Plane → Plane) (t : ℝ) :
    Slide t (view L (V.map f)) (view L (V.map g))
      (view L (V.map (fun x => (1-t) • f x + t • g x))) := by
  let := V.finite_supp.fintype
  have dec : V = .join (fun a : V.supp => .copy a.val (fun x => V.encode x a)) := by
    ext a x y
    rw [View.rel_join]
    constructor
    · rintro h ⟨b,_⟩ he
      change a = b at he
      subst b
      exact (V.rel_layout_encode _ _ _).mpr h
    · intro h
      by_cases ha : a ∈ V.supp
      · exact (V.rel_layout_encode _ _ _).mp (h ⟨a,ha⟩ rfl)
      · exact V.rel_of_notMem ha x y
  rw [dec]
  simp only [View.map_join, view_join, View.map_copy]
  exact slide_sum _ fun _ _ => slide_tap ..

variable {A B ν : Type} [Field A] [Field B] [Finite ν] [Costs] [Nonempty X]
variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem Trial.view_le_price :
    (view p.lab T.tap).cost T.env ≤ T.price a p w :=
  Costs.cost_mono _ (sep_view (fun _ _ => T.sep _ _)) (T.body_sep ..) (Body.le_add ..)

theorem Trial.mirror :
    - (T.scale (-1)).price a p w ≤ T.price a p w := by
  have sl := slide_view p.lab T.tap id ((-1:ℝ) • ·) (1/2)
  have mid : T.tap.map (fun _ => (0 : Plane)) = .copy 0 id := by
    ext z x y
    rw [View.rel_map, View.rel_copy]
    exact ⟨fun h hz => T.sep _ _ (fun c => h c hz.symm),
      fun h c hz => by rw [show x = y from h hz.symm]⟩
  rw [View.map_id, show (fun z : Plane => ((1:ℝ)-1/2) • id z + (1/2:ℝ) • ((-1:ℝ) • z)) =
    fun _ => 0 from funext fun _ => by norm_num, mid] at sl
  change Slide _ _ (view _ (T.scale (-1)).tap) (Body.tap _ _ _) at sl
  have h := Costs.cost_slide T.env sl (by constructor <;> norm_num)
    (sep_view (fun _ _ => T.sep _ _))
    (sep_view (fun _ _ => (T.scale (-1)).sep _ _)) (sep_tap _)
  rw [Costs.cost_tap_zero] at h
  refine (neg_le_neg ((T.scale (-1)).view_le_price a p w)).trans
    (le_trans ?_ (T.view_le_price a p w))
  rw [show (T.scale (-1)).env = T.env from rfl]
  linarith only [h]

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Dominance
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Stages of the trials

Dominance, homogeneity and convergence in mean.
-/

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Filter Topology

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
    {i : K →+* A} [Finite ν] [Finite X] (T : Trial A ν X)

variable [Costs] [Nonempty X]

theorem Trial.tendsto_stage (a : Arena A B) {R : Rows X} (hR : T.env = R.env)
    (p : PriceAt B) (w : ν → ℝ) :
    Tendsto (fun r => T.stage a R r p w) atTop (𝓝 (T.price a p w)) := by
  rw [price, hR]
  exact Costs.tendsto_cost R (T.body_sep ..)

theorem Dominates.price_le {a b : Arena A B} {p q : PriceAt B} (h : Dominates a p b q)
    (hp : Good a p) (hq : Good b q) (w : ν → ℝ) :
    T.price b q w ≤ T.price a p w := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine le_of_tendsto_of_tendsto' (T.tendsto_stage _ hR.symm ..)
    (T.tendsto_stage _ hR.symm ..) fun r => ?_
  rw [Trial.stage, Trial.stage, T.tape_ord, T.tape_ord]
  exact sub_le_sub_right (h.poly_le hp hq _ (T.tape_ne R r) (T.tape_int R r) _) _

namespace Core
variable {S : System i} (hs : Core S)
include hs

theorem cold_hom (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w := by
  have hd : Dominates S.arena S.cold (S.arena.scale g) (S.cold.scale hg) := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).le
  have hd' : Dominates (S.arena.scale g) (S.cold.scale hg) S.arena S.cold := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).ge
  unfold System.coldPrice
  rw [le_antisymm (hd'.price_le T (hs.cold_good.scale hg) hs.cold_good w)
    (hd.price_le T hs.cold_good (hs.cold_good.scale hg) w)]
  rw [Trial.price_scale, mul_inv_cancel_left₀ hg.ne']

theorem price_le (w : ν → ℝ) {v t} (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  Dominates.price_le T (hs.dom s) hs.cold_good (hs.good s) w

theorem bounded_price : Bounded S (T.price S.arena) := fun _ _ w =>
  Mean.Bdd.of_interval (fun s =>
    (neg_le_neg (hs.price_le (T.scale (-1)) w s)).trans (T.mirror ..)) (hs.price_le T w)

omit [Nonempty X] in
theorem bounded_stage (R : Rows X) (r : ℝ) : Bounded S (T.stage S.arena R r) := by
  intro v t w
  simp only [Trial.stage, T.tape_ord]
  exact (hs.bdd_real _ _ _ _).sub (.const _)

theorem tendsto_stage {R : Rows X} (hR : T.env = R.env) (w : ν → ℝ) (v t) :
    Tendsto (fun r => S.mean v t (fun s => T.stage S.arena R r (S.lab s) w))
      atTop (𝓝 (S.mean v t (fun s => T.price S.arena (S.lab s) w))) := by
  obtain ⟨_,_,hr,hc⟩ := hs.regular v t
  refine hr _ ?_ ?_ _ (hs.bounded_price T v t w) (fun _ => T.tendsto_stage _ hR _ _)
  · intro r
    simp only [Trial.stage, T.tape_ord]
    exact (hc _ _).sub continuous_const
  · exact fun _ _ h _ => Costs.stage_antitone R (T.body_sep ..) h

end Core
end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Existence
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : System i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
variable [Costs] (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J]
  {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs

private theorem pf_stage (R : Rows X) {ε : ℝ} (hε : 0 < ε)
    (h : T.Arch i d.radius M sign) :
    ∀ᶠ r in atTop,
      PolynomialFormula S d (fun σ => (1+ε) * M σ + T.dim) (T.stage S.arena R r)
        (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
    (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) (h.batch R r hε htyp))
    (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
  intro p _ w
  simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
  apply (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans
  exact le_of_eq (by ring)

private theorem empirical_pf (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  refine pf_eps (fun ε σ => (1+ε) * M σ + T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  exact pf_limit atTop _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (pf_stage hs R hε h)
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem torus_bound (P : MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c, fun σ z hz => ?_⟩
  rw [expand le_rfl]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
private theorem uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  choose B hB using fun t : X × T.gears.idx => torus_bound (T.gears.coeff t.1 t.2)
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  refine ⟨c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))

variable [Costs]

private theorem bound [Finite ν] (hs : Core S) (T : Trial A ν X) (v : FinPlace K) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := uniform i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold System.loss
  simpa [PolynomialFormula, d, System.coldPrice] using empirical_pf hs hc

private theorem valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact bound hs T v
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact empirical_pf (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

end

theorem existence_q852_oai [Costs] : Existence := by
  intro K A _ _ _ _ _ _ i
  obtain ⟨S,hs⟩ := exists_core i
  exact ⟨S, valid hs⟩

end OAI.NumberTheory.Beal.Gauss
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Gauss.existence_q852_oai := @OAI.NumberTheory.Beal.Gauss.existence_q852_oai
