-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:41:05.816169+00:00
-- url     : https://prove2.me/submissions/5cc8da6d-7306-4083-8b52-23e05f04c83f

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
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
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004
import Theorems.hex_5e.hex_8c.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_mono
import Theorems.hex_aa.hex_61.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_refl

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section

attribute [local instance] primes_fact

section
variable (p : Option Nat.Primes)

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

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

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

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

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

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

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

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
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Degree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

section

variable {α β γ : Type*} {x : ι → α}

lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _

lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn

lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _

end

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl

lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h

lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]

lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]

lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm

lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm

lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)

lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral

variable [Algebra.IsAlgebraic ℚ K]

lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)

lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _

lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom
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

namespace FinPlace

variable (v : FinPlace K)

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

end

/-! ## Mean logs -/

variable [CharZero K]

/-! ## Local bounds and denominators -/

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')

lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h

lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()

lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a

lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Lcm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

namespace denom

variable {m k n l : ℕ}

theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _

@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'

theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]

theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]

theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h

theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')

/-- Rank bound by number of possibly nonzero columns. -/
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)

theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩

/-- Correct the right matrix by low rank. -/
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩

theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}

theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])

/-- Product rule using size bounds on the left matrices only. -/
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)

/-- Product rule for precisions expressed as a common number of nats
relative to neither matrix itself but chosen upper size bounds. -/
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Chain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composable chains of rectangular matrices, first acts first

`msteps A n` is `A (n-1) * ... * A 0`; the intermediate dimensions may vary.
See `Near.msteps` for approximation given size and precision budgets.

For the useful special case of square matrices we also give versions
for the product of a mapped list (first acts last).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_KroneckerRank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

namespace LowRank

variable [Field K]

theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg

end LowRank

namespace Near

variable [NormedField K]

theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩

theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)

end Near
end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_AffRep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine representation with probes

Interface used on both sides of the logarithm argument: the mobile system works for
any representation of this type; the application uses a particular one containing
all multinomial coordinates in a box of bounded degree.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

namespace AffRep

variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]

lemma map_mat_apply (f : R →+* S) (c : Rˣ) (a : I → R) (b b' : B) :
    f (A.mat c a b b') =
      A.mat (Units.map f.toMonoidHom c) (fun i => f (a i)) b b' :=
  congrFun (congrFun (A.map_mat f c a) b) b'

lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl

lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)

variable {p K}

lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)

variable [CompleteSpace K]

lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)

lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]

omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx

lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))

lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)

end LogTheory

variable {p}

lemma hasSum_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (exp x) :=
  LogTheory.hasSum_exp hx

end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

/-! ## Norm bounds for evaluation. -/

variable {σ τ R S : Type*}

section Weighted

variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}

/-- Evaluation is bounded by the ℓ¹ seminorm at any polyradius bounding images of variables.
Does not require the given seminorms to be normalized. -/
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)

lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)

lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)

end Weighted

variable [SeminormedCommRing R] [SeminormedCommRing S]

variable {B : ℝ}

lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p

lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

theorem tateChar_intCast (n : ℕ) (a : ℤ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_zsmul_eq_zpow a 1

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_TorusData
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Period, finite-level Galois and splitting data

The period matrix is in the direction from the Betti to de Rham vectors.
Under a finite-place embedding compatible with small p-adic logarithms, we compare
with the split data in which the torus points are all 1.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Matrix

variable {K : IntermediateField ℚ ℂ} {I B : Type}

namespace AffRep

variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)

theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Fourier
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Fourier averaging

We need a scalar tool to replace large-disk holomorphic entries by
period-one waves. Roughly, one may average shifts by `L` consecutive
integers, with holomorphic weights summing to one, and replace the
result with an exponentially precise period-one Fourier approximation
of bandwidth proportional to log precision divided by `L`. See
`averaging`.

The average acts as a periodizer with a cutoff. At scale `L`, expand
in powers of `exp(2 π i z) - 1` (by iterated divided differences),
with remainder bounded by that variable to the corresponding power
times a geometric factor. The cutoff uses high powers of a fixed
Fejér kernel to offset this. Add a second, finer mesh of nearby
shifts in the cutoff to ensure the exact sum-to-one identity. By
working with finite sums throughout, we avoid contour integrals or
infinite series estimates.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier

open Complex Finset

theorem freq_add (k j : ℤ) (z : ℂ) :
    freq (k+j) z = freq k z * freq j z := by
  simp [freq, mul_add, add_mul, exp_add]

theorem freq_nat (k : ℕ) (z : ℂ) :
    freq k z = freq 1 z ^ k := by
  simp [freq, ← exp_nat_mul]; congr 1; ring

namespace Trig

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem differentiable (hf : Trig n f) : Differentiable ℂ f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  unfold freq
  fun_prop

theorem eq_const (hf : Trig 0 f) (z : ℂ) : f z = f 0 := by
  rcases hf with ⟨c,hc⟩
  simp [hc, band]

theorem zero : Trig n (fun _ => 0) := ⟨fun _ => 0, by simp⟩

theorem atom (c : ℂ) {k : ℤ} (hk : k ∈ band n) :
    Trig n (fun z => c * freq k z) :=
  ⟨fun i => if i = k then c else 0, by simp [ite_mul, hk]⟩

theorem const (c : ℂ) : Trig n (fun _ => c) := by
  simpa using atom (n := n) c (k := 0) (by simp [band])

theorem add (hf : Trig n f) (hg : Trig n g) : Trig n (fun z => f z + g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  exact ⟨fun k => c k + d k, by simp [hc, hd, add_mul, sum_add_distrib]⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → ℂ → ℂ} (hx : ∀ i ∈ s, Trig n (x i)) :
    Trig n (fun z => ∑ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact add (hx i (mem_insert_self ..)) (ih (fun _ hj => hx _ (mem_insert_of_mem hj)))

theorem const_mul (hf : Trig n f) (b : ℂ) : Trig n (fun z => b * f z) := by
  rcases hf with ⟨c,hc⟩
  exact ⟨fun k => b * c k, by simp [hc, mul_sum, mul_assoc]⟩

theorem mul (hf : Trig n f) (hg : Trig m g) : Trig (n+m) (fun z => f z * g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  simp only [hc, hd, sum_mul]
  simp only [mul_sum]
  refine sum fun i hi => sum fun j hj => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j), ← freq_add]
  refine atom _ ?_
  rw [mem_Icc] at hi hj ⊢
  omega

theorem pow (hf : Trig n f) (k : ℕ) : Trig (n*k) (fun z => f z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf

theorem shift (hf : Trig n f) (w : ℂ) : Trig n (fun z => f (z+w)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k * freq k w, fun z => ?_⟩
  dsimp only
  rw [add_comm, hc]
  simp [freq, mul_add, exp_add, mul_assoc]

theorem neg (hf : Trig n f) : Trig n (fun z => f (-z)) := by
  rcases hf with ⟨c,hc⟩
  have h (k : ℤ) (z : ℂ) : freq k (-z) = freq (-k) z := by simp [freq]
  simp only [hc, h]
  refine sum fun i hi => atom _ ?_
  rw [mem_Icc] at hi ⊢
  omega

end Trig

/-! ### Frequency division -/

theorem freq_one_eq_one (z : ℂ) :
    freq 1 z = 1 ↔ ∃ k : ℤ, z = k := by
  simp only [freq, Int.cast_one, mul_one, exp_eq_one_iff]
  change (∃ k : ℤ, tatePeriod * z = k * tatePeriod) ↔ _
  simp_rw [mul_comm _ tatePeriod, mul_right_inj' tatePeriod_ne_zero]

theorem Trig.divide {f : ℂ → ℂ} {n L : ℕ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (fun z => ∑ i ∈ range L, f ((z+i)/L)) := by
  rcases hf with ⟨c,hc⟩
  have he (k : ℤ) (z : ℂ) (i : ℕ) :
      freq k ((z+i)/L) = freq k (z/L) * freq 1 (k/L) ^ i := by
    simp only [freq, ← exp_nat_mul, ← exp_add, Int.cast_one]
    congr 1; ring
  simp only [hc, he, ← mul_assoc]
  simp_rw [sum_comm (s := range L), ← mul_sum]
  refine Trig.sum fun k hk => ?_
  by_cases h : freq 1 (k/L) = 1
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    obtain ⟨j,hj⟩ := (freq_one_eq_one _).mp h
    have hz (z : ℂ) : c k * freq k (z/L) * L = (L * c k) * freq j z := by
      unfold freq; rw [← hj, show tatePeriod * k * (z/L) = tatePeriod * (k/L) * z by ring]
      ring
    simp only [hz]
    apply Trig.atom
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hj' : k = j * (L : ℤ) := by exact_mod_cast (div_eq_iff hL').mp hj
    rw [mem_Icc] at hk ⊢
    have hk' : k.natAbs ≤ n := by omega
    have : j.natAbs ≤ n/L :=
      (Nat.le_div_iff_mul_le hL).mpr (by simpa [hj', Int.natAbs_mul] using hk')
    omega
  · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have he' : freq 1 (k/L) ^ L = 1 := by
      rw [freq, ← exp_nat_mul, show (L:ℂ) * _ = k * tatePeriod by push_cast; field_simp,
        exp_int_mul, exp_tatePeriod, one_zpow]
    simp only [geom_sum_eq h, he', sub_self, zero_div, mul_zero]
    exact Trig.zero

/-! ### Local approximation by waves -/

open Metric

theorem center : 0 ∈ disk := by norm_num [disk]

theorem gapTrig : Trig 1 gap := by
  have h := Trig.atom (n := 1) 1 (k := 1) (by decide)
  unfold gap
  simpa [sub_eq_add_neg] using h.add (Trig.const (-1))

theorem gap_ne {z : ℂ} (hz : z ∈ disk) (h : z ≠ 0) : gap z ≠ 0 := by
  intro he
  obtain ⟨k,rfl⟩ := (freq_one_eq_one z).mp (sub_eq_zero.mp he)
  have hh : |k| < 1 := by
    simp [disk, Complex.norm_intCast] at hz
    exact_mod_cast hz.trans_lt (by norm_num : (3:ℝ)/4 < 1)
  rw [abs_lt] at hh
  exact h (by rw [show k = 0 by omega, Int.cast_zero])

theorem divideDiff_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    divideDiff f z = (f z - f 0) / gap z := by
  simp [divideDiff, dslope_of_ne _ hz, slope, mul_div_mul_left _ _ (inv_ne_zero hz)]

theorem divideDiff_spec (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ disk) :
    divideDiff f z * gap z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [divideDiff_eq _ h, div_mul_cancel₀ _ (gap_ne hz h)]

theorem divideDiff_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (divideDiff f) disk := by
  have h0 : disk ∈ nhds 0 := closedBall_mem_nhds _ (by norm_num)
  refine ((differentiableOn_dslope h0).mpr hf).div
    ((differentiableOn_dslope h0).mpr gapTrig.differentiable.differentiableOn) ?_
  intro z hz
  by_cases h : z = 0
  · rw [h, dslope_same]
    unfold gap freq
    have hd : HasDerivAt (fun z => exp (tatePeriod*z)) tatePeriod 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul tatePeriod).cexp
    simp [hd.deriv]
  · simp [dslope_of_ne _ h, slope, h, gap_ne hz h]

theorem Bounded.nonneg {B : ℝ} {f : ℂ → ℂ} (h : Bounded B f) : 0 ≤ B :=
  (norm_nonneg _).trans (h.le 0 center)

theorem divideDiff_bound :
    ∃ C > (0 : ℝ), ∀ B f, Bounded B f → Bounded (B*C) (divideDiff f) := by
  have hr : (3:ℝ)/4 ≠ 0 := by norm_num
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) (3/4)).exists_bound_of_continuousOn
    (gapTrig.differentiable.continuous.continuousOn.inv₀ (fun z hz =>
      gap_ne (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr)))
  refine ⟨2 * max C 1, by positivity, fun B f h => ⟨divideDiff_diff h.diff, fun z hz => ?_⟩⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((divideDiff_diff h.diff).diffContOnCl_ball Set.Subset.rfl) ?_
    (by rwa [closure_ball _ hr])
  rw [frontier_ball _ hr]
  intro x hx
  rw [divideDiff_eq _ (ne_of_mem_sphere hx hr), div_eq_mul_inv, norm_mul]
  have hss := (norm_sub_le _ _).trans
    (add_le_add (h.le _ (sphere_subset_closedBall hx)) (h.le _ center))
  exact (mul_le_mul hss ((hC x hx).trans (le_max_left _ 1)) (norm_nonneg _)
    (add_nonneg h.nonneg h.nonneg)).trans_eq (by ring)

theorem local_approx :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) B f, Bounded B f →
    ∃ p, Trig n p ∧ ∀ z ∈ disk, ‖f z - p z‖ ≤ B * (C * ‖gap z‖)^n := by
  obtain ⟨C,hC,h⟩ := divideDiff_bound
  refine ⟨C,hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro B f hf
    exact ⟨_, Trig.zero, by simpa using hf.le⟩
  | succ n ih =>
    intro B f hf
    obtain ⟨p,hp,hz⟩ := ih _ _ (h _ _ hf)
    refine ⟨_, (Trig.const (f 0)).add (hp.mul gapTrig), fun z hz' => ?_⟩
    rw [← sub_sub, ← divideDiff_spec _ hz', ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hz z hz') (norm_nonneg _)).trans_eq (by ring)

/-! ### Fixed cutoff -/

open scoped ComplexConjugate ComplexOrder

theorem fejer_trig (m : ℕ) : Trig (m+m) (fejer m) := by
  have hd : Trig m (dirichlet m) := by
    unfold dirichlet
    simp only [mul_sum]
    refine Trig.sum fun i hi => Trig.atom _ ?_
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  exact hd.mul hd.neg

theorem fejer_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejer m x := by
  have he : dirichlet m (-x) = conj (dirichlet m x) := by
    simp [dirichlet, freq, ← exp_conj, tatePeriod, map_ofNat]
  rw [fejer, he, mul_conj]
  exact_mod_cast normSq_nonneg _

theorem fejer_one {m : ℕ} (hm : 0 < m) : fejer m 0 = 1 := by
  have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [fejer, dirichlet, freq, this]

theorem norm_freq (k : ℤ) (x : ℝ) : ‖freq k x‖ = 1 := by
  simp [freq, norm_exp, tatePeriod]

theorem norm_dirichlet {m : ℕ} (hm : 0 < m) (x : ℝ) : ‖dirichlet m x‖ ≤ 1 := by
  rw [dirichlet, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le ..).trans_eq (by simp [norm_freq])

theorem fejer_le {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖gap x‖ * ‖fejer m x‖ ≤ 2 / m := by
  rw [fejer, norm_mul, ← ofReal_neg, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (norm_dirichlet hm _)).trans ?_
  rw [← norm_mul, dirichlet, mul_left_comm, gap]
  simp only [freq_nat]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_geom_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans_eq (by simp [norm_freq] <;> norm_num)) (by positivity)

theorem cutoff {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ), 0 < m ∧ ∃ δ > (0 : ℝ),
    ∀ (x : ℝ), |x| ≤ 1/2 → ∀ (z t : ℂ), ‖z-x‖ ≤ δ → ‖t‖ ≤ δ →
      z ∈ disk ∧ C * ‖gap z‖ * ‖fejer m (z+t)‖ ≤ 1/4 := by
  obtain ⟨m,hm'⟩ := exists_nat_gt (8*C)
  have hmp : (0:ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hmp
  let K := (fun x : ℝ => ((x:ℂ), (0:ℂ))) '' Set.Icc (-(1/2)) (1/2)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {p : ℂ × ℂ | ‖p.1‖ < 3/4} ∩ {p | C * ‖gap p.1‖ * ‖fejer m (p.1+p.2)‖ < 1/4}
  have hU : IsOpen U := by
    have := gapTrig.differentiable.continuous
    have := (fejer_trig m).differentiable.continuous
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  have hs : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      add_zero, mul_assoc]
    refine ⟨(abs_le.mpr hx).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_left (fejer_le hm x) hC.le).trans_lt ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hmp]; linarith
  obtain ⟨δ,hδ,hu⟩ := hK.exists_cthickening_subset_open hU hs
  refine ⟨m,hm,δ,hδ,fun x hx z t hz ht => ?_⟩
  have hxt : ((x:ℂ),(0:ℂ)) ∈ K := ⟨x, abs_le.mp hx, rfl⟩
  obtain ⟨h,h'⟩ := hu (mem_cthickening_of_dist_le (z,t) _ _ _ hxt
    (by simpa [Prod.dist_eq, dist_eq_norm] using And.intro hz ht))
  exact ⟨mem_closedBall_zero_iff.mpr h.le, h'.le⟩

/-! ### Centered shifts -/

theorem two_offset {L i : ℕ} (hi : i ∈ range L) :
    2 * |offset L i| ≤ L := by
  rw [mem_range] at hi
  unfold offset
  cases abs_cases ((i:ℤ) - (L/2:ℕ)) <;> omega

theorem offset_le {L i : ℕ} (hi : i ∈ range L) : |offset L i| ≤ L := by
  have := two_offset hi
  omega

theorem Trig.periodize {L n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (periodize L f) := by
  unfold Fourier.periodize point offset
  simp only [Int.cast_sub, Int.cast_natCast]
  simp only [sub_eq_add_neg]
  have hr (a b c : ℂ) : a + (b + -c) = a + -c + b := by abel
  simp_rw [hr]
  exact (hf.divide hL).shift _

theorem Trig.mesh {n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (L Q : ℕ) :
    Trig n (mesh L Q f) :=
  Trig.sum fun _ _ => hf.shift _

theorem const_total {L Q n : ℕ} {f : ℂ → ℂ} (hf : Trig n f)
    (hL : 0 < L) (hQ : n / L < Q) (z : ℂ) :
    periodize L (mesh L Q f) z = periodize L (mesh L Q f) 0 := by
  have hQ' : 0 < Q := Nat.zero_le _ |>.trans_lt hQ
  have h := (hf.periodize hL).divide hQ'
  rw [Nat.div_eq_of_lt hQ] at h
  have he (x : ℂ) :
      periodize L (mesh L Q f) x =
      ∑ j ∈ range Q, periodize L f ((x * Q + j)/Q) := by
    unfold periodize mesh point
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hQ'' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ'.ne'
    rw [add_div (x * Q), mul_div_cancel_right₀ _ hQ'']
    ring_nf
  rw [he z, he 0, zero_mul]
  exact h.eq_const (z * Q)

theorem one_le_total {L Q : ℕ} {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ f x) (h1 : f 0 = 1) (hL : 0 < L) (hQ : 0 < Q) :
    1 ≤ ‖periodize L (mesh L Q f) 0‖ := by
  suffices h : (1:ℂ) ≤ periodize L (mesh L Q f) 0 by
    exact h.1.trans (re_le_norm _)
  unfold periodize mesh
  have h(i j : ℕ) : 0 ≤ f (point L i 0 + j/Q/L) := by
    simpa [point] using hf ((offset L i) / L + j/Q/L)
  refine le_trans ?_ (single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (mem_range.mpr (show L/2 < L by omega)))
  refine le_trans ?_ (single_le_sum (fun j _ => h _ j) (mem_range.mpr hQ))
  simp [point, offset, h1]

theorem exists_window (C : ℝ) (hC : 0 < C) :
    ∃ d L₀ : ℕ, ∀ (L n : ℕ), L₀ ≤ L →
    ∃ w, Window L n (d*n) C (((d*n/L+1 : ℕ) : ℝ) * (1/4)^n) w := by
  obtain ⟨m,hm,δ,hδ,h⟩ := cutoff hC
  obtain ⟨L₀,h₀⟩ := exists_nat_gt (2/δ)
  let d := m+m
  refine ⟨d,L₀,fun L n hL => ?_⟩
  have hL' : (0:ℝ) < L := lt_trans (by positivity) (h₀.trans_le (by exact_mod_cast hL))
  have hL'' : 0 < L := by exact_mod_cast hL'
  have hsmall : (2:ℝ)/L ≤ δ := by
    rw [div_le_iff₀ hL', mul_comm, ← div_le_iff₀ hδ]
    exact h₀.le.trans (by exact_mod_cast hL)
  let f (x : ℂ) := fejer m x ^ n
  let Q := d*n/L+1
  let S := periodize L (mesh L Q f) 0
  have hQ : 0 < Q := Nat.succ_pos _
  have hS : 1 ≤ ‖S‖ :=
    one_le_total (fun x => pow_nonneg (fejer_nonneg _ x) _) (by simp [f, fejer_one hm]) hL'' hQ
  have hS' : S ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf : Trig (d*n) f := (fejer_trig _).pow _
  refine ⟨_, (hf.mesh L Q).const_mul S⁻¹, ?_, ?_⟩
  · intro z
    unfold periodize
    simp only [← mul_sum]
    change S⁻¹ * periodize L (mesh L Q f) z = 1
    rw [const_total hf hL'' (Nat.lt_succ_self _)]
    exact inv_mul_cancel₀ hS'
  intro z hz i hi
  let y := point L i z
  let x : ℝ := offset L i / L
  have hx : |x| ≤ 1/2 := by
    rw [show x = _ from rfl, abs_div, abs_of_pos hL', div_le_div_iff₀ hL' (by norm_num),
      one_mul, mul_comm]
    exact_mod_cast two_offset hi
  have hy : ‖y - x‖ ≤ δ := by
    unfold y point x
    push_cast
    rw [add_div, add_sub_cancel_right, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hz hL'.le).trans hsmall
  refine ⟨(h x hx y 0 hy (by simpa using hδ.le)).1, ?_⟩
  change ‖S⁻¹ * mesh L Q f y‖ * (C * ‖gap y‖)^n ≤ (Q:ℝ) * (1/4)^n
  rw [norm_mul, norm_inv, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hS)).trans ?_
  unfold mesh
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((1/4)^n) ?_).trans_eq (by simp)
  intro j hj
  unfold f
  rw [norm_pow, ← mul_pow, mul_comm]
  refine pow_le_pow_left₀ (by positivity) (h x hx y _ hy ?_).2 _
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ?_ hL'.le).trans hsmall
  have : (j:ℝ) < Q := by exact_mod_cast mem_range.mp hj
  rw [div_le_iff₀ (by positivity)]; linarith

/-! ### Averaging theorem -/

open Filter

theorem average_eq {L : ℕ} (hL : 0 < L) (w f : ℂ → ℂ) :
    average L (fun i z => w (point L i z)) f =
      periodize L (fun x => w x * f (x * L)) := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext z
  simp [average, periodize, point, h]

theorem decay (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, L ≤ n →
      (L:ℝ) * (((d*n/L+1:ℕ) : ℝ) * (1/4)^n) ≤ Real.exp (-(n:ℝ)/2) := by
  have he : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (r := (1/4)*Real.exp (1/2))
    (by positivity) (by linarith)).const_mul ((d+1:ℕ):ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro L hL
  have : L * (d*n/L+1) ≤ (d+1)*n := by
    rw [mul_add, mul_one, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hL
  rw [show -(n:ℝ)/2 = -(n*(1/2)) by ring, Real.exp_neg, Real.exp_nat_mul,
      ← one_div, le_div_iff₀ (by positivity),
      ← mul_assoc (L:ℝ), mul_assoc, ← mul_pow]
  rw [← mul_assoc] at hn
  refine le_trans ?_ hn.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- For precision parameter `n ≥ L`, average over `L` shifts with
periodic approximation error `exp(-n/2)` (relative to the norm on
the large disk), bandwidth `O(n/L)`. -/
theorem averaging :
    ∃ d L₀ : ℕ, ∀ L n : ℕ, L₀ ≤ L → L ≤ n →
    Nonempty (Averager L (d*n/L) (Real.exp (-(n:ℝ)/2))) := by
  obtain ⟨C,hC,hp⟩ := local_approx
  obtain ⟨d,L₀,hw⟩ := exists_window C hC
  obtain ⟨N,hN⟩ := eventually_atTop.1 (decay d)
  refine ⟨d+1,max (max N L₀) 1, fun L n hL hn => ?_⟩
  obtain ⟨w,h⟩ := hw L n (by omega)
  refine ⟨⟨fun i z => w (point L i z), ?_, h.total, ?_⟩⟩
  · exact fun i => h.trig.differentiable.comp (by unfold point; fun_prop)
  intro B f hf hb
  have hb' : Bounded B (fun x => f (x * L)) := by
    refine ⟨by fun_prop, fun x hx => hb _ ?_⟩
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity)
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
  obtain ⟨p,hp',he⟩ := hp n _ _ hb'
  have hl : 0 < L := by omega
  rw [add_mul, one_mul]
  refine ⟨_, (h.trig.mul hp').periodize hl, fun z hz => ?_⟩
  rw [average_eq hl]
  unfold periodize
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN n (by omega) L hn) hb'.nonneg)
  rw [mul_left_comm B]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (by rw [card_range])
  intro i hi
  rw [← mul_sub, norm_mul]
  obtain ⟨hx, hw'⟩ := h.bound z hz i hi
  refine (mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)).trans ?_
  rw [mul_left_comm _ B]
  exact mul_le_mul_of_nonneg_left hw' hb'.nonneg

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Binom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral control of binomial jets

For rational `a` with denominator `n`, ordinary `choose a j` has denominator dividing
`n^(2j)`, via Vandermonde. A Taylor coefficient of degree `h` introduces additionally
only `Arith.denom j h`, the product of the first `h` lcm layers. This is crucial
for heights in the torus logarithm moves: we cannot afford either factorial costs
or the `h`th power of an lcm.
-/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open OAI.NumberTheory.Transcendence.Arith Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

variable {R : Type*} [CommRing R]

namespace Cleared

variable {S : Subring R} {n m : ℕ} {x y : R}

theorem of_mem (h : x ∈ S) : Cleared S n x := S.mul_mem (natCast_mem _ _) h

theorem one_iff : Cleared S 1 x ↔ x ∈ S := by simp [Cleared]

theorem zero : Cleared S n 0 := of_mem (S.zero_mem)

theorem mono (h : Cleared S n x) (e : n ∣ m) : Cleared S m x := by
  obtain ⟨d,rfl⟩ := e
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul, mul_assoc]
  exact S.mul_mem (natCast_mem _ _) h

theorem mul (hx : Cleared S n x) (hy : Cleared S m y) : Cleared S (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact S.mul_mem hx hy

theorem mul_mem (hx : Cleared S n x) (hy : y ∈ S) : Cleared S n (x*y) := by
  simpa using hx.mul (one_iff.mpr hy)

theorem add (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x+y) := by
  unfold Cleared; rw [mul_add]; exact S.add_mem hx hy

theorem sub (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x-y) := by
  unfold Cleared; rw [mul_sub]; exact S.sub_mem hx hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Cleared S n (f i)) :
    Cleared S n (∑ i ∈ s, f i) := by
  unfold Cleared; rw [mul_sum]; exact S.sum_mem h

theorem absorb (h : Cleared S n (m * x)) : Cleared S (n*m) x := by
  unfold Cleared; rw [Nat.cast_mul, mul_assoc]; exact h

theorem mem_bot (h : Cleared (⊥ : Subring R) n x) : ∃ z : ℤ, n * x = z := by
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp h
  exact ⟨z,hz.symm⟩

end Cleared

theorem choose_intCast_mem [BinomialRing R] (S : Subring R) (c : ℤ) (j : ℕ) :
    Ring.choose (c : R) j ∈ S := by
  change Ring.choose (Int.castRingHom R c) j ∈ S
  rw [← Ring.map_choose]
  exact intCast_mem S _

theorem choose_cleared' [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j-1)) (Ring.choose a j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
  cases j with
  | zero =>
    rw [Ring.choose_zero_right]
    exact .of_mem (S.one_mem)
  | succ j =>
    have add (k : ℕ) : Cleared S (n ^ (2*j))
        (Ring.choose (a * k) (j+1) - k * Ring.choose a (j+1)) := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, Ring.choose_zero_succ, zero_mul, sub_zero]
        exact .zero
      | succ k hk =>
        rw [Nat.cast_succ, mul_add, mul_one, Ring.add_choose_eq _ (.all ..),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ, sum_range_succ']
        simp only [Nat.sub_self, tsub_zero, Ring.choose_zero_right, one_mul, mul_one]
        rw [add_mul, one_mul, add_right_comm _ (Ring.choose a (j+1)), add_sub_add_right_eq_sub,
          add_sub_assoc]
        refine Cleared.add (.sum fun i hi => ?_) hk
        rw [mem_range] at hi
        exact ((ih _ (by omega) (ha.mul_mem (natCast_mem _ _))).mul
          (ih _ (by omega) ha)).mono (by rw [← pow_add]; apply pow_dvd_pow; omega)
    obtain ⟨z,hz⟩ := ha.mem_bot
    specialize add n
    rw [mul_comm a, hz] at add
    have h := (Cleared.of_mem (choose_intCast_mem S z (j+1))).sub add
    rw [sub_sub_cancel] at h
    rw [show 2*(j+1)-1=2*j+1 by omega, pow_succ]
    exact h.absorb

theorem choose_cleared [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j)) (Ring.choose a j) :=
  (choose_cleared' S ha j).mono (pow_dvd_pow _ (by omega))

theorem denom_succ_dvd (m k : ℕ) :
    denom m k * (m+1) ∣ denom (m+1) (k+1) := by
  have hz : m+1 ≠ 0 := Nat.succ_ne_zero m
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (denom.ne_zero _ _) hz) (denom.ne_zero _ _)).mp fun p hp => ?_
  have hcnt : ∑ b ∈ range (m+1), (if p^(b+1) ∣ m+1 then 1 else 0) = (m+1).factorization p := by
    have : {b ∈ range (m+1) | p^(b+1) ∣ m+1} = range ((m+1).factorization p) := by
      ext
      rw [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hz, mem_range]
      have := Nat.factorization_lt p hz
      omega
    rw [sum_boole, this, card_range, Nat.cast_id]
  rw [Nat.factorization_mul (denom.ne_zero _ _) hz, Finsupp.add_apply,
    denom.factorization _ (Nat.le_succ m) hp, denom.factorization _ le_rfl hp,
    ← hcnt, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Nat.succ_div]
  split <;> omega

theorem succ_mul_choose [BinomialRing R] (r : R) (j : ℕ) :
    ((j+1:ℕ) : R) * Ring.choose r (j+1) = Ring.choose r j * (r-j) := by
  simpa using Ring.choose_smul_choose r (Nat.le_succ j)

theorem coeff_choose_sub_one [BinomialRing R] [BinomialRing R[X]] {S : Subring R} {b : R}
    (hb : b ∈ S) (j h : ℕ) :
    Cleared S (denom j h) ((Ring.choose (X * C b - 1) j).coeff h) := by
  induction j generalizing h with
  | zero =>
    rw [Ring.choose_zero_right, coeff_one]
    split
    · exact .of_mem S.one_mem
    · exact .zero
  | succ j ih =>
    set p := X * C b - 1
    have heq : (↑(j+1:ℕ) : R[X]) * (Ring.choose p (j+1) + Ring.choose p j) =
        Ring.choose p j * X * C b := by
      rw [mul_add, succ_mul_choose, Nat.cast_add, Nat.cast_one]
      unfold p
      ring
    rw [← map_natCast (C (R := R))] at heq
    replace heq := congrArg (fun q => Polynomial.coeff q h) heq
    rw [coeff_C_mul, coeff_add, coeff_mul_C] at heq
    suffices cur : Cleared S (denom (j+1) h)
        ((Ring.choose p (j+1)).coeff h + (Ring.choose p j).coeff h) by
      have := cur.sub ((ih h).mono (denom.dvd_mono (by omega) le_rfl))
      rwa [add_sub_cancel_right] at this
    cases h with
    | zero =>
      rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_add,
        add_comm _ (Ring.choose p j), ← Ring.choose_succ_succ, Ring.map_choose]
      have : constantCoeff (p + 1) = 0 := by simp [p]
      rw [this, Ring.choose_zero_succ]
      exact .zero
    | succ h =>
      refine Cleared.mono (Cleared.absorb ?_) (denom_succ_dvd j h)
      rw [heq, coeff_mul_X]
      exact (ih h).mul_mem hb

theorem coeff_choose_cleared [BinomialRing R] [BinomialRing R[X]]
    {S : Subring R} {a b : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (j h : ℕ) :
    Cleared S (n^(2*j) * denom j h) ((Ring.choose (C a + X * C b) j).coeff h) := by
  rw [show C a + X * C b = C (a+1) + (X * C b - 1) by rw [map_add, map_one]; ring,
    Ring.add_choose_eq _ (.all ..), finsetSum_coeff]
  refine Cleared.sum fun ij hij => ?_
  rw [← Ring.map_choose, coeff_C_mul]
  have := mem_antidiagonal.mp hij
  refine ((choose_cleared S (ha.add (.of_mem (one_mem _))) ij.1).mul
    (coeff_choose_sub_one hb ij.2 h)).mono ?_
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl)

theorem binDen.pos {n : ℕ} (hn : 0 < n) (j h : ℕ) : 0 < binDen n j h :=
  mul_pos (pow_pos hn _) (denom.pos ..)

theorem binDen.mono {n j h j' h' : ℕ} (hj : j ≤ j') (hh : h ≤ h') :
    binDen n j h ∣ binDen n j' h' :=
  mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono hj hh)

namespace ClearsJet
variable {S : Subring R} {p q : R[X]} {r d e : ℕ}

theorem mul (hp : ClearsJet S r d p) (hq : ClearsJet S r e q) :
    ClearsJet S r (d*e) (p*q) := by
  intro h hh
  rw [coeff_mul]
  refine Cleared.sum fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact (hp _ (by omega)).mul (hq _ (by omega))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (h : ∀ i ∈ s, ClearsJet S r d (f i)) :
    ClearsJet S r d (∑ i ∈ s, f i) := by
  intro j hj
  rw [finsetSum_coeff]
  exact Cleared.sum fun i hi => h i hi j hj

theorem C_mul {x : R} (hx : Cleared S d x) (hp : ClearsJet S r e p) :
    ClearsJet S r (d*e) (C x * p) := by
  intro h hh
  rw [coeff_C_mul]
  exact hx.mul (hp h hh)

theorem C_mul_mem {x : R} (hx : x ∈ S) (hp : ClearsJet S r e p) :
    ClearsJet S r e (C x * p) := by
  simpa only [one_mul] using hp.C_mul (Cleared.one_iff.mpr hx)

theorem choose [BinomialRing R] [BinomialRing R[X]]
    {a b : R} {n m j : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) (hj : j ≤ m) :
    ClearsJet S r (binDen n m r) (Ring.choose (C a + X * C b) j) :=
  fun h hh => (coeff_choose_cleared ha hb j h).mono (binDen.mono hj hh.le)
end ClearsJet

/-! ## The cardinal polynomials -/

variable {m : ℕ}

section
variable [BinomialRing R]

theorem map_cardinal {R' F : Type*} [CommRing R'] [BinomialRing R']
    [FunLike F R R'] [RingHomClass F R R']
    (f : F) (i : Fin m) (x : R) : f (cardinal i x) = cardinal i (f x) := by
  rw [cardinal, cardinal, map_mul, Ring.map_choose, Ring.map_choose, map_sub, map_natCast]

theorem cardinal_fin (i j : Fin m) :
    cardinal i (j.val : R) = if i = j then (1 : R) else 0 := by
  rw [cardinal, ← Nat.cast_sub (by omega), Ring.choose_natCast, Ring.choose_natCast]
  split
  next h => simp [h]
  next h =>
    obtain lt|lt := lt_or_gt_of_ne h
    · rw [Nat.choose_eq_zero_of_lt (show m-1-j < m-1-i by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega), Nat.cast_zero, zero_mul]

variable [BinomialRing R[X]]

theorem ClearsJet.cardinal {S : Subring R} {a b : R} {n r : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (i : Fin m) :
    ClearsJet S r (binDen n m r ^ 2) (cardinal i (C a + X * C b)) := by
  rw [sq, Torus.cardinal,
    show ↑(m-1 : ℕ) - (C a + X * C b) =
      C (↑(m-1 : ℕ) - a) + X * C (-b) by simp only [map_sub, map_natCast, map_neg]; ring]
  exact (ClearsJet.choose ha hb i.isLt.le).mul (.choose
    ((Cleared.of_mem (natCast_mem _ _)).sub ha) (S.neg_mem hb) (by omega))

end

noncomputable section

theorem eval_cardinal (i : Fin m) (x : K) (p : K[X]) :
    (cardinal i p).eval x = cardinal i (p.eval x) :=
  map_cardinal (evalRingHom x) i p

theorem comp_cardinal (i : Fin m) (p q : K[X]) :
    (cardinal i p).comp q = cardinal i (p.comp q) :=
  map_cardinal (compRingHom q) i p

variable {L : Type*} [Field L] [CharZero L]

theorem polyMap_cardinal (i : Fin m) (p : K[X]) (f : K →+* L) :
    (cardinal i p).map f = cardinal i (p.map f) :=
  map_cardinal (mapRingHom f) i p

theorem interp_eval (p : Fin m → K) (x : K) :
    (interp p).eval x = ∑ i, p i * cardinal i x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_cardinal, eval_X]

theorem interp_comp (p : Fin m → K) (q : K[X]) :
    (interp p).comp q = ∑ i, C (p i) * cardinal i q := by
  simp only [interp, Polynomial.sum_comp, mul_comp, C_comp, comp_cardinal, X_comp]

theorem interp_eval_fin (p : Fin m → K) (i : Fin m) :
    (interp p).eval (i.val : K) = p i := by
  simp [interp_eval, cardinal_fin]

theorem natDegree_choose {q : K[X]} (hq : q.natDegree ≤ 1) (j : ℕ) :
    (Ring.choose q j).natDegree ≤ j := by
  induction j with
  | zero => rw [Ring.choose_zero_right, natDegree_one]
  | succ j ih =>
    have hu : IsUnit (↑(j+1:ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [← natDegree_C_mul_of_isUnit hu, map_natCast, succ_mul_choose]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le ..).trans (max_le hq (by simp))))

theorem natDegree_cardinal (i : Fin m) {q : K[X]} (hq : q.natDegree ≤ 1) :
    (cardinal i q).natDegree ≤ m-1 :=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_choose hq _)
    (natDegree_choose ((natDegree_sub_le ..).trans (max_le (by simp) hq)) _)).trans (by omega))

theorem natDegree_interp (hm : 0 < m) (p : Fin m → K) :
    (interp p).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le ..).trans (natDegree_cardinal i (le_of_eq natDegree_X)))) ?_
  omega

theorem interp_eq {q : K[X]} (hq : q.natDegree < m) :
    interp (fun i : Fin m => q.eval (i.val : K)) = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin m => (i.val : K))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    (fun i => interp_eval_fin ..) ?_
  rw [Fintype.card_fin]
  exact max_lt (natDegree_interp (by omega) _) hq

theorem cardinal_add (i : Fin m) (x y : K) :
    cardinal i (x+y) = ∑ j : Fin m, cardinal i (x+j.val) * cardinal j y := by
  have := i.isLt
  have deg : (cardinal i (C x + X)).natDegree < m :=
    (natDegree_cardinal i ((natDegree_add_le ..).trans (by simp))).trans_lt (by omega)
  simpa only [interp_eval, eval_cardinal, eval_add, eval_C, eval_X] using
    congrArg (eval y) (interp_eq deg).symm

theorem ClearsJet.interp {S : Subring K} {p : Fin m → K} (hp : ∀ i, p i ∈ S)
    {a b : K} {n r : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) :
    ClearsJet S r (binDen n m r ^ 2) ((interp p).comp (C a + X * C b)) := by
  rw [interp_comp]
  exact .sum fun i _ => ClearsJet.C_mul_mem (hp i) (.cardinal ha hb i)

end

/-! ## Archimedean bounds -/

theorem norm_choose (x : ℂ) (j : ℕ) :
    ‖Ring.choose x j‖ ≤ Real.exp (‖x‖ + j) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) j)
  rw [le_div_iff₀' (by positivity)]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (↑(j+1:ℕ) : ℝ) * ‖Ring.choose x (j+1)‖ =
        ‖Ring.choose x j‖ * ‖x-j‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, succ_mul_choose, norm_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (j.factorial : ℝ), mul_assoc, h,
      ← mul_assoc, pow_succ]
    have hx : ‖x-j‖ ≤ ‖x‖ + j := by simpa using norm_sub_le x (j:ℂ)
    exact (mul_le_mul ih hx (by positivity) (by positivity)).trans (by gcongr <;> omega)

theorem norm_cardinal (i : Fin m) (x : ℂ) :
    ‖cardinal i x‖ ≤ Real.exp (2 * (‖x‖ + m)) := by
  rw [cardinal, norm_mul]
  refine (mul_le_mul (norm_choose ..) (norm_choose ..) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := norm_sub_le (↑(m-1 : ℕ) : ℂ) x
  rw [Complex.norm_natCast] at h
  rw [Nat.cast_sub (show i.val ≤ m-1 by omega)]
  have : (↑(m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le ..
  linarith

theorem norm_interp_eval {p : Fin m → ℂ} {a : ℝ} (h : ∀ i, ‖p i‖ ≤ Real.exp a)
    (x : ℂ) :
    ‖(interp p).eval x‖ ≤ Real.exp (m + (a + 2 * (‖x‖ + m))) := by
  rw [interp_eval, Real.exp_add, Real.exp_add]
  refine (norm_sum_le_of_le _ (fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (norm_cardinal ..) (by positivity) (by positivity)))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)

theorem binDen.log_le {n : ℕ} (hn : 0 < n) (j h : ℕ) :
    Real.log (binDen n j h) ≤ 2 * j * Real.log n + 7 * j * (1 + Real.log h) := by
  rw [binDen, Nat.cast_mul, Real.log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero _ _)), Nat.cast_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact denom.log_bound ..

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Flow
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel.atX_mul _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel.atX_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flow calculus

A natural action of additive translation by matrices gives, over a characteristic zero
field, a nilpotent matrix (infinitesimal action). Evaluating polynomials on it depends
only on a finite jet. Truncated exponential series give the original action back.
We use this to make algebraic transport moves for logarithms, and to compare with
actual translations at archimedean and nonarchimedean places.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial

namespace Flow

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
variable {R S : Type} [CommRing R] [CommRing S]

theorem gen_power_mem (A : Subring R) (h : ℕ) (i j : Z) :
    (F.gen R ^ h) i j ∈ A := by
  rw [← F.map_gen A.subtype, ← Matrix.map_pow _ _ _, Matrix.map_apply]
  exact Subtype.property _

theorem jet_apply (p : R[X]) (i j : Z) :
    F.jet p i j = ∑ h ∈ range (Fintype.card Z), p.coeff h * (F.gen R ^ h) i j := by
  rw [jet_eq_sum, Matrix.sum_apply]
  rfl

theorem jet_mem (A : Subring R) {p : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h ∈ A)
    (i j : Z) : F.jet p i j ∈ A := by
  rw [jet_apply]
  exact A.sum_mem fun h₀ h₁ => A.mul_mem (h _ (mem_range.mp h₁)) (F.gen_power_mem ..)

theorem map_jet (f : R →+* S) (p : R[X]) :
    (F.jet p).map f = F.jet (p.map f) := by
  ext i j
  rw [Matrix.map_apply, jet_apply, jet_apply, _root_.map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff_map, _root_.map_mul, ← F.map_gen f, ← Matrix.map_pow, Matrix.map_apply]

theorem jet_C_mul (x : R) (p : R[X]) :
    F.jet (C x * p) = x • F.jet p := by
  rw [← smul_eq_C_mul, map_smul]

theorem commute_gen [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) : Commute T (F.gen R) := by
  ext i j
  have eq : ∑ k, C (T i k) * F.step X k j = ∑ k, F.step X i k * C (T k j) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_step]
    exact congrArg (fun A => A i j) (h x)
  replace eq := congrArg (fun p => Polynomial.coeff p 1) eq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at eq
  exact eq

theorem commute_jet [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) (p : R[X]) : Commute T (F.jet p) := by
  rw [jet_eq_sum]
  exact Commute.sum_right _ _ _ fun i _ => ((F.commute_gen h).pow_right i).smul_right _

variable {K : Type} [Field K] [CharZero K]

theorem jet_exp {p : K[X]} {x : K}
    (hp : ∀ h < Fintype.card Z, p.coeff h = x ^ h / h.factorial) :
    F.jet p = F.step x := by
  ext i j
  rw [jet_apply, ← eval_step]
  set q := F.step (X : K[X]) i j
  rw [eval_eq_sum_range' (n := Fintype.card Z + q.natDegree + 1) (by omega)]
  have hf (h : ℕ) : (h.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  trans ∑ h ∈ range (Fintype.card Z), q.coeff h * x ^ h
  · refine sum_congr rfl fun h hh => ?_
    rw [hp h (mem_range.mp hh), gen_pow, ← mul_assoc, div_mul_cancel₀ _ (hf h), mul_comm]
  · refine sum_subset (range_mono (by omega)) (fun h _ hn => ?_)
    have hh := F.gen_pow (R := K) i j h
    rw [gen_pow_of_card_le _ _ (not_lt.mp (mt mem_range.mpr hn)), Matrix.zero_apply] at hh
    have : q.coeff h = 0 := (mul_eq_zero.mp hh.symm).resolve_left (hf h)
    rw [this, zero_mul]

end Flow

/-! ## Taylor polynomials -/

theorem natDegree_pref {R : Type*} [Semiring R] {t : ℕ} (a : ℕ → R) (ht : 0 < t) :
    (pref t a).natDegree < t := by
  have : (pref t a).natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun h hh =>
      (natDegree_monomial_le ..).trans (by rw [mem_range] at hh; omega))
  omega

theorem eval_pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) (x : R) :
    (pref t a).eval x = ∑ h ∈ range t, a h * x^h := by
  simp [pref, eval_finsetSum]

theorem iteratedDeriv_wave (h : ℕ) (a x : ℂ) :
    iteratedDeriv h (fun z => Complex.exp (a*z)) x = a ^ h * Complex.exp (a*x) := by
  have he : iteratedDeriv h Complex.exp = Complex.exp := by
    induction h with
    | zero => simp
    | succ h ih => rwa [iteratedDeriv_succ', Complex.deriv_exp]
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp, he]

/-! ## Entire-functions algebra -/

namespace Entire

theorem ext {f g : Entire} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

end Entire

namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem eval_eq (x : ℂ) (f : Entire) :
    F.eval x f = F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x) := rfl

theorem eval_z (x : ℂ) : F.eval x Entire.z = F.jet (X + C x) := by
  rw [eval_eq]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh]
  change iteratedDeriv h id x / _ = _
  rw [iteratedDeriv_id, coeff_add, coeff_X, coeff_C]
  match h with
  | 0 | 1 => simp
  | _ + 2 => simp

theorem eval_poly (x : ℂ) (p : ℂ[X]) :
    F.eval x (Entire.poly p) = F.jet (p.comp (X + C x)) := by
  rw [Entire.poly, ← aeval_algHom_apply, eval_z, aeval_algHom_apply]
  rfl

theorem jet_expPoly {K : Type} [Field K] [CharZero K] {t : ℕ}
    (ht : Fintype.card Z ≤ t) (a : K) : F.jet (expPoly t a) = F.step a :=
  F.jet_exp fun _ hh => coeff_pref _ (hh.trans_le ht)

theorem eval_wave (x a : ℂ) :
    F.eval x (wave a) = Complex.exp (a*x) • F.step a := by
  rw [eval_eq, ← F.jet_expPoly le_rfl, ← jet_C_mul]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, coeff_C_mul, expPoly, coeff_pref _ hh]
  simp only [ev_wave, iteratedDeriv_wave]
  ring

theorem evalCost_ge : 1 ≤ F.evalCost := by
  rw [evalCost]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_eval_le {x : ℂ} (hx : ‖x‖ ≤ 1) {f : Entire} {b : ℝ}
    (hf : ∀ y, ‖y‖ ≤ 2 → ‖ev y f‖ ≤ b) (i j : Z) :
    ‖F.eval x f i j‖ ≤ b * F.evalCost := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf 0 (by simp))
  have hs : ∀ y ∈ Metric.sphere x 1, ‖ev y f‖ ≤ b := by
    intro y hy
    apply hf
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    simpa using (norm_add_le (y-x) x).trans (show _ ≤ 2 by linarith)
  rw [eval_eq, jet_apply, evalCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
  rw [mul_sum]
  refine norm_sum_le_of_le _ (fun h hh => ?_)
  rw [coeff_taylorPoly _ _ (mem_range.mp hh), norm_mul, norm_div, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hb
  · rw [div_le_iff₀' (by positivity)]
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h one_pos
      (Entire.diff f).diffContOnCl hs
  · trans ∑ j, ‖(F.gen ℂ ^ h) i j‖
    · exact single_le_sum (f := fun j => ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ j)
    · exact single_le_sum (f := fun i => ∑ j, ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ i)

end Flow
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel.atX_mul _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel.atX_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The arithmetic translation kernel

This file defines the central building block for moves of the mobile register
on a torus. For `α` the ratio of endpoint coordinates, `y` an n-th root
determined by the handle displacement and `F` the register-flow action for
the coordinate, we want to simulate

* if `y = exp(l/n)`, apply the matrix `F.step l`;
* otherwise return zero.

Here `l` is a chosen complex logarithm of `α`, for the desired path.
Fourier inversion over the modes `a` mod `n` and the jet-evaluation
calculus for `F` would do this exactly using `exp(l x)`. We implement
a polynomial version. The choice of logarithm is only in the parameters.

Crucially we tensor an extra buffer index `i < m`; we replace `exp(l x)`
by a polynomial matrix `datum` acting on the buffer. Its eigenvalues are

  `Q(x+j) * α^(-j)`,  `j < m`

for an adjustable polynomial `Q`. Its eigenvectors are chosen via cardinal
polynomials so the datum, after peeling off `exp(l x)`, has approximate
periodicity (in a low-rank sense). This will let us localize arbitrary moves.

We also give the integral scaling needed before passing to arithmetic means
and p-adic bridges.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Finset Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable {n m : ℕ}

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem block_datum (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α Q y i k =
      ∑ a : Fin n, weight y a • F.jet ((datum m α Q i k).comp (shift a)) := by
  unfold datum block
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.of_apply, Polynomial.sum_comp, _root_.map_sum, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => F.jet_C_mul ..

theorem term_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n)
    (j : Fin m) :
    (term α Q y i k a j).map f = term (f α) (Q.map f) (f y) i k a j := by
  simp only [term, layer, shift, coord, weight, Polynomial.map_mul, map_comp, polyMap_cardinal,
    Polynomial.map_add, Polynomial.map_neg, Polynomial.map_natCast, map_X, map_C, map_div₀,
    _root_.map_pow, Polynomial.map_pow, map_inv₀, _root_.map_natCast]

theorem block_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    (block F n α Q y i k).map f = block F n (f α) (Q.map f) (f y) i k := by
  ext z z'
  simp only [Matrix.map_apply, block, Matrix.sum_apply, _root_.map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [← term_map, ← F.map_jet, Matrix.map_apply]

theorem block_commute {T : Matrix Z Z K} (h : ∀ x, Commute T (F.step x))
    (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    Commute T (block F n α Q y i k) :=
  Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => F.commute_jet h _

theorem term_poly_mul (α : K) (P Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (P * Q) y i k a j =
      P.comp ((shift a : K[X]) + j.val) * term α Q y i k a j := by
  simp only [term, layer, mul_comp, comp_assoc, add_comp, X_comp, natCast_comp]
  ring

theorem term_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (C c * Q) y i k a j = C c * term α Q y i k a j := by
  rw [term_poly_mul, C_comp]

theorem block_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α (C c * Q) y i k = c • block F n α Q y i k := by
  simp only [block, term_C_mul, Flow.jet_C_mul, Finset.smul_sum]

theorem block_sum {ι : Type*} (s : Finset ι) (α : K) (Q : ι → K[X]) (y : K) (i k : Fin m) :
    block F n α (∑ l ∈ s, Q l) y i k = ∑ l ∈ s, block F n α (Q l) y i k := by
  unfold block
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := s)]
  simp only [term, layer, Polynomial.sum_comp, mul_sum, _root_.map_sum]

/-! ## Parameterization -/

variable {t : ℕ}

theorem natDegree_param (s : ℕ) (ht : 0 < t) (p : Fin t → K) :
    (param s p).natDegree < t :=
  (natDegree_C_mul_le ..).trans_lt (natDegree_interp ht p)

theorem exists_param {s : ℕ} (hs : 0 < s) {Q : K[X]} (hQ : Q.natDegree < t) :
    ∃ p : Fin t → K, param s p = Q := by
  let P := C (s : K)⁻¹ * Q
  refine ⟨fun i => P.eval (i.val : K), ?_⟩
  rw [param, interp_eq ((natDegree_C_mul_le ..).trans_lt hQ), ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), C_1, one_mul]

theorem basis_map (s : ℕ) (l : Fin t) (f : K →+* L) :
    (basis s l).map f = basis s l := by
  rw [basis, Polynomial.map_mul, map_C, _root_.map_natCast, polyMap_cardinal,
    map_X, basis]

theorem block_param (s : ℕ) (α : K) (p : Fin t → K) (y : K) (i k : Fin m) :
    block F n α (param s p) y i k =
      ∑ l, p l • block F n α (basis s l) y i k := by
  have h : param s p = ∑ l, C (p l) * basis s l := by
    rw [param, interp, mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [h, block_sum]
  exact sum_congr rfl fun l _ => block_C_mul ..

theorem eval_symbolic {ι : Type} (s : ℕ) (α : K) (v : Fin t → ι)
    (f : K →+* L) (u : ι → L) (y : K) (i k : Fin m) :
    (symbolic F n s α v y i k).map (MvPolynomial.eval₂Hom f u) =
      block F n (f α) (param s (u ∘ v)) (f y) i k := by
  ext z z'
  rw [block_param, Matrix.map_apply, symbolic, Matrix.of_apply, Matrix.sum_apply, _root_.map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [_root_.map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    ← basis_map _ _ f, ← block_map]
  rfl

/-! ## Integral control -/

theorem scale_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (m t r : ℕ) :
    0 < scale n m t r d := by
  unfold scale
  have := binDen.pos hn m r
  have := binDen.pos hn t r
  positivity

variable {d : ℕ} {S : Subring K}

theorem coord_cleared (a : Fin n) :
    Cleared ⊥ n (coord (K := K) a) := by
  have := a.isLt
  rw [Cleared, coord, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact natCast_mem _ _

theorem weight_cleared (a : Fin n) {y : K}
    (hy : Cleared S d (y⁻¹ ^ a.val)) :
    Cleared S (n*d) (weight y a) := by
  have := a.isLt
  rw [Cleared, weight, Nat.cast_mul, mul_comm (n : K), mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hy

theorem term_clearsJet {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (a : Fin n) (hy : Cleared S d (y⁻¹ ^ a.val))
    (i k j : Fin m) (r : ℕ) :
    ClearsJet S r (scale n m t r d) (term α (interp p) y i k a j) := by
  have e₁ : shift a + (j.val : K[X]) =
      C (coord a + (j.val : K)) + X * C 1 := by
    simp only [shift, _root_.map_add, _root_.map_natCast, _root_.map_one] <;> ring
  have e₂ : -shift a + (k.val : K[X]) =
      C ((k.val : K) - coord a) + X * C (-1) := by
    simp only [shift, _root_.map_sub, _root_.map_natCast, _root_.map_neg, _root_.map_one] <;> ring
  have h₁ : Cleared ⊥ n (coord a + (j.val : K)) :=
    (coord_cleared a).add (.of_mem (natCast_mem _ _))
  have h₂ : Cleared ⊥ n ((k.val : K) - coord a) :=
    (Cleared.of_mem (natCast_mem _ _)).sub (coord_cleared a)
  have hpow : Cleared S (d^m) (α⁻¹ ^ j.val) := by
    refine Cleared.mono ?_ (pow_dvd_pow d j.isLt.le)
    rw [Cleared, Nat.cast_pow, ← mul_pow]
    exact S.pow_mem hα _
  refine ClearsJet.C_mul (weight_cleared a hy) ?_
  simp only [layer, mul_comp, C_comp, comp_assoc, comp_cardinal, add_comp, neg_comp,
    X_comp, natCast_comp, e₁, e₂]
  exact ClearsJet.C_mul hpow (((ClearsJet.cardinal h₁ S.one_mem i).mul
    (.cardinal h₂ (S.neg_mem S.one_mem) j)).mul (.interp hp h₁ S.one_mem))

omit [CharZero K] in
theorem y_cleared (a : Fin n)
    (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α) :
    Cleared S d (y⁻¹ ^ a.val) := by
  have := a.isLt
  refine hpow _ (by omega) ?_
  rw [mul_pow, pow_right_comm, inv_pow, hy]
  have he : (d : K)^n = (d : K)^(n-a.val) * (d : K)^a.val := by
    rw [← pow_add, Nat.sub_add_cancel a.isLt.le]
  rw [he, mul_assoc, ← mul_pow]
  exact S.mul_mem (S.pow_mem (natCast_mem _ _) _) (S.pow_mem hα _)

theorem term_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k j : Fin m) (a : Fin n) (z z' : Z) :
    F.jet (term α (param (scale n m t (Fintype.card Z) d) p) y i k a j) z z' ∈ S := by
  refine F.jet_mem _ (fun h hh => ?_) _ _
  rw [param, term_C_mul, coeff_C_mul]
  exact term_clearsJet hp hα a (y_cleared a hpow hα hy) i k j _ _ hh

theorem block_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k : Fin m) (z z' : Z) :
    block F n α (param (scale n m t (Fintype.card Z) d) p) y i k z z' ∈ S := by
  simp only [block, Matrix.sum_apply]
  exact S.sum_mem fun a _ => S.sum_mem fun j _ => term_mem F hpow hp hα hy i k j a z z'

/-! ## Eigenvectors of the datum -/

theorem V_zero : V m (0 : K) = 1 := by
  ext i j
  rw [V, Matrix.of_apply, zero_add, cardinal_fin, Matrix.one_apply]

theorem V_add (x y : K) : V m (x+y) = V m x * V m y := by
  ext i j
  simp only [V, Matrix.of_apply, Matrix.mul_apply]
  rw [add_assoc, cardinal_add]

theorem V_inv (x : K) : V m x * V m (-x) = 1 := by
  rw [← V_add, add_neg_cancel, V_zero]

theorem dataset_eq (α : K) (Q : K[X]) (x : K) :
    dataset m α Q x = V m x * Matrix.diagonal (eig α Q x) * V m (-x) := by
  ext i k
  rw [dataset, datum, Matrix.map_apply, Matrix.of_apply, eval_finsetSum, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [layer, eval_mul, eval_C, eval_comp, eval_cardinal, eval_add, eval_X, eval_neg,
    eval_natCast, Matrix.mul_diagonal, V, Matrix.of_apply, eig]
  ring

theorem dataset_sub (α : K) (Q : K[X]) (x c : K) (i k : Fin m) :
    (dataset m α Q x - c • 1) i k =
      ∑ j, V m x i j * (eig α Q x j - c) * V m (-x) j k := by
  rw [dataset_eq, ← V_inv x, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  ring

theorem dataset_mul (α : K) (Q : K[X]) (x : K) (i j : Fin m) :
    (dataset m α Q x * V m x) i j = V m x i j * eig α Q x j := by
  rw [dataset_eq, Matrix.mul_assoc, ← V_add, neg_add_cancel, V_zero, Matrix.mul_one,
    Matrix.mul_diagonal]

open Complex (exp)

theorem peeled_mul (l : ℂ) (Q : ℂ[X]) (x : ℂ) (i j : Fin m) :
    (peeled m l Q x * V m x) i j =
      V m x i j * (exp (-l*(x+j.val)) * Q.eval (x+j.val)) := by
  rw [peeled, smul_mul_assoc, Matrix.smul_apply, dataset_mul, smul_eq_mul, eig,
    mul_add, Complex.exp_add, mul_comm (-l) (j.val : ℂ), Complex.exp_nat_mul, Complex.exp_neg]
  ring

theorem peeled_shift (l : ℂ) (Q : ℂ[X]) (x : ℂ) (d : ℤ) (i j : Fin m)
    (h : (j.val : ℤ) - d ∈ Set.Ico 0 (m : ℤ)) :
    (peeled m l Q (x+d) * V m x) i j =
      (peeled m l Q x * V m x) i j := by
  obtain ⟨hl,hu⟩ := h
  let j' : Fin m := ⟨((j.val : ℤ)-d).toNat, by omega⟩
  have he : x + d + j'.val = x + j.val := by
    rw [add_assoc]
    congr 1
    exact_mod_cast (show d + j'.val = j.val by dsimp [j']; omega)
  have hv (k : Fin m) : V m (x+d) k j' = V m x k j := by
    simp [V, he]
  trans (peeled m l Q (x+d) * V m (x+d)) i j'
  · simp only [Matrix.mul_apply, hv]
  · rw [peeled_mul, peeled_mul, he, hv]

/-! ## Archimedean transform -/

theorem transform_eq (y : ℂ) (f : Entire) :
    transform F n y f =
      ∑ a : Fin n, weight y a • F.eval (coord a) f := by
  rw [transform, LinearMap.sum_apply]
  rfl

theorem transform_kernel (α : ℂ) (Q : ℂ[X]) (y : ℂ) (i k : Fin m) :
    transform F n y (kernel m α Q i k) = block F n α Q y i k := by
  rw [transform_eq, block_datum, kernel, Matrix.map_apply]
  exact sum_congr rfl fun a _ => by rw [Flow.eval_poly]; rfl

variable [NeZero n]

theorem transform_wave {l y : ℂ} (hy : y^n = exp l) :
    transform F n y (wave l) = if y = exp (l / n) then F.step l else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hy
    exact Complex.exp_ne_zero _ hy.symm
  set r := exp (l / n) / y
  have hr : r^n = 1 := by
    unfold r
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, hy,
      div_self (Complex.exp_ne_zero _)]
  rw [transform_eq]
  trans ((∑ a ∈ range n, r^a) / (n : ℂ)) • F.step l
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [Flow.eval_wave, smul_smul, weight, coord,
      show l * (a.val / (n : ℂ)) = a.val * (l / (n : ℂ)) by ring, Complex.exp_nat_mul]
    congr 1
    dsimp [r]
    rw [div_eq_mul_inv (exp _), mul_pow]
    ring
  · have : r = 1 ↔ y = exp (l/n) := (div_eq_one_iff_eq hy0).trans eq_comm
    simp only [← this]
    split
    next h => simp [h]
    next h => simp [geom_sum_eq h, hr]

theorem norm_transform_le {y α : ℂ} {A b : ℝ} (hA : 1 ≤ A)
    (hy : y^n = α) (hα : ‖α⁻¹‖ ≤ A)
    {f : Entire} (hf : ∀ x, ‖x‖ ≤ 2 → ‖ev x f‖ ≤ b) (z z' : Z) :
    ‖transform F n y f z z'‖ ≤ A * (b * F.evalCost) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have w (a : Fin n) : ‖weight y a‖ ≤ A/n := by
    rw [weight, norm_div, norm_pow, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hn.le
    obtain h|h := le_total ‖y⁻¹‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans hA
    · exact (pow_le_pow_right₀ h a.isLt.le).trans (by rw [← norm_pow, inv_pow, hy]; exact hα)
  rw [transform_eq, Matrix.sum_apply]
  have e : A * (b * F.evalCost) =
      ∑ _a : Fin n, (A/n) * (b * F.evalCost) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (n : ℝ),
      mul_div_cancel₀ _ hn.ne']
  rw [e]
  refine norm_sum_le_of_le _ (fun a _ => ?_)
  rw [Matrix.smul_apply, norm_smul]
  have hc : ‖(coord a : ℂ)‖ ≤ 1 := by
    rw [coord, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hn]
    exact_mod_cast a.isLt.le
  exact mul_le_mul (w a) (F.norm_eval_le hc hf ..) (norm_nonneg _) (by positivity)

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting the kernel at a p-adic place

For a small p-adic logarithm `l` of `α`, shift roots to roots of unity and
replace `Q` with `Q(x) exp(-lx)` (using Taylor truncation for the last factor).
The move at the split point matches the original after gauge by through-`l`
translation, up to an exponentially small error. Crucially:

* the error **does not** depend on the larger interpolation length at the split point;
* parameter sizes are needed only on the source;
* by integrality after the scaling in both parameterizations (which need not
  match; at the target scaling is irrelevant), we can work through a full
  product of moves without error amplification.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial
open IsUltrametricDist

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

namespace PCong
variable {t : ℕ} {x y z w : K}

omit [IsUltrametricDist K] in
theorem refl (h : ‖x‖ ≤ 1) : PCong t x x := ⟨h, by simp <;> positivity⟩

omit [IsUltrametricDist K] in
theorem zero : PCong t (0:K) 0 := refl (by simp)

theorem right (h : PCong t x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x y, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le h.le (by
    rw [norm_neg]
    exact h.error.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))

theorem add (h : PCong t x y) (h' : PCong t z w) : PCong t (x+z) (y+w) where
  le := (norm_add_le_max ..).trans (max_le h.le h'.le)
  error := by
    rw [add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.error h'.error)

theorem mul (h : PCong t x y) (h' : PCong t z w) : PCong t (x*z) (y*w) where
  le := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.le).trans h'.le)
  error := by
    rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans h.error
    · exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.error

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, PCong t (f i) (g i)) :
    PCong t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero : PCong t (0 : K) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable {I J L : Type*}

omit [IsUltrametricDist K] in
theorem Mat.refl {A : Matrix I J K} (h : ∀ i j, ‖A i j‖ ≤ 1) : Mat t A A :=
  fun i j => PCong.refl (h i j)

theorem Mat.mul [Fintype J] {A B : Matrix I J K} {C D : Matrix J L K}
    (h : Mat t A B) (h' : Mat t C D) : Mat t (A*C) (B*D) :=
  fun _ _ => PCong.sum fun _ _ => (h _ _).mul (h' _ _)

theorem Mat.sum {s : Finset L} {A B : L → Matrix I J K} (h : ∀ i ∈ s, Mat t (A i) (B i)) :
    Mat t (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact PCong.sum fun k hk => h k hk i j

end PCong

theorem of_pow_mem_integers {n : ℕ} (x : K) (hn : 0 < n) (h : x^n ∈ integers K) :
    x ∈ integers K := by
  show ‖x‖ ≤ 1
  change ‖x ^ n‖ ≤ 1 at h
  rw [norm_pow] at h
  by_contra! hh
  exact not_le.mpr (one_lt_pow₀ hh hn.ne') h

end Ultrametric

namespace Flow
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_pCong {t : ℕ} {P Q : K[X]}
    (h : ∀ i < Fintype.card Z, PCong t (P.coeff i) (Q.coeff i)) :
    PCong.Mat t (F.jet P) (F.jet Q) := by
  intro i j
  rw [jet_apply, jet_apply]
  exact PCong.sum fun a ha =>
    (h _ (mem_range.mp ha)).mul (.refl (F.gen_power_mem (integers K) a i j))

end Flow

theorem coeff_expPoly_comp {K : Type*} [Field K] [CharZero K] (x z : K) (h t : ℕ) :
    ((expPoly t x).comp (X + C z)).coeff h =
      x^h / h.factorial * ∑ j ∈ range (t-h), (x*z)^j / j.factorial := by
  simp only [expPoly, pref, Polynomial.sum_comp, finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases ht : h ≤ t
    · rw [show t+1-h = t-h+1 by omega, sum_range_succ, mul_add]
      congr 1
      rw [Nat.cast_choose K ht, mul_pow,
        show x^t = x^h * x^(t-h) by rw [← pow_add, Nat.add_sub_of_le ht]]
      have fact : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
      field_simp
    · rw [show t+1-h = t-h by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero, mul_zero, add_zero]

namespace PBridge

open PadicComplex
open NormedSpace (exp)

variable {p : ℕ} [hp : Fact p.Prime]

namespace Small
variable {x y : ℂ_[p]}

theorem of_bound (h : ‖x‖ ≤ ((p : ℝ)^4)⁻¹) : Small x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he : Real.exp 1 ≤ (p : ℝ)^3 := by
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, mul_inv] at h
  rw [Small, Real.exp_neg]
  exact h.trans (mul_le_mul (inv_anti₀ (by positivity) he) (inv_p_le_expRadius p)
    (by positivity) (by positivity))

theorem lt (h : Small x) : ‖x‖ < expRadius p :=
  h.trans_lt (mul_lt_of_lt_one_left (expRadius_pos p)
    (Real.exp_lt_one_iff.mpr (by norm_num)))

theorem le_one (h : Small x) : ‖x‖ ≤ 1 := (h.lt.trans (expRadius_lt_one p)).le

theorem neg (h : Small x) : Small (-x) := (norm_neg _).trans_le h

theorem mul_right (h : Small x) (hy : ‖y‖ ≤ 1) : Small (x*y) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)

theorem norm_exp_le (h : Small x) : ‖exp x‖ ≤ 1 := by
  rw [← sub_add_cancel (exp x) 1]
  refine (norm_add_le_max ..).trans (max_le ?_ (norm_one.le))
  exact (LogTheory.norm_exp_sub_one h.lt).trans_le h.le_one

theorem exp_add (hx : Small x) (hy : Small y) : exp (x+y) = exp x * exp y :=
  LogTheory.exp_add hx.lt hy.lt

theorem exp_nat_mul (h : Small x) (n : ℕ) : exp (n*x) = exp x ^ n :=
  LogTheory.exp_nat_mul h.lt n

theorem mul_exp_neg (h : Small x) : exp x * exp (-x) = 1 := by
  rw [← h.exp_add h.neg, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg (h : Small x) : exp (-x) = (exp x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.mul_exp_neg).symm

theorem norm_exp_inv_le (h : Small x) : ‖(exp x)⁻¹‖ ≤ 1 := by
  rw [← h.exp_neg]; exact h.neg.norm_exp_le

theorem norm_coeff (h : Small x) (n : ℕ) :
    ‖x^n / n.factorial‖ ≤ Real.exp (-n) := by
  have hf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hf),
    ← mul_neg_one (n : ℝ), Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (LogTheory.le_norm_factorial p _ n))
    (by positivity)
  exact pow_le_pow_of_le_one (expRadius_pos _).le (expRadius_lt_one _).le (by omega)

theorem norm_error (h : Small x) (t : ℕ) :
    ‖exp x - ∑ n ∈ range t, x^n / n.factorial‖ ≤ Real.exp (-t) := by
  have hs := (hasSum_nat_add_iff' (f := fun n => x^n / n.factorial) t).mpr (hasSum_exp h.lt)
  refine LogTheory.norm_hasSum_le hs
    (by positivity) (fun n => (h.norm_coeff (n+t)).trans ?_)
  gcongr; omega

theorem norm_mul_error (h : Small x) (t : ℕ) :
    ‖1 - exp x * ∑ n ∈ range t, (-x)^n / n.factorial‖ ≤ Real.exp (-t) := by
  rw [← h.mul_exp_neg, ← mul_sub]
  exact (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.norm_exp_le).trans (h.neg.norm_error t))

end Small

variable {l z : ℂ_[p]}

theorem adjust_coeff (hl : Small l) (hz : ‖z‖ ≤ 1) (t h : ℕ) :
    PCong t ((-l)^h / h.factorial) ((adjust t l z).coeff h) := by
  refine ⟨(hl.neg.norm_coeff h).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))), ?_⟩
  rw [adjust, coeff_C_mul, coeff_expPoly_comp, neg_mul, mul_left_comm,
    ← mul_one_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul (hl.neg.norm_coeff h)
    ((hl.mul_right hz).norm_mul_error (t-h)) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast (show t ≤ h + (t-h) by omega)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem adjust_jet (hl : Small l) (hz : ‖z‖ ≤ 1) (t : ℕ) :
    PCong.Mat t (F.step (-l)) (F.jet (adjust t l z)) := by
  rw [← F.jet_expPoly le_rfl]
  refine F.jet_pCong (fun i hi => ?_)
  rw [expPoly, coeff_pref _ hi]
  exact adjust_coeff hl hz t i

open Kernel

variable {n m : ℕ} {y y' : ℂ_[p]}

theorem norm_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (a : Fin n) (j : Fin m) :
    ‖point p a j‖ ≤ 1 := by
  show point p a j ∈ integers _
  rw [point, coord, div_eq_mul_inv]
  exact add_mem (mul_mem (natCast_mem _ _) hn) (natCast_mem _ _)

theorem exp_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (a : Fin n) (j : Fin m) :
    exp (l * point p a j) = exp (l / n) ^ a.val * exp l ^ j.val := by
  have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
  rw [show l * point p a j = (l/n)*a.val + l*j.val by unfold point coord; ring,
    (ha.mul_right (natCast_mem (integers _) _)).exp_add
      (hl.mul_right (natCast_mem (integers _) _)),
    mul_comm (l/n), mul_comm l, ha.exp_nat_mul, hl.exp_nat_mul]

theorem split_term (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (hy : y = y' * exp (l / n)) (t : ℕ) (Q : (ℂ_[p])[X]) (i k j : Fin m) (a : Fin n) :
    term 1 (expPoly t (-l) * Q) y' i k a j =
      adjust t l (point p a j) * term (exp l) Q y i k a j := by
  have hwt : weight y' a =
      exp (l * point p a j) * (weight y a * (exp l)⁻¹ ^ j.val) := by
    have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
    rw [weight, weight, exp_point hn hl, hy, mul_inv, mul_pow]
    have cancel {x : ℂ_[p]} (hx : Small x) (b : ℕ) : exp x ^ b * (exp x)⁻¹ ^ b = 1 := by
      rw [← mul_pow, ← hx.exp_neg, hx.mul_exp_neg, one_pow]
    conv_lhs => rw [← mul_one (y'⁻¹ ^ a.val), ← cancel ha a.val]
    conv_lhs => rw [← mul_one (_ / _), ← cancel hl j.val]
    ring
  have hz : shift a + (j.val : (ℂ_[p])[X]) = X + C (point p a j) := by
    rw [point, _root_.map_add, _root_.map_natCast, shift, add_assoc]
  rw [term_poly_mul, hz, adjust, term, term, layer, layer, hwt, inv_one, one_pow, _root_.map_one,
    one_mul, _root_.map_mul, _root_.map_mul]
  simp only [mul_comp, C_comp]
  ring

theorem split_block (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l) (d t : ℕ)
    {T : ℕ} {u : Fin T → ℂ_[p]} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hy : y = y' * exp (l / n)) (hr : y ^ n = exp l) (i k : Fin m) :
    let Q := param (scale n m T (Fintype.card Z) d) u
    PCong.Mat t
      (F.step (-l) * block F n (exp l) Q y i k)
      (block F n 1 (expPoly t (-l) * Q) y' i k) := by
  dsimp only
  simp only [block, Finset.mul_sum]
  refine PCong.Mat.sum fun a _ => PCong.Mat.sum fun j _ => ?_
  rw [split_term hn hl hy, _root_.map_mul]
  refine (adjust_jet F hl (norm_point hn a j) t).mul (PCong.Mat.refl fun z z' => ?_)
  have hs : ∀ i, u i ∈ integers _ := hu
  exact term_mem F of_pow_mem_integers hs (.of_mem hl.norm_exp_inv_le) hr i k j a z z'

end PBridge

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Moves
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The arithmetic moves on a torus

This file defines the mobile world used in the proof of the torus specification.
One kernel per coordinate; the joint register threads through their blocks by
matrix multiplication. The Betti frames are translations, as are the moves
(before taking formal linear combinations). We prove the Galois remarking
and the p-adic bridge to the split world.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix Kernel

section Products

variable {I R S : Type} [Fintype I]

theorem run_rel [Monoid R] [Monoid S] (r : R → S → Prop)
    (hr : r 1 1) (hm : ∀ a b c d, r a c → r b d → r (a*b) (c*d))
    {x : I → R} {y : I → S} (h : ∀ i, r (x i) (y i)) :
    r (run x) (run y) := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simpa
  | cons i _ ih => simpa using hm _ _ _ _ (h i) ih

theorem run_property [Monoid R] (r : R → Prop)
    (hr : r 1) (hm : ∀ a b, r a → r b → r (a*b)) {x : I → R} (h : ∀ i, r (x i)) :
    r (run x) :=
  run_rel (y := x) (fun a _ => r a) hr (fun a b _ _ => hm a b) h

theorem run_eq_prod [CommMonoid R] (x : I → R) : run x = ∏ i, x i := by
  exact Finset.prod_map_toList _ x

theorem commute_run [Monoid R] {a : R} {x : I → R} (h : ∀ i, Commute a (x i)) :
    Commute a (run x) :=
  run_property _ (Commute.one_right _) (fun _ _ => Commute.mul_right) h

theorem run_mul [Monoid R] {x y : I → R} (h : ∀ i j, Commute (x i) (y j)) :
    run (fun i => x i * y i) = run x * run y := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (y i) (l.map x).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (h j i).symm
    simp only [List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hc.left_comm]

theorem run_smul [CommSemiring R] [Semiring S] [Algebra R S] (x : I → R) (y : I → S) :
    run (fun i => x i • y i) = (∏ i, x i) • run y := by
  rw [← run_eq_prod]
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons => simp only [List.map_cons, List.prod_cons, *, smul_mul_smul_comm]

end Products

/-! ### Slot threading -/

section Blocks

variable {I J Z R : Type}

theorem part_ext {A B : Big J Z R} (h : ∀ i j, part A i j = part B i j) : A = B :=
  Matrix.ext fun i j => congrArg (fun M => M i.2 j.2) (h i.1 j.1)

open scoped Kronecker

variable [Semiring R]

theorem part_mul [Fintype J] [Fintype Z] (A B : Big J Z R) (i j : J) :
    part (A * B) i j = ∑ k, part A i k * part B k j := by
  ext
  simp [part, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem part_kronecker_one [DecidableEq J] (M : Matrix Z Z R) (i j : J) :
    part ((1 : Matrix J J R) ⊗ₖ M) i j = if i = j then M else 0 := by
  by_cases h : i = j <;> ext <;> simp [part, h]

theorem part_kron_mul [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (((1 : Matrix J J R) ⊗ₖ M) * A) i j = M * part A i j := by
  simp [part_mul, part_kronecker_one, ite_mul]

theorem part_mul_kron [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (A * ((1 : Matrix J J R) ⊗ₖ M)) i j = part A i j * M := by
  simp [part_mul, part_kronecker_one, mul_ite]

variable [Fintype Z] [DecidableEq Z] [Fintype I]

theorem part_thread (x : I → Blocks J Z R) (j k : I → J) :
    part (thread x) j k = run fun i => x i (j i) (k i) := rfl

theorem map_thread {S : Type} [Semiring S] (f : R →+* S)
    {x : I → Blocks J Z R} {y : I → Blocks J Z S}
    (h : ∀ i j k, (x i j k).map f = y i j k) :
    (thread x).map f = thread y := by
  refine part_ext fun j k => ?_
  change (part (thread x) j k).map f = _
  rw [part_thread, part_thread]
  apply run_rel (fun (a : Matrix Z Z R) b => a.map f = b)
  · simp
  · rintro a b _ _ rfl rfl
    exact Matrix.map_mul
  · exact fun i => h i _ _

end Blocks

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {n m : ℕ}

/-! ### Register translations -/

section

variable (A : AffRep I B) (c : Config) {R S : Type} [CommRing R] [CommRing S]

theorem reg_commute (x y : I → R) : Commute (shiftReg A c x) (shiftReg A c y) := by
  unfold Commute SemiconjBy
  rw [← reg_add, ← reg_add, add_comm]

variable [DecidableEq I]

theorem run_step [Fintype I] (x : I → R) :
    (run fun i => (flow A c i).step (x i)) = shiftReg A c x := by
  suffices ∀ l : List I,
      (l.map fun i => (flow A c i).step (x i)).prod =
      shiftReg A c ((l.map fun i => Pi.single i (x i)).sum) by
    rw [run, this, Finset.sum_map_toList, Finset.univ_sum_single]
  intro l
  induction l with
  | nil => simp [reg_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, reg_add]
    rfl

end

/-! ### Crossing data -/

section

theorem edge_sub {R : Type} [AddGroup R] (x : I → R) (v : Bool) :
    edge x v = vertex x (!v) - vertex x v := by
  cases v <;> simp [vertex, edge]

variable (L : LogData K I)

theorem ref_alpha (v : Bool) (i : I) :
    refHom (alpha L v i) = Complex.exp (edge L.ell v i) := by
  cases v <;> simp [alpha, edge, Complex.exp_neg, refHom]

theorem ref_beta (n : ℕ) (v : Bool) (i : I) :
    refHom (beta L n v i) = Complex.exp (edge L.ell v i / n) := by
  cases v <;> simp [beta, edge, LogData.coe_root, neg_div, Complex.exp_neg, refHom]

theorem twist_pow [NeZero n] (v : Bool) (i : I) (j k : ZMod n) :
    twist L v i j k ^ n = alpha L v i := by
  rw [twist, mul_pow, tateChar_pow, mul_one]
  cases v <;> simp [alpha, beta]

theorem gal_alpha (σ : GK K) (v : Bool) (i : I) :
    (σ : GQ) (alpha L v i) = alpha L v i := by
  cases v <;> simp [alpha]

theorem gal_beta (σ : GK K) (n : ℕ) (v : Bool) (i : I) :
    (σ : GQ) (beta L n v i) =
      beta L n v i * tateChar n (edge (L.kum n σ) v i) := by
  cases v <;> simp [beta, LogData.gal_root, edge, mul_comm, AddChar.map_neg_eq_inv]

end

/-! ### World -/

variable {A : AffRep I B} {L : LogData K I} {c : Config}

namespace Model

variable (M : Model A L c m) {R : Type} [Field R] [CharZero R]

theorem factor_pos [NeZero c.n] (hd : 0 < M.d) : 0 < M.factor :=
  scale_pos (NeZero.pos _) hd ..

theorem exists_Q (hf : 0 < M.factor) (P : Bool → B → I → Polynomial R)
    (h : ∀ v a i, (P v a i).natDegree < M.t) :
    ∃ u, ∀ v a i, M.Q u v a i = P v a i := by
  choose p hp using fun v a i => exists_param hf (h v a i)
  exact ⟨fun (v,a,i,j) => p v a i j, hp⟩

variable [DecidableEq I]

theorem oneMove_commute (x : I → R) (σ : qbar →+* R) (u : M.Param → R)
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    Commute (shiftReg A c x) (M.oneMove σ u v a i j k) :=
  Kernel.block_commute _ (fun _ => reg_commute ..) ..

variable [Fintype I]

theorem atPlace (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) :
    M.world.atPlace σ u v a = thread (M.oneMove σ u v a) := by
  simp only [World.atPlace, world]
  apply map_thread
  exact fun i j k => eval_symbolic ..

theorem reg_commute_part (x : I → R) (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B)
    (j k : Pos I c.n m) :
    Commute (shiftReg A c x) (part (M.world.atPlace σ u v a) j k) := by
  rw [M.atPlace, part_thread]
  exact commute_run (fun i => M.oneMove_commute ..)

end Model

/-! ### Reindexing -/

section

variable (d : (ZMod n)ˣ)

theorem mark_rotate (b : I → ZMod n) (j : Pos I n m) :
    mark (rotate d b j) = b + d.val • mark j := rfl

theorem rotate_symm (b : I → ZMod n) :
    (rotate 1 b : Equiv.Perm (Pos I n m)).symm = rotate 1 (-b) := by
  refine Equiv.ext fun j => funext fun i => Prod.ext ?_ rfl
  change (1⁻¹ : (ZMod n)ˣ).val * ((j i).1 - b i) = -b i + 1 * (j i).1
  simp [sub_eq_add_neg, add_comm]

theorem twist_new (L : LogData K I) (b : I → ZMod n) (v : Bool) (i : I) (j k : Slot n m) :
    twist L v i (newSlot d b (!v) i j).1 (newSlot d b v i k).1 =
    beta L n v i * tateChar n (edge b v i) * tateChar n (d * (j.1 - k.1)) := by
  rw [twist, mul_assoc, ← AddChar.map_add_eq_mul, edge_sub]
  congr 2
  change vertex b (!v) i + d * j.1 - (vertex b v i + d * k.1) = _
  rw [Pi.sub_apply]; ring

theorem twist_gal (L : LogData K I) (σ : GK K) (v : Bool) (i : I) (j k : ZMod n) :
    (σ : GQ) (twist L v i j k) =
    beta L n v i * tateChar n (edge (L.kum n σ) v i) * tateChar n (modCyc n σ * (j - k)) := by
  rw [twist, map_mul, gal_beta, gal_tateChar]

omit [DecidableEq B] in
theorem part_reindexed {J R : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (M : Big J (Joint B c) R) (i j : J) :
    part (reindexed p v M) i j = part M (p (!v) i) (p v j) := rfl

end

namespace Model

variable [DecidableEq I] (M : Model A L c m)

theorem handleMatch [Fintype I] {L' : LogData K I} (M' : Model A L' c m)
    (d : (ZMod c.n)ˣ) (b : I → ZMod c.n) :
    HandleMatch M.world M'.world (A.gl d b) (relabel d b) := by
  refine ⟨A.gl d 0, A.gl d 0, ?_, ?_, A.read_mat _⟩
  all_goals simp [world, AffRep.mul_gl, relabel, mark_rotate, vertex]

theorem remarks_one (σ : GK K) (u : M.Param → ℂ) (v : Bool) (a : B) (i : I)
    (j k : Slot c.n m) :
    let p := newSlot (m := m) (modCyc c.n σ) (L.kum c.n σ)
    M.oneMove (conjHom σ) u v a i j k = M.oneMove refHom u v a i (p (!v) i j) (p v i k) := by
  simp only [oneMove, conjHom, RingHom.comp_apply, twist_new]
  rw [show ⇑((σ : GQ).toRingEquiv.toRingHom) = ⇑(σ : GQ) from rfl, twist_gal, gal_alpha]
  rfl

theorem remarks [Fintype I] (σ : GK K) :
    M.world.Remarks σ (A.gal L c.n σ) := by
  rw [AffRep.gal_apply]
  refine ⟨_, M.handleMatch M _ _, fun u hu => ⟨u, hu, fun v a => part_ext fun j k => ?_⟩⟩
  erw [part_reindexed, M.atPlace, part_thread]
  erw [M.atPlace refHom u v a, part_thread]
  exact congrArg run (funext fun i => M.remarks_one ..)

end Model

/-! ### Nonarchimedean integrality -/

section

variable {R Z : Type} [Fintype Z] [DecidableEq Z] [NormedField R] [IsUltrametricDist R]

theorem run_pCong [Fintype I] {x y : I → Matrix Z Z R} {t : ℕ}
    (h : ∀ i, PCong.Mat t (x i) (y i)) : PCong.Mat t (run x) (run y) :=
  run_rel _ (PCong.Mat.refl (by simp [Matrix.one_apply]; intros; split <;> simp))
    (fun _ _ _ _ => PCong.Mat.mul) h

theorem integral_reg (A : AffRep I B) (c : Config) {x : I → R} (hx : UnitBound x)
    (i j : Joint B c) :
    ‖shiftReg A c x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  change shiftReg A c ((integers R).subtype ∘ y) i j ∈ integers R
  rw [← map_reg]
  exact (shiftReg A c y i j).property

theorem integral_mat (A : AffRep I B) {x : I → R} (hx : UnitBound x) (i j : B) :
    ‖A.mat 1 x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  have h := A.map_mat_apply (integers R).subtype 1 y i j
  rw [map_one] at h
  change _ = A.mat 1 x i j at h
  rw [← h]
  exact (A.mat 1 y i j).property

theorem integral_gl (A : AffRep I B) {x : I → R} (hx : UnitBound x)
    {h : ℝ} (hh : 0 ≤ h) : GLBound h (A.gl 1 x) := by
  have h' := Real.one_le_exp hh
  constructor
  · exact fun _ _ => (integral_mat _ hx ..).trans h'
  · rw [A.inv_gl, inv_one, Units.val_one, one_smul]
    have hx' : UnitBound (-x) := fun i => (norm_neg _).trans_le (hx i)
    exact fun _ _ => (integral_mat _ hx' ..).trans h'

theorem Model.integral [DecidableEq I] [Fintype I] [CharZero R] [NeZero c.n]
    (M : Model A L c m) (σ : qbar →+* R) {u : M.Param → R} (hu : UnitBound u)
    (v : Bool) (a : B)
    (h : ∀ i, Cleared (integers R) M.d (σ (alpha L v i))⁻¹) :
    MatrixApprox.MatSmall 0 (M.world.atPlace σ u v a) := by
  rintro ⟨j,j'⟩ ⟨k,k'⟩
  change ‖part (M.world.atPlace σ u v a) j k j' k'‖ ≤ _
  rw [Real.exp_zero, M.atPlace, part_thread]
  let x (i : I) := M.oneMove σ u v a i (j i) (k i)
  have hx (i : I) : PCong.Mat 0 (x i) (x i) := by
    refine PCong.Mat.refl ?_
    exact Kernel.block_mem _ of_pow_mem_integers (fun _ => hu _) (h i)
      (by rw [← map_pow, twist_pow]) _ _
  exact (run_pCong hx j' k').1

end

/-! ### Splitting at a prime -/

namespace Split

open PBridge
open NormedSpace (exp)

variable {p : ℕ} [Fact p.Prime]

section
variable (s : L.Split p n) (σ : GK K)

theorem ell_small (i : I) : Small (s.ell i) := Small.of_bound (s.small i).le

theorem edge_small (v : Bool) (i : I) : Small (edge s.ell v i) := by
  cases v
  · exact (ell_small ..).neg
  · exact ell_small ..

include s in
theorem n_unit : ‖(n : ℂ_[p])⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.mpr s.coprime.symm, inv_one]

theorem inc_alpha (v : Bool) (i : I) :
    inc s σ (alpha L v i) = exp (edge s.ell v i) := by
  change s.tau ((σ : GQ) _) = _
  rw [gal_alpha]
  cases v <;> simp [alpha, edge, (ell_small s i).exp_neg, s.exp_ell]

theorem beta_eq (v : Bool) (i : I) :
    s.tau (beta L n v i) =
      exp (edge s.ell v i / n) * s.tau (tateChar n (edge s.shift v i)) := by
  have h : PBridge.Small (s.ell i / (n : ℂ_[p])) := by
    rw [div_eq_mul_inv]
    exact (ell_small s i).mul_right (n_unit s)
  cases v <;> simp [edge, beta, s.root, neg_div, h.exp_neg, AddChar.map_neg_eq_inv, mul_comm]

theorem inc_twist (v : Bool) (i : I) (j k : Slot n m) :
    inc s σ (twist L v i j.1 k.1) =
      s.tau (twist (LogData.zero K I) v i (new s σ (!v) i j).1 (new s σ v i k).1)
      * exp (edge s.ell v i / n) := by
  have he : edge (delta s σ) v i = edge s.shift v i + edge (L.kum n σ) v i := by
    cases v <;> simp [edge, delta, add_comm]
  change s.tau ((σ : GQ) _) = _
  unfold new
  rw [twist_gal, twist_new, zero_beta, one_mul, he, AddChar.map_add_eq_mul]
  simp only [map_mul, beta_eq]
  ac_rfl

theorem splitGauge_bound (v : Bool) : UnitBound (splitGauge s v) := by
  intro i
  cases v
  · exact (ell_small s i).neg.le_one
  · simp [splitGauge, vertex]

theorem splitGauge_step (v : Bool) :
    splitGauge s (!v) = splitGauge s v + -edge s.ell v := by
  rw [edge_sub, splitGauge, splitGauge]
  abel

end

variable (s : L.Split p c.n) (σ : GK K)

variable {M : Model A L c m} {N : Model A (LogData.zero K I) c m}
  {t : ℕ} [NeZero c.n]

theorem exists_target (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (u : M.Param → ℂ_[p]) :
    ∃ u', Target s M N t u u' := by
  apply N.exists_Q (N.factor_pos hd)
  intro v a i
  refine (Polynomial.natDegree_mul_le.trans_lt ?_).trans_le h
  exact Nat.add_lt_add (natDegree_pref _ ht) (natDegree_param _ hM _)

variable [DecidableEq I] {s : L.Split p c.n} {u : M.Param → ℂ_[p]} {u' : N.Param → ℂ_[p]}

theorem split_one (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    PCong.Mat t
      ((flow A c i).step (-edge s.ell v i) * M.oneMove (inc s σ) u v a i j k)
      (N.oneMove s.tau u' v a i (new s σ (!v) i j) (new s σ v i k)) := by
  rw [Model.oneMove, Model.oneMove, inc_alpha, zero_alpha, map_one, h]
  exact split_block (T := M.t) _ (n_unit s) (edge_small s v i) M.d t
    (fun _ => hu _) (inc_twist s σ v i j k)
    (by rw [← map_pow, twist_pow, inc_alpha]) j.2 k.2

variable [Fintype I]

theorem split_run (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (-edge s.ell v) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (N.world.atPlace s.tau u' v a) (relab s σ (!v) j) (relab s σ v k)) := by
  rw [M.atPlace, N.atPlace, part_thread, part_thread, ← run_step, ← run_mul]
  · exact run_pCong fun i => split_one σ hu h v a i (j i) (k i)
  · exact fun _ _ => M.oneMove_commute ..

theorem split_with_gauge (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (splitGauge s (!v)) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (reindexed (relab s σ) v (N.world.atPlace s.tau u' v a)) j k *
        shiftReg A c (splitGauge s v)) := by
  rw [splitGauge_step, reg_add, mul_assoc, part_reindexed, ← (N.reg_commute_part ..).eq]
  exact PCong.Mat.mul (PCong.Mat.refl (integral_reg A c (splitGauge_bound s v)))
    (split_run σ hu h v a j k)

end Split

open Split MatrixApprox

theorem small_parts {R J Z : Type} [Norm R] {t : ℝ} {M : Big J Z R}
    (h : ∀ j k, MatSmall t (part M j k)) : MatSmall t M := fun _ _ => h ..

theorem part_sub {R J Z : Type} [Sub R] (M N : Big J Z R) (j k : J) :
    part (M - N) j k = part M j k - part N j k := rfl

theorem Model.splits [NeZero c.n] [Fintype I] [DecidableEq I]
    (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    {t : ℕ} (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (hℓ : 0 ≤ c.ℓ) (hp : c.stepPrec M.H ≤ t) :
    Splits A L M.world N.world := by
  intro p _ s σ
  have he : (fun v : Bool => if v then 1 else A.gl 1 (-s.ell)) =
      fun v => A.gl 1 (splitGauge s v) := by
    funext v
    cases v <;> simp [splitGauge, vertex]
  rw [he, AffRep.gal_apply, A.mul_gl, one_mul, Units.val_one, one_smul]
  refine ⟨fun v => integral_gl A (splitGauge_bound s v) hℓ, ?_, relab s σ,
    M.handleMatch N _ (delta s σ), fun u hu => ?_⟩
  · simp [splitGauge, vertex, world]
  obtain ⟨u',hu'⟩ := exists_target s ht hM hd h u
  refine ⟨u', fun v a => small_parts fun j k => ?_⟩
  rw [part_sub, part_kron_mul, part_mul_kron]
  intro z z'
  rw [Matrix.sub_apply]
  exact (split_with_gauge σ hu hu' v a j k z z').2.trans (Real.exp_le_exp.mpr (neg_le_neg hp))

/-! ### Betti paths and ideal action -/

theorem exp_periodShift (l : ℂ) (b : ℤ) :
    Complex.exp (periodShift l b) = Complex.exp l := by
  rw [periodShift, Complex.exp_add, mul_comm tatePeriod, Complex.exp_int_mul, exp_tatePeriod,
      _root_.one_zpow, mul_one]

theorem path_inv (A : AffRep I B) (b : I → ℤ) :
    (path A b)⁻¹ = path A (-b) := by simp [path, A.inv_gl]

theorem cast_path (A : AffRep I B) (b : I → ℤ) (R : Type) [CommRing R] :
    glCast R (path A b) = A.gl 1 (fun i => (b i : R)) := by
  rw [glCast, path, A.map_gl, map_one]
  rfl

theorem jump_symm (b : I → ℤ) : (jump m n b).symm = jump m n (-b) := by
  simp [jump, rotate_symm]
  rfl

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem frame_diff (A : AffRep I B) (r : ZMod n → ℤ) (v : Bool) (j k : Pos I n m) :
    frame A r (!v) j * (frame A r v k)⁻¹ = path A (r ∘ mark j - r ∘ mark k) := by
  rw [frame, frame, path_inv]
  simp [path, AffRep.mul_gl, sub_eq_add_neg]

namespace Model

variable [Fintype I] [DecidableEq I] (M : Model A L c m)

theorem path_handle (b : I → ℤ) (j : Pos I c.n m) :
    M.world.handle true (jump m c.n b j) =
      glCast _ (path A b) * M.world.handle false j := by
  rw [cast_path]
  simp [world, jump, mark_rotate, AffRep.mul_gl]

theorem action (v : Bool) (b : I → ℤ) :
    M.world.action v (path A b) =
      A.gl 1 (fun i => periodShift (edge L.ell v i) (b i)) := by
  rw [World.action, cast_path, mul_inv_eq_iff_eq_mul]
  simp only [world, A.mul_gl, mul_one, one_mul, Units.val_one, one_smul,
    val_tatePeriodUnit, edge_sub]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, Pi.sub_apply]
  abel

theorem path_reg (v : Bool) (b : I → ℤ) :
    registerMat c (M.world.action v (path A b)).val =
      run (fun i => (flow A c i).step (periodShift (edge L.ell v i) (b i))) := by
  rw [M.action, run_step]
  rfl

theorem ideal (v : Bool) (b : I → ℤ) :
    M.world.ideal v (path A b) (jump m c.n b) =
      thread (fun i => pureSlot (flow A c i) (edge L.ell v i) (b i)) := by
  refine part_ext fun j k => ?_
  rw [part_thread]
  unfold pureSlot
  rw [run_smul, ← M.path_reg]
  change _ = (∏ i, if j i = jump m c.n b k i then (1:ℂ) else 0) • _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_const_one]
  simp only [← funext_iff]
  ext
  by_cases h : j = jump m c.n b k <;> simp [part, World.ideal, h]

theorem frames (v : Bool) (r : ZMod c.n → ℤ)
    (U : I → Matrix (Slot c.n m) (Slot c.n m) ℂ) (hU : ∀ i, coherent r (U i)) :
    ∃ V : Matrix (Pos I c.n m) (Pos I c.n m) ℂ,
    (∀ j k, V j k ≠ 0 →
      glCast _ (frame A r (!v) j * (frame A r v k)⁻¹) =
        M.world.handle (!v) j * (M.world.handle v k)⁻¹) ∧
    M.world.fromFrames v (frame A r) V =
      thread (fun i => localSlot (flow A c i) (edge L.ell v i) r (U i)) := by
  refine ⟨.of fun j k => ∏ i, U i (j i) (k i), ?_, ?_⟩
  · intro j k h
    rw [Matrix.of_apply, Finset.prod_ne_zero_iff] at h
    rw [frame_diff, cast_path]
    simp only [world, AffRep.inv_gl, AffRep.mul_gl, inv_one, mul_one, Units.val_one, one_smul]
    congr 1
    funext i
    rw [Pi.sub_apply, Int.cast_sub, ← sub_eq_add_neg, Pi.sub_apply]
    exact hU i _ _ (h i (Finset.mem_univ _))
  · refine part_ext fun j k => ?_
    rw [part_thread]
    unfold localSlot
    rw [run_smul]
    ext
    simp only [part, World.fromFrames, Matrix.of_apply, frame_diff, M.path_reg]
    rfl

end Model
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Localization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localization and path simulation in one slot

Peel the kernel: remove an exponential wave corresponding to one
logarithm. Under small integer shifts the peeled kernel is unchanged on
most columns, after a change of basis `V` depending on the variable.
Thus we may replace the kernel using an appropriate average up to a
low-rank error: even after transformation shift errors can be routed
through the indices of the boundary columns, paired with an evaluation
index and the register.

By Fourier averaging we can further replace by a short sum of waves,
up to a small analytic error that is still small after transformation.
Waves transform exactly to blocks on the corresponding paths. Finally
partition into residue intervals to perfectly frame the paths, up to a
second low-rank error.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Matrix MatrixApprox Fourier

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {n m K L R : ℕ}

theorem card_fringe (m L : ℕ) : Fintype.card {j : Fin m // fringe L j} ≤ 2 * L := by
  let f (j : Fin m) := if j.val < L then j.val else 2 * L - (m - j.val)
  have hf (j : Fin m) (h : fringe L j) : f j < 2 * L := by
    unfold fringe at h
    unfold f
    split <;> omega
  refine (Fintype.card_le_of_injective
    (fun (j : {j : Fin m // fringe L j}) => (⟨f j, hf j j.property⟩ : Fin (2 * L))) ?_).trans_eq
    (Fintype.card_fin _)
  rintro ⟨j,hj⟩ ⟨k,hk⟩ h
  have h' : f j = f k := congrArg Fin.val h
  apply Subtype.ext
  change j = k
  unfold fringe at hj hk
  unfold f at h'
  split_ifs at h' <;> omega

/-! ### Local coordinates on residues -/

theorem abs_digit (hR : 0 < R) (j : ZMod n) : |digit R j| < R := by
  have h : (0:ℤ) < R := by positivity
  rw [digit, abs_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.emod_lt_of_pos _ h

section

variable [NeZero n] [NeZero R]

theorem card_bad (K : ℕ) :
    Fintype.card {j : ZMod n // bad K R j} ≤ 2*K + 2*K * (n/R+1) := by
  rw [Fintype.card_subtype]
  unfold bad
  rw [Finset.filter_or]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (card_fringe n K)
    refine Fintype.card_le_of_injective
      (fun j => ⟨⟨j.val.val,j.val.val_lt⟩,j.property⟩) ?_
    intro i j h
    exact Subtype.ext (ZMod.val_injective n (congrArg (fun x => x.val.val) h))
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (card_fringe R K))
    let q (j : ZMod n) : Fin (n/R+1) := ⟨j.val / R, Nat.lt_succ_of_le
      (Nat.div_le_div_right j.val_lt.le)⟩
    suffices _ from (Fintype.card_le_of_injective
      (fun j => ((⟨_,j.property⟩, q j.val) : {i : Fin R // fringe K i} × Fin (n/R+1)))
      this).trans_eq (by simp)
    intro i j h
    have h₁ : i.val.val % R = j.val.val % R := congrArg (fun x => x.1.val.val) h
    have h₂ : i.val.val / R = j.val.val / R := congrArg (fun x => x.2.val) h
    refine Subtype.ext (ZMod.val_injective n ?_)
    rw [← Nat.mod_add_div i.val.val R, h₁, h₂, Nat.mod_add_div]

theorem digit_sub {j k : ZMod n} (hk : ¬ bad K R k) {b : ℤ} (hb : b ∈ band K)
    (h : j-k = b) : digit R j - digit R k = b := by
  simp only [bad, fringe, not_or, not_lt, not_le] at hk
  rw [Finset.mem_Icc] at hb
  have hval : (j.val:ℤ) = b + k.val := by
    have : j = ((b + k.val:ℤ):ZMod n) := by simp [sub_eq_iff_eq_add.mp h]
    rw [this, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
  rw [digit, hval, ← Int.add_emod_emod, digit, ← Int.natCast_mod, Int.emod_eq_of_lt]
    <;> omega

end

/-! ### Realization on all slots -/

open Complex (exp)
open Mobile (refHom)

theorem target_pow [NeZero n] (l : ℂ) (j k : ZMod n) :
    target l j k ^ n = exp l := by
  rw [target, mul_pow, ← map_pow, tateChar_pow, map_one, mul_one,
    ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem target_eq_iff [NeZero n] (l : ℂ) (j k : ZMod n) (b : ℤ) :
    target l j k = exp (periodShift l b / n) ↔ j-k = b := by
  have : exp (tatePeriod * b / n) = refHom (tateChar n b) := by
    rw [tateChar_intCast, map_zpow₀, show refHom (tateRoot n) = exp (tatePeriod / n) from
      coe_tateRoot n, ← Complex.exp_int_mul]
    ring_nf
  rw [target, periodShift, add_div, Complex.exp_add, this,
    mul_right_inj' (Complex.exp_ne_zero _), refHom.injective.eq_iff, (injective_tateChar n).eq_iff]

theorem weight_split (l : ℂ) (j k : ZMod n) (a : Fin n) :
    weight (target l j k) a =
      weight (target l j 0) a * refHom (tateChar n k)^a.val := by
  simp only [weight, target, sub_zero, AddChar.map_sub_eq_div, map_div₀]
  rw [← mul_div_assoc, inv_div, div_eq_mul_inv _ (exp _ * _), mul_pow]
  ring

variable (F : Flow Z)

theorem realize_sub (n : ℕ) (l : ℂ) (A B : Modes m) :
    flat (realize F n l A) - flat (realize F n l B) = flat (realize F n l (A-B)) := by
  ext; simp [flat, realize]

theorem rank_realize [NeZero n] (l : ℂ) {T : Type} [Fintype T]
    (A : Matrix (Fin m) T Entire) (B : Matrix T (Fin m) Entire) :
    LowRank ((n:ℝ) * Fintype.card T * Fintype.card Z) (flat (realize F n l (A*B))) := by
  let X := Matrix.of fun (i : Slot n m × Z) (q : Fin n × T × Z) =>
    weight (target l i.1.1 0) q.1 *
      F.eval (coord q.1) (A i.1.2 q.2.1) i.2 q.2.2
  let Y := Matrix.of fun (q : Fin n × T × Z) (j : Slot n m × Z) =>
    refHom (tateChar n j.1.1)^q.1.val *
      F.eval (coord q.1) (B q.2.1 j.1.2) q.2.2 j.2
  suffices flat (realize F n l (A*B)) = X * Y by
    rw [this]
    exact (LowRank.mul X Y).mono (by simp [mul_assoc])
  ext i j
  simp only [flat, of_apply, realize, transform_eq, Matrix.sum_apply, Matrix.mul_apply, map_sum,
    Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Fintype.sum_prod_type, X, Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split]
  ring

theorem small_realize [NeZero n] {l : ℂ} {A : Modes m} {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j, ‖ev x (A i j)‖ ≤ B)
    (he : Real.exp ‖l‖ * (B * F.evalCost) ≤ Real.exp h) :
    MatSmall h (flat (realize F n l A)) := by
  intro i j
  refine (norm_transform_le _ (Real.one_le_exp (norm_nonneg _)) (target_pow ..) ?_
    (fun x hx => hb x hx i.1.2 j.1.2) i.2 j.2).trans he
  rw [← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, ← norm_neg l]
  exact Complex.re_le_norm _

theorem path_wave [NeZero n] (l : ℂ) (b : ℤ) (j k : ZMod n) :
    transform F n (target l j k) (wave (periodShift l b)) =
      if j-k = b then F.step (periodShift l b) else 0 := by
  rw [transform_wave _ (by rw [target_pow, exp_periodShift])]
  simp only [target_eq_iff]

theorem realize_path [NeZero n] (l : ℂ) (b : ℤ) :
    realize F n l (pathKernel m l b) = pureSlot F l b := by
  funext j k
  have he : j = rot 1 b k ↔ j.1 - k.1 = b ∧ j.2 = k.2 := by
    simp [Prod.ext_iff, rot, sub_eq_iff_eq_add]
  by_cases h : j.2 = k.2 <;>
    simp [pureSlot, realize, pathKernel, he, h, path_wave, ite_smul]

theorem actual_apply (l : ℂ) (Q : Polynomial ℂ) (j k : Slot n m) :
    actual F n m l Q j k =
      block F n (exp l) Q (target l j.1 k.1) j.2 k.2 :=
  transform_kernel ..

/-! ### The rank correction -/

theorem atX_ext {A B : Modes m} (h : ∀ x, atX x A = atX x B) : A = B :=
  Matrix.ext fun i j => Entire.ext fun x => congrArg (fun M => M i j) (h x)

@[simp] theorem atX_modal (x : ℂ) (p : Polynomial ℂ) :
    atX x (modal m p) = V m (p.eval x) := by
  ext; simp [atX, modal, eval_cardinal, V]

theorem rank_fringe [NeZero n] (l : ℂ) {A : Modes m}
    (h : ∀ x i j, ¬ fringe L j → (atX x A * V m x) i j = 0) :
    LowRank ((n:ℝ) * (2*L) * Fintype.card Z) (flat (realize F n l A)) := by
  let B := A * modal m Polynomial.X
  let C := modal m (-Polynomial.X)
  have hz (i j : Fin m) (hj : ¬ fringe L j) : B i j = 0 := by
    refine Entire.ext fun x => ?_
    rw [map_zero]
    change atX x (A * modal m Polynomial.X) i j = 0
    rw [atX_mul, atX_modal, Polynomial.eval_X]
    exact h x i j hj
  have he : A = B * C := by
    exact atX_ext fun x => by simp [B, C, mul_assoc, V_inv]
  let e : {j : Fin m // fringe L j} → Fin m := Subtype.val
  have he' : A = (B.submatrix id e) * (C.submatrix e id) := by
    rw [he]
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fringe L)]
    suffices (∑ j : {j : Fin m // ¬ fringe L j}, B i j * C j k) = 0 by
      rw [this, add_zero]
      rfl
    exact Finset.sum_eq_zero fun j _ => by rw [hz i j j.property, zero_mul]
  rw [he']
  refine (rank_realize ..).mono ?_
  gcongr
  exact_mod_cast card_fringe m L

variable {E : ℝ}

section

variable (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ)

theorem ev_averaged (x : ℂ) (i j : Fin m) :
    ev x (averaged w l Q m i j) =
      exp (l*x) * average L w.w (fun y => peeled m l Q y i j) x := rfl

theorem atX_averaged (x : ℂ) :
    atX x (averaged w l Q m) =
      exp (l*x) • (∑ i ∈ Finset.range L, w.w i x • peeled m l Q (x + offset L i)) := by
  ext; simp [atX, ev_averaged, average, Matrix.sum_apply]

theorem atX_kernel (x : ℂ) :
    atX x (kernel m (exp l) Q) = exp (l*x) • peeled m l Q x := by
  rw [peeled, smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
  exact Matrix.ext fun _ _ => kernel_eval ..

theorem averaged_column (x : ℂ) (i j : Fin m) (hj : ¬ fringe L j) :
    (atX x (averaged w l Q m) * V m x) i j = (atX x (kernel m (exp l) Q) * V m x) i j := by
  rw [atX_averaged, atX_kernel, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
    Matrix.smul_apply]
  congr 1
  rw [Finset.sum_mul, Matrix.sum_apply]
  trans (∑ a ∈ Finset.range L, w.w a x) • (peeled m l Q x * V m x) i j
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_mul_assoc, Matrix.smul_apply, peeled_shift]
    have := abs_le.mp (offset_le ha)
    unfold fringe at hj
    constructor <;> omega
  · rw [w.total, one_smul]

end

/-! ### Short-wave kernels -/

theorem ev_waves (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) (i j : Fin m) (x : ℂ) :
    ev x (waves K l c i j) = exp (l*x) * ∑ b ∈ band K, c i j b * freq b x := by
  rw [waves, of_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_smul, ev_wave, periodShift, add_mul, Complex.exp_add, smul_eq_mul, freq]
    ring

theorem approx_waves (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B) :
    ∃ c : Fin m → Fin m → ℤ → ℂ, ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j,
      ‖ev x ((averaged w l Q m - waves K l c) i j)‖ ≤ Real.exp (‖l‖ * 2) * (B * E) := by
  choose p hp he using fun i j : Fin m => w.approx B _ (peeled_diff l Q i j)
    (fun x hx => hb x hx i j)
  choose c hc using hp
  refine ⟨c, fun x hx i j => ?_⟩
  rw [Matrix.sub_apply, map_sub, ev_averaged, ev_waves, ← mul_sub, ← hc, norm_mul,
      Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
    (he i j x hx) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr

theorem near_waves [NeZero n] (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ c, Near ((n:ℝ) * (2*L) * Fintype.card Z) h
      (flat (actual F n m l Q)) (flat (realize F n l (waves K l c))) := by
  obtain ⟨c,hc⟩ := approx_waves w l Q hb
  refine ⟨c, (Near.of_corrected
    (C := flat (realize F n l (averaged w l Q m))) ?_ ?_).symm⟩
  · rw [← neg_sub, realize_sub]
    exact (small_realize F hc he).neg
  · rw [actual, realize_sub]
    apply rank_fringe
    intro x i j hj
    have hsub (A B : Modes m) : atX x (A-B) = atX x A - atX x B := by
      ext; simp [atX]
    rw [hsub, sub_mul, Matrix.sub_apply, averaged_column _ _ _ _ _ _ hj, sub_self]

/-! ### Frame the waves -/

theorem coherent_coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    coherent (digit R) (coeffMat (n := n) K R c) := by
  intro j k h
  rw [coeffMat, Matrix.of_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hb
  next he => rw [← Int.cast_sub, he.2, he.1]
  next => contradiction

theorem on_frame [NeZero n] [NeZero R] (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ)
    (j k : Slot n m) (hk : ¬ bad K R k.1) :
    realize F n l (waves K l c) j k =
      localSlot F l (digit R) (coeffMat K R c) j k := by
  rw [realize, waves, Matrix.of_apply, map_sum,
      localSlot, coeffMat, Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, path_wave]
  by_cases h : j.1 - k.1 = b
  · simp [h, digit_sub hk hb h]
  · simp [h]

theorem bad_le [NeZero n] [NeZero R] (hR : R ≤ n)
    {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R) :
    (Fintype.card {j : ZMod n // bad K R j} : ℝ) ≤ e * n := by
  rw [← mul_le_mul_iff_left₀ (by exact_mod_cast NeZero.pos R : (0:ℝ) < R)]
  calc
    _ ≤ 6 * (K:ℝ) * n := by
      norm_cast
      calc
        _ ≤ (2*K + 2*K * (n/R+1)) * R := by gcongr; exact card_bad K
        _ = 2*K * (2*R + n/R*R) := by ring
        _ ≤ 2*K * (2*n + n) := by gcongr; exact Nat.div_mul_le_self _ _
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)

theorem lowRank_cut [NeZero n] [NeZero R] (hR : R ≤ n) {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R)
    (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) :
    LowRank (e * Fintype.card (Slot n m × Z))
      (flat (realize F n l (waves K l c)) -
        flat (localSlot F l (digit R) (coeffMat K R c))) := by
  refine (LowRank.of_cols (fun k => bad K R k.1.1) ?_).mono ?_
  · rintro ⟨j,z⟩ ⟨k,z'⟩ h
    rw [Matrix.sub_apply, flat, flat, Matrix.of_apply, Matrix.of_apply, on_frame _ _ _ _ _ h,
      sub_self]
  · let f : {k : Slot n m × Z // bad K R k.1.1} ≃ ({j : ZMod n // bad K R j} × Fin m) × Z :=
      { toFun := fun ⟨((j,i),z), h⟩ => ((⟨j,h⟩,i),z)
        invFun := fun ((⟨j,h⟩,i),z) => ⟨((j,i),z),h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr f]
    simp only [Slot, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← mul_assoc]
    gcongr
    exact bad_le hR hK

/-- At unit parameters (peeled norm bound `B`, which here can be
arbitrary), the arithmetic matrix in one slot is approximately
framed by small translations. -/
theorem localization [NeZero n] [NeZero R] (w : Averager L K E)
    (l : ℂ) (Q : Polynomial ℂ) {B h e : ℝ} (hR : R ≤ n)
    (hL : 4 * (L:ℝ) ≤ e * m) (hK : 12 * (K:ℝ) ≤ e * R)
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ U, coherent (digit R) U ∧
      Near (e * Fintype.card (Slot n m × Z)) h
        (flat (actual F n m l Q)) (flat (localSlot F l (digit R) U)) := by
  obtain ⟨c,hc⟩ := near_waves F (n := n) w l Q hb he
  refine ⟨_, coherent_coeffMat K R c, (hc.trans_lowRank
    (lowRank_cut F hR (e := e/2) (by linarith) l c)).mono ?_ le_rfl⟩
  rw [← sub_nonneg]
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul]
  linear_combination (n:ℝ) * (Fintype.card Z : ℝ) / 2 * hL

/-! ### Kernel estimates and simulation of a prescribed path -/

local notation "ex" => Real.exp

theorem expPoly_error (t : ℕ) (a z : ℂ) :
    ‖(expPoly t a).eval z - exp (a*z)‖ ≤ ex (-t + 4*‖a*z‖) := by
  let f (j : ℕ) := if j < t then (a*z)^j / j.factorial else 0
  have hp : HasSum f ((expPoly t a).eval z) := by
    suffices (expPoly t a).eval z = ∑ j ∈ Finset.range t, f j by
      rw [this]
      exact hasSum_sum_of_ne_finset_zero (fun _ hj => ite_eq_right (mt Finset.mem_range.mpr hj))
    rw [expPoly, eval_pref]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f
    rw [ite_eq_left (Finset.mem_range.mp hj), mul_pow]
    ring
  rw [Complex.exp_eq_exp_ℂ, Real.exp_add, Real.exp_eq_exp_ℝ]
  refine (hp.sub (NormedSpace.expSeries_div_hasSum_exp (a*z))).norm_le_of_bounded
    ((NormedSpace.expSeries_div_hasSum_exp (4*‖a*z‖)).mul_left (NormedSpace.exp (-(t:ℝ))))
    (fun j => ?_)
  rw [← Real.exp_eq_exp_ℝ]
  unfold f
  split
  · rw [sub_self, norm_zero]; positivity
  next h =>
    rw [zero_sub, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      mul_pow (4:ℝ), ← mul_div_assoc, ← mul_assoc]
    gcongr
    refine le_mul_of_one_le_left (by positivity) ?_
    have h1 : ex 1 ≤ 4 := by
      have h' : ex (1/2) ≤ 2 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one,
      ← mul_one (t:ℝ), Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 t).trans
      (pow_le_pow_right₀ (by norm_num) (not_lt.mp h))

variable {x α : ℂ}

theorem norm_node (hx : ‖x‖ ≤ m) (j : Fin m) :
    ‖x+j.val‖ ≤ 2 * m := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_natCast, two_mul]
  exact add_le_add hx (by exact_mod_cast j.isLt.le)

theorem small_V (hx : ‖x‖ ≤ m) : MatSmall (6*m) (V m x) := by
  intro i j
  exact (norm_cardinal i _).trans (Real.exp_le_exp.mpr (by linarith [norm_node hx j]))

theorem norm_eigenPow {s : ℝ} (hs : 0 ≤ s) (hα : ‖α⁻¹‖ ≤ ex s) (j : Fin m) :
    ‖α⁻¹ ^ j.val‖ ≤ ex (m*s) := by
  rw [norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hα _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hs) j.isLt.le)

theorem dataset_error (hx : ‖x‖ ≤ m) {Q : Polynomial ℂ} {y : ℂ} {a : ℝ}
    (h : ∀ j : Fin m, ‖eig α Q x j - y‖ ≤ ex a) :
    MatSmall (a + 13*m) (dataset m α Q x - y • 1) := by
  intro i k
  rw [dataset_sub]
  refine (norm_sum_le_exp (fun j => norm_mul_le_exp
    (norm_mul_le_exp (small_V hx i j) (h j))
    (small_V ((norm_neg _).trans_le hx) j k))).trans ?_
  rw [Fintype.card_fin, Real.exp_le_exp]
  linarith [Real.log_le_self (show (0:ℝ) ≤ m by positivity)]

theorem small_dataset {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hα : ‖α⁻¹‖ ≤ ex s) (hd : (d:ℝ) ≤ ex A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (A + 3*t + (17+s)*m) (dataset m α (param d p) x) := by
  let a := m*s + (A + ((t:ℝ) + (0 + 2*(2*m + t))))
  rw [show A + 3*t + (17+s)*m = a + 13*m by unfold a; ring]
  rw [← sub_zero (dataset _ _ _ _), ← zero_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
  apply dataset_error hx
  intro j
  rw [eig, sub_zero, param, Polynomial.eval_mul, Polynomial.eval_C]
  apply norm_mul_le_exp (norm_eigenPow hs hα j)
  apply norm_mul_le_exp ((Complex.norm_natCast d).trans_le hd)
  refine (norm_interp_eval (a := 0) (fun i => by simpa using hp i) _).trans ?_
  gcongr
  exact norm_node hx j

theorem norm_exp_inv {s : ℝ} {l : ℂ} (hl : ‖l‖ ≤ s) : ‖(exp l)⁻¹‖ ≤ ex s := by
  rw [← Complex.exp_neg]
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hl))

theorem small_peeled {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ}
    {l : ℂ} (hl : ‖l‖ ≤ s) (hd : (d:ℝ) ≤ ex A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (s*m + (A + 3*t + (17+s)*m)) (peeled m l (param d p) x) := by
  intro i j
  rw [peeled, Matrix.smul_apply, smul_eq_mul]
  have hs : 0 ≤ s := (norm_nonneg _).trans hl
  refine norm_mul_le_exp ?_ (small_dataset hs (norm_exp_inv hl) hd hp hx i j)
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, norm_neg, Real.exp_le_exp]
  gcongr

theorem small_block [NeZero n] {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ ex m)
    (hα : ‖α⁻¹‖ ≤ ex s) {y : ℂ} (hy : y^n = α) (hd : (d:ℝ) ≤ ex A)
    (hp : Mobile.UnitBound p) (i j : Fin m) :
    MatSmall (s + ((A + 3*t + (17+s)*m) + m)) (block F n α (param d p) y i j) := by
  rw [← transform_kernel]
  intro z z'
  refine (norm_transform_le F (Real.one_le_exp hs) hy hα (fun x hx => by
      rw [kernel_eval]
      exact small_dataset hs hα hd hp (hx.trans hm) i j) z z').trans ?_
  rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
  gcongr

theorem eig_error {s : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hx : ‖x‖ ≤ m) (t : ℕ) (j : Fin m) :
    ‖eig (exp a) (expPoly t a) x j - exp (a*x)‖ ≤ ex (-t + 9*s*m) := by
  have h : exp (a*x) = (exp a)⁻¹ ^ j.val * exp (a*(x+j.val)) := by
    rw [mul_add, Complex.exp_add, mul_comm a (j.val:ℂ), Complex.exp_nat_mul,
      inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  rw [eig, h, ← mul_sub]
  have hs := (norm_nonneg _).trans ha
  rw [show -t + 9*s*m = m*s + (-t + 4*(s*(2*m))) by ring]
  refine norm_mul_le_exp (norm_eigenPow hs (norm_exp_inv ha) j)
    ((expPoly_error ..).trans ?_)
  rw [norm_mul]
  gcongr
  exact norm_node hx _

theorem ev_pathKernel (l : ℂ) (b : ℤ) (x : ℂ) (i j : Fin m) :
    ev x (pathKernel m l b i j) = (exp (periodShift l b * x) • (1 : Matrix _ _ ℂ)) i j := by
  by_cases h : i = j <;> simp [h, pathKernel]

/-- Simulate the path of winding `b` in one coordinate using suitable kernel parameters. -/
theorem good_path [NeZero n] {s : ℝ} {l : ℂ} {b : ℤ} (hl : ‖l‖ ≤ s)
    (hb : ‖periodShift l b‖ ≤ s) (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ ex m) (t : ℕ) :
    Near 0 (s + ((-t + 9*s*m + 13*m) + m))
      (flat (actual F n m l (expPoly t (periodShift l b)))) (flat (pureSlot F l b)) := by
  apply MatSmall.near
  rw [actual, ← realize_path, realize_sub]
  refine small_realize (B := ex (-t + 9*s*m + 13*m)) F ?_ ?_
  · intro x hx i j
    rw [Matrix.sub_apply, map_sub, kernel_eval, ev_pathKernel,
      ← exp_periodShift l b, ← Matrix.sub_apply]
    exact dataset_error (hx.trans hm) (eig_error hb (hx.trans hm) t) i j
  · rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
    have : 0 ≤ F.evalCost := zero_le_one.trans F.evalCost_ge
    gcongr

theorem small_step {s D : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hc : F.evalCost ≤ ex D) :
    MatSmall (s*2 + D) (F.step a) := by
  have : F.step a = F.eval 0 (wave a) := by simp [Flow.eval_wave]
  rw [this]
  intro i j
  rw [Real.exp_add]
  refine (F.norm_eval_le (b := ex (s*2)) (by simp) ?_ i j).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  intro y hy
  rw [ev_wave]
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  exact (Complex.norm_exp_le_exp_norm _).trans (by rw [norm_mul]; gcongr)

theorem small_path {s D : ℝ} {l : ℂ} {b : ℤ} (hb : ‖periodShift l b‖ ≤ s)
    (hc : F.evalCost ≤ ex D) :
    MatSmall (s*2 + D) (flat (pureSlot (n := n) (m := m) F l b)) := by
  intro i j
  rw [flat, Matrix.of_apply, pureSlot]
  split
  · rw [one_smul]; exact small_step F hb hc _ _
  · simp [(Real.exp_pos _).le]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Certification
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Threading and certifying torus models

Here we lift relative-rank and error estimates from each slot to
the full move, and isolate sufficient scale inequalities to certify
a model (`Model.Criteria.ready`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix MatrixApprox

/-! ### Threading estimates -/

namespace Thread

open scoped Kronecker

variable {I J Z : Type}

variable [DecidableEq I]

variable [Fintype I] [DecidableEq J]

theorem part_lift (i : I) (A : Blocks J Z ℂ) (j k : I → J) :
    part (lift i A) j k = if ∀ t, t ≠ i → j t = k t then A (j i) (k i) else 0 := by
  ext z z'
  change (1 : Matrix (Idle i J) (Idle i J) ℂ) (fun t => j t) (fun t => k t)
      * A (j i) (k i) z z' = _
  rw [Matrix.one_apply]
  simp only [funext_iff, Subtype.forall]
  split <;> simp

theorem small_lift (i : I) {A : Blocks J Z ℂ} {a : ℝ} (h : MatSmall a (flat A)) :
    MatSmall a (lift i A) := by
  unfold lift
  apply MatSmall.submatrix
  exact (MatSmall.one.kronecker h).mono (zero_add a).le

variable [Fintype J] [Fintype Z]

theorem near_lift (i : I) {A B : Blocks J Z ℂ} {a r : ℝ}
    (h : Near (r * Fintype.card (J × Z)) a (flat A) (flat B)) :
    Near (r * Fintype.card ((I → J) × Z)) a (lift i A) (lift i B) := by
  unfold lift
  apply Near.submatrix
  refine (h.kronecker_left MatSmall.one).mono ?_ (zero_add a).le
  rw [Fintype.card_congr (unpair i), Fintype.card_prod (α := Idle i J), Nat.cast_mul]
  exact (mul_left_comm ..).le

variable [DecidableEq Z]

theorem part_partial (A : I → Blocks J Z ℂ) {l : List I} (hl : l.Nodup)
    (j k : I → J) :
    part (l.map (fun i => lift i (A i))).prod j k =
      if ∀ t, t ∉ l → j t = k t then
        (l.map (fun i => A i (j i) (k i))).prod else 0 := by
  induction l generalizing j with
  | nil =>
    ext
    simp [part, ← funext_iff, Matrix.one_apply]
    by_cases h : j = k <;> simp [h, Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let m : I → J := Function.update j i (k i)
    have hmi : m i = k i := Function.update_self ..
    have hm (t) (h : t ≠ i) : j t = m t := (Function.update_of_ne h _ _).symm
    rw [List.map_cons, List.prod_cons, part_mul, Finset.sum_eq_single m]
    · have hu : (∀ t, t ∉ l → m t = k t) ↔ (∀ t, t ∉ i::l → j t = k t) := by
        simp only [List.mem_cons, not_or]
        constructor
        · exact fun h t ht => (hm t ht.1).trans (h t ht.2)
        · intro h t ht
          by_cases he : t = i
          · simpa [he] using hmi
          · exact (hm t he).symm.trans (h t ⟨he,ht⟩)
      have hv : l.map (fun t => A t (m t) (k t)) = l.map (fun t => A t (j t) (k t)) := by
        refine List.map_congr_left fun t ht => ?_
        rw [hm t (by rintro rfl; contradiction)]
      simp only [part_lift, ite_eq_left hm, hmi, ih hl, hu, hv, List.map_cons, List.prod_cons]
      split
      · rfl
      · exact mul_zero _
    · intro x _ hx
      rw [part_lift, ih hl]
      split
      next h =>
        rw [ite_eq_right, mul_zero]
        intro h'
        apply hx
        funext t
        by_cases he : t = i
        · subst t; exact (h' i hi).trans hmi.symm
        · exact (h t he).symm.trans (hm t he)
      next => exact zero_mul _
    · simp

theorem lift_thread (A : I → Blocks J Z ℂ) :
    run (fun i => lift i (A i)) = thread A := by
  refine part_ext fun j k => ?_
  rw [part_thread, run, part_partial A (Finset.nodup_toList _), ite_eq_left (by simp)]
  rfl

variable {A B : I → Blocks J Z ℂ} {a r D p : ℝ}

theorem small (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) :
    MatSmall (loss I a D) (thread A) := by
  rw [← lift_thread, run]
  refine (MatSmall.list_prod (fun i _ => small_lift i (ha i))).mono ?_
  rw [Finset.length_toList, Finset.card_univ, loss]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem near (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D) (hd : 0 ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) (ha0 : 0 ≤ a) (hp : 0 ≤ p)
    (h : ∀ i, Near (r * Fintype.card (J × Z)) (-(p + loss I a D)) (flat (A i)) (flat (B i))) :
    Near ((Fintype.card I * r) * Fintype.card ((I → J) × Z)) (-p) (thread A) (thread B) := by
  rw [← lift_thread, ← lift_thread, run, run]
  have hc : 0 ≤ a + (p + loss I a D) := by unfold loss; positivity
  refine (Near.list_prod hc
    (fun i _ => (near_lift i (h i)).mono le_rfl (by linarith))
    (fun i _ => small_lift i (ha i))).mono ?_ ?_
  · rw [Finset.length_toList, Finset.card_univ, mul_assoc]
  · rw [Finset.length_toList, Finset.card_univ, loss]
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end Thread

open Real (exp)

variable {I B : Type} [Fintype B] [DecidableEq B]
    {K : IntermediateField ℚ ℂ} {A : AffRep I B} {L : LogData K I}
    {c : Config} {m : ℕ}

/-! ### Certification inequalities -/

namespace Model

variable [Fintype I] [DecidableEq I]

section
variable (M : Model A L c m)

omit [Fintype I] in
theorem oneMove_ref (u : M.Param → ℂ) (v : Bool) (a : B) (i : I) :
    M.oneMove refHom u v a i =
      Kernel.actual (flow A c i) c.n m (edge L.ell v i) (M.Q u v a i) := by
  funext j k
  rw [oneMove, Kernel.actual_apply, ref_alpha, twist, map_mul, ref_beta]
  rfl

end

namespace Criteria

variable {M : Model A L c m} [NeZero c.n] {C : Cover} {b : ℝ} (h : M.Criteria C b)
include h

/-! ### Height -/

theorem small_slot (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u)
    (v : Bool) (a : B) (i : I) :
    MatSmall (M.slotCost b) (flat (M.oneMove σ u v a i)) := by
  intro j k
  rw [flat, of_apply, oneMove, Q]
  exact Kernel.small_block _ (by positivity : 0 ≤ (c.s:ℝ)) h.hm (h.eval i)
    (h.fixed.alphaBound σ v i) (by rw [← map_pow, twist_pow]) h.factor
    (fun _ => hu _) _ _ _ _

theorem arch (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) :
    MatSmall M.H (M.world.atPlace σ u v a) := by
  rw [M.atPlace]
  exact (Thread.small h.dim (h.small_slot σ hu v a)).mono h.charge

theorem H_nonneg : 0 ≤ M.H := h.goodPrec.trans h.lower

open Arith in
theorem valid : M.world.Valid where
  P_bound := h.fixed.P
  reader := A.read_mat _
  H_ge := h.lower
  height := by
    refine ⟨_, Emb.light_arch M.H, fun v => v.arch_nonneg h.H_nonneg, (Emb.mean_arch _).le,
      fun v u hu p a => ?_⟩
    unfold Emb.arch
    split
    next he =>
      rcases v with ⟨base,σ⟩
      change base = none at he
      subst base
      exact h.arch _ hu _ _
    next he =>
      have := completedAt.isUltrametricDist he
      exact M.integral _ hu _ _ (fun i => h.den.cleared ..)

/-! ### Good behavior -/

theorem exists_probeParam :
    ∃ u, ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i) :=
  M.exists_Q (M.factor_pos h.den.pos) _ (fun _ _ _ => natDegree_pref _ h.ht)

theorem near_probe {u : M.Param → ℂ}
    (hu : ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i)) (v : Bool) (a : B) :
    let w := probeWind A v a
    Near (c.moveRank B (Pos I c.n m)) (-c.goodPrec) (M.world.atPlace refHom u v a)
      (M.world.ideal v (path A w) (jump m c.n w)) := by
  dsimp only
  rw [M.ideal, M.atPlace]
  refine (Thread.near (r := 0) (a := (c.s:ℝ)*2 + m) h.dim (by positivity)
    (fun i => Kernel.small_path _ (h.fixed.probeLog_le v a i) (h.eval i))
    (by positivity) h.goodPrec ?_).symm.mono ?_ le_rfl
  · intro i
    rw [zero_mul, M.oneMove_ref, hu]
    exact (Kernel.good_path _ (h.fixed.ell v i) (h.fixed.probeLog_le v a i) h.hm (h.eval i)
      M.t).symm.mono le_rfl (by linarith [h.goodCost])
  · rw [mul_zero, zero_mul, Config.moveRank, Config.rankRatio]
    positivity

theorem good : M.world.Good := by
  obtain ⟨u,hu⟩ := h.exists_probeParam
  refine ⟨probePath A, fun a => jump m c.n (A.probe a), u, h.fixed.probe, h.fixed.probeReads,
    fun a j => M.path_handle _ j, h.near_probe hu false, fun a => ?_⟩
  rw [probePath, path_inv, jump_symm]
  exact h.near_probe hu true a

/-! ### Localization -/

open Kernel

theorem frame_bound (v : Bool) (j : Pos I c.n m) :
    GLBound c.frameBound (frame A (digit C.width) v j) := by
  apply h.fixed.frame
  intro i
  exact le_trans (by exact_mod_cast (abs_digit h.cover.width_pos _).le) h.cover.width_le

theorem local_slot {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) (i : I) :
    ∃ U, coherent (digit C.width) U ∧
      Near (C.rank * Fintype.card (Slot c.n m × Joint B c))
        (-(c.stepPrec M.H + Thread.loss I (M.slotCost b) m))
        (flat (M.oneMove refHom u v a i))
        (flat (localSlot (flow A c i) (edge L.ell v i) (digit C.width) U)) := by
  obtain ⟨w⟩ := h.cover.averaging
  have : NeZero C.width := ⟨h.cover.width_pos.ne'⟩
  rw [M.oneMove_ref]
  have he := h.fixed.ell v i
  refine localization (B := exp (M.peelCost b)) _ w _ _ h.cover.level h.cover.rankLen
    h.cover.rankFreq (fun x hx => ?_) ?_
  · unfold Q
    exact small_peeled he h.factor (fun _ => hu _) (hx.trans h.cover.len)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.eval i) (by positivity)) (by positivity)).trans ?_
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [h.localCost]

theorem localizes : M.world.Localizes := by
  intro u hu
  refine ⟨_, h.frame_bound, fun v a => ?_⟩
  choose U hU hnear using h.local_slot hu v a
  obtain ⟨V,hV,hf⟩ := M.frames v _ U hU
  refine ⟨V, hV, ?_⟩
  erw [hf, M.atPlace]
  refine (Thread.near h.dim (by positivity) (h.small_slot refHom hu v a) ?_ ?_
    hnear).mono (mul_le_mul_of_nonneg_right h.cover.rank (by positivity)) le_rfl
  · have := h.nonneg
    unfold slotCost
    positivity
  · exact mul_nonneg (Real.exp_pos _).le h.H_nonneg

theorem ready : Ready A L M.world where
  period := rfl
  height := h.upper
  valid := h.valid
  good := h.good
  localizes := h.localizes
  remarks := M.remarks

theorem worlds {N : Model A (LogData.zero K I) c m} {b' : ℝ}
    (h' : N.Criteria C b')
    (hpos : (Fintype.card (Pos I c.n m) : ℝ) ≤ exp c.ℓ)
    (hℓ : 0 ≤ c.ℓ)
    (ht : c.stepPrec M.H + 1 + M.t ≤ N.t) :
    HasWorlds A L c := by
  have : NeZero m := by
    have : 2 ≤ m := by exact_mod_cast h.hm
    exact ⟨by omega⟩
  refine ⟨Pos I c.n m, inferInstance, inferInstance, inferInstance, hpos,
    M.world, N.world, h.ready, h'.ready, ?_⟩
  refine M.splits N (t := ⌊c.stepPrec M.H⌋₊ + 1) (Nat.succ_pos _)
    h.ht h'.den.pos ?_ hℓ ?_
  · have hs : 0 ≤ c.stepPrec M.H := mul_nonneg (Real.exp_pos _).le h.H_nonneg
    exact_mod_cast (add_le_add (add_le_add (Nat.floor_le hs) le_rfl) le_rfl).trans ht
  · push_cast
    exact (Nat.lt_floor_add_one _).le

end Criteria
end Model

/-! ### Fixed estimates -/

open Arith Filter

variable (A L)

theorem exists_den [Finite I] : ∃ d, Den L d := by
  obtain ⟨d,hd,-,hd'⟩ := exists_nat_denom
    (Set.finite_range fun x : Bool × I => (alpha L x.1 x.2)⁻¹)
  refine ⟨d, hd, ?_⟩
  intro F _ _ σ v i
  have h := (hd' (v,i)).map σ.toIntAlgHom
  change IsIntegral ℤ (σ (d * (alpha L v i)⁻¹)) at h
  rw [map_mul, map_natCast, map_inv₀] at h
  exact abv_le_one_of_isIntegral (w := NormedField.toAbsoluteValue F)
    (fun x y => IsUltrametricDist.norm_add_le_max x y) h

theorem reads_det : (reads A.reader (probePath A)).det ≠ 0 := by
  let T : Matrix B B ℤ := .of fun a i => A.mat 1 (A.probe a) A.reader i
  change ((Int.castRingHom ℂ).mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr A.probe_det

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
private theorem eventually_eval (p : MvPolynomial I ℤ) :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      ‖MvPolynomial.eval b p‖ ≤ exp (s^200) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖p‖,
    eventually_ge_atTop ((p.totalDegree:ℝ) + 1)] with s hs hp hd b hb
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hb' (i : I) : ‖b i‖ ≤ exp (s^110) := by simpa [Int.norm_eq_abs] using hb i
  calc
    _ ≤ ‖p‖ * exp (s^110) ^ p.totalDegree :=
      MvPolynomial.norm_eval_le_pow (Real.one_le_exp (by positivity)) hb' _
    _ ≤ exp (s^110) * exp (s^110) ^ p.totalDegree := by
      rw [← pow_one s] at hp
      gcongr
      exact hp.trans ((pow_le_pow_right₀ hs (by decide : 1 ≤ 110)).trans (by
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    _ ≤ exp (s^200) := by
      rw [mul_comm, ← pow_succ, ← Real.exp_nat_mul, Nat.cast_add_one, Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hs (by decide)

theorem eventually_frame :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      GLBound (s^200) (path A b) := by
  have h : ∀ᶠ s : ℝ in atTop, ∀ (i j : B) (b : I → ℤ),
      (∀ k, |(b k : ℝ)| ≤ exp (s^110)) → ‖A.mat 1 b i j‖ ≤ exp (s^200) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_eval (A.mat 1 MvPolynomial.X i j)] with s hs b hb
    simpa [A.map_mat_apply] using hs b hb
  filter_upwards [h] with s hs b hb
  refine ⟨fun i j => hs i j b hb, fun i j => ?_⟩
  rw [path_inv]
  exact hs i j (-b) fun k => by simpa using hb k

theorem eventually_fixed [Finite I] : ∀ᶠ s : ℝ in atTop, Fixed A L s := by
  have he (a : ℝ) : ∀ᶠ s : ℝ in atTop, a ≤ exp s :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hg {F : Type} [CommRing F] [Norm F] (g : GL B F) :
      ∀ᶠ s : ℝ in atTop, GLBound s g := by
    unfold GLBound
    simp only [eventually_and, eventually_all]
    exact ⟨fun _ _ => he _, fun _ _ => he _⟩
  have hm : ∀ᶠ s : ℝ in atTop, MatSmall s (reads A.reader (probePath A))⁻¹ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => he _
  have hell : ∀ᶠ s : ℝ in atTop, ∀ v i, ‖edge L.ell v i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hl : ∀ᶠ s : ℝ in atTop, ∀ v a i, ‖probeLog A L v a i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_ge_atTop _
  have ha : ∀ᶠ s : ℝ in atTop, ∀ v i (σ : qbar →+* ℂ), ‖(σ (alpha L v i))⁻¹‖ ≤ exp s := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => ?_
    exact (eventually_ge_atTop _).mono fun s hs σ => by
      rw [← map_inv₀]
      exact (norm_map_le _ _).trans (Real.exp_le_exp.mpr hs)
  have hp : ∀ᶠ s : ℝ in atTop, ∀ v, GLBound s (A.gl tatePeriodUnit (vertex L.ell v)) :=
    eventually_all.mpr fun _ => hg _
  have ht : ∀ᶠ s : ℝ in atTop, ∀ a, GLBound s (probePath A a) :=
    eventually_all.mpr fun _ => hg _
  filter_upwards [hm, hell, hl, ha, hp, ht, eventually_frame A] with s hm hell hl ha hp ht hf
  exact ⟨hell, fun σ v i => ha v i σ, hp, ht, hl, ⟨_, hm,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (reads_det A))⟩, hf⟩

/-! ### Two costs -/

open Real (log)

theorem log_scale {n m t r d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {X : ℝ} (hx : 1 ≤ X) (hm : m ≤ t) (ht : 0 < t)
    (hxn : log n ≤ X) (hxd : log d ≤ X) (hxr : log r ≤ X) :
    log (Kernel.scale n m t r d) ≤ 99 * X * t := by
  have hx0 := zero_le_one.trans hx
  have h (j : ℕ) (hj : j ≤ t) : log (binDen n j r) ≤ 16 * X * t := by
    refine (binDen.log_le hn j r).trans ?_
    calc
      _ ≤ 2 * j * X + 7 * j * (X + X) := by gcongr
      _ = 16 * X * j := by ring
      _ ≤ _ := by gcongr
  have p := binDen.pos hn m r
  have q := binDen.pos hn t r
  unfold Kernel.scale
  push_cast
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
  have hm' : (m:ℝ) * log d ≤ t * X :=
    (mul_le_mul_of_nonneg_left hxd (by positivity)).trans (by gcongr)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  linarith [h m hm, h t le_rfl, show X ≤ X * t by exact le_mul_of_one_le_right hx0 ht']

theorem log_joint (B : Type) [Fintype B] [DecidableEq B] (c : Config) (hk : 0 < c.k) :
    log (Fintype.card (Joint B c)) ≤
      (3 * Fintype.card B) * (log (200 * Fintype.card B + 1) + log c.k) := by
  have hk' : 1 ≤ (c.k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ log (((c.D B:ℝ)+1)^Fintype.card (B ⊕ B ⊕ B)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast PolyAction.Mon.card_le (B ⊕ B ⊕ B) (c.D B)
    _ ≤ _ := by
      rw [Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      simp only [Config.D, Fintype.card_sum]
      push_cast
      rw [show (Fintype.card B:ℝ) + (_ + _) = 3 * Fintype.card B by ring]
      gcongr
      rw [add_mul, one_mul]
      gcongr

theorem evalCost_change [DecidableEq I] (i : I) (ℓ : ℝ) :
    (flow A {c with ℓ} i).evalCost = (flow A c i).evalCost := rfl

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Torus_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Torus world theorem

This file completes the construction by allocating scales, with
generous slack in the exponential factors. The order is:

* fix the logarithm and representation background
* complexity `s` sufficiently large
* fix interpolation scale `k` and level `n`
* lower-order bit scale `ℓ` sufficiently large.

For fixed `s, k, n`, all bit budgets in the construction are linear
in `ℓ` (up to rounding); the register degree, level, and payload
are fixed when we invoke continuity of the evaluators. Linear growth
rather than merely polynomial growth matters e.g. when `ℓ` must include
variable coefficient heights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Filter
open Real (exp log)

/-! ### Budgeting helpers -/

namespace Ladder

variable {c : Config}

variable (l : Ladder c)

theorem four (a : ℕ) : l.E (4*a) = exp ((c.s:ℝ)^a) := by
  rw [E, rung, pow_mul]
  have : (root c.s)^4 = (c.s:ℝ) := by
    rw [root, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [this]


include l

theorem g_one : 1 ≤ c.goodPrec := one_le_two.trans l.hg
theorem g_pos : 0 < c.goodPrec := zero_lt_one.trans_le l.g_one

theorem exp_s : exp c.s = l.E 4 := by simpa using (l.four 1).symm

theorem big : 2 ≤ root c.s := by
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ((le_trans ?_ l.hs)))
  norm_num

theorem pos (i) : 0 < l.E i := Real.exp_pos _

theorem mono : Monotone l.E := fun _ _ hij =>
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (one_le_two.trans l.big) hij)

theorem two_le (i) : 2 ≤ l.E i := by
  refine le_trans ?_ (l.mono (Nat.zero_le i))
  simpa [E,rung,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)

theorem one_le (i) : 1 ≤ l.E i := one_le_two.trans (l.two_le i)

theorem sq (i) : l.E i * l.E i ≤ l.E (i+1) := by
  simp only [E, rung, ← Real.exp_add, pow_succ, Real.exp_le_exp, ← mul_two]
  exact mul_le_mul_of_nonneg_left l.big (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans l.big) _)

variable {i j : ℕ} {x y : ℝ}

theorem prod : l.E i * l.E j ≤ l.E (max i j + 1) :=
  (mul_le_mul (l.mono (le_max_left i j)) (l.mono (le_max_right i j)) (l.pos j).le
    (l.pos _).le).trans (l.sq _)


theorem sum : l.E i + l.E j ≤ l.E (max i j + 1) := by
  refine (add_le_add (l.mono (le_max_left i j)) (l.mono (le_max_right i j))).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (l.two_le _) (l.pos _).le).trans (l.sq _)

theorem e (i) : l.Tiny i (l.E i) := ⟨(l.pos i).le, le_rfl⟩

theorem s : l.Tiny 4 c.s :=
  ⟨by positivity, ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans l.exp_s.le⟩

theorem ofSmall (hn : 0 ≤ x) (hx : x ≤ c.s) : l.Tiny 4 x := ⟨hn, hx.trans l.s.bound⟩

theorem const (x : ℝ) (hn : 0 ≤ x := by norm_num) (hx : x ≤ 1000 := by norm_num) :
    l.Tiny 4 x := l.ofSmall hn (hx.trans l.hs)

theorem eg (i) : l.Cost i (l.E i * c.goodPrec) := ⟨le_rfl⟩

theorem g : l.Cost 4 c.goodPrec := ⟨le_mul_of_one_le_left l.g_pos.le (l.one_le _)⟩

variable {l}

theorem Tiny.add (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x+y) :=
  ⟨add_nonneg a.nn b.nn, (add_le_add a.bound b.bound).trans l.sum⟩


theorem Tiny.mul (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x*y) :=
  ⟨mul_nonneg a.nn b.nn, (mul_le_mul a.bound b.bound b.nn (l.pos _).le).trans l.prod⟩

theorem Tiny.le (a : l.Tiny i x) (j) (h : i ≤ j) : x ≤ l.E j := a.bound.trans (l.mono h)

theorem Tiny.cost (a : l.Tiny i x) : l.Cost i x :=
  ⟨a.bound.trans (le_mul_of_one_le_right (l.pos _).le l.g_one)⟩

theorem Tiny.times (a : l.Tiny i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x*y) := by
  refine ⟨(mul_le_mul_of_nonneg_left b.bound a.nn).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ l.g_pos.le
  exact (mul_le_mul_of_nonneg_right a.bound (l.pos _).le).trans l.prod

theorem Cost.add (a : l.Cost i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x+y) := by
  refine ⟨(add_le_add a.bound b.bound).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l.sum l.g_pos.le

theorem Cost.up (a : l.Cost i x) (j) (h : i ≤ j) : l.Cost j x :=
  ⟨a.bound.trans (mul_le_mul_of_nonneg_right (l.mono h) l.g_pos.le)⟩


theorem Cost.le (a : l.Cost i x) (j) (h : i ≤ j) : x ≤ l.E j * c.goodPrec :=
  (a.up j h).bound

theorem Cost.ceil (a : l.Cost i x) (hx : 0 ≤ x) : l.Cost (i+1) (⌈x⌉₊:ℝ) := by
  have h : l.Cost i 1 := (show l.Tiny i 1 from ⟨zero_le_one, l.one_le _⟩).cost
  exact ⟨(Nat.ceil_lt_add_one hx).le.trans ((a.add h).le _ (by omega))⟩

variable (l)

theorem m_cost : l.Cost 5 l.m := l.g.ceil l.g_pos.le
theorem t_cost (i) : l.Cost (i+1) (l.t i) :=
  (l.eg i).ceil (mul_nonneg (l.pos i).le l.g_pos.le)
theorem le_t (i) : l.E i * c.goodPrec ≤ l.t i := Nat.le_ceil _
theorem t_pos (i) : 0 < l.t i := Nat.ceil_pos.mpr (mul_pos (l.pos _) l.g_pos)
theorem le_m : c.goodPrec ≤ l.m := Nat.le_ceil _
theorem m_ge : 2 ≤ (l.m:ℝ) := l.hg.trans l.le_m

end Ladder

/-! ### Cover -/

namespace Ladder
variable {c : Config} (l : Ladder c)

theorem ceil_two {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  rw [two_mul]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (add_le_add le_rfl h)

theorem len_le : (l.len:ℝ) ≤ l.m :=
  Nat.cast_le.mpr (Nat.ceil_mono (div_le_self l.g_pos.le (l.one_le _)))

theorem freq_le (d : ℕ) :
    ((l.cover d).freq:ℝ) ≤ d * l.E 181 * l.E 240 := by
  let f := (l.cover d).freq
  have h : (f:ℝ) * l.len ≤ d*l.N := by exact_mod_cast Nat.div_mul_le_self (d*l.N) l.len
  have g : (f:ℝ) * (c.goodPrec / l.E 240) ≤ d * (l.E 181 * c.goodPrec) :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg f)).trans
      (h.trans (mul_le_mul_of_nonneg_left (l.t_cost 180).bound (Nat.cast_nonneg d)))
  rw [← mul_div_assoc, div_le_iff₀ (l.pos _), ← mul_assoc,
    mul_right_comm (d * l.E 181) c.goodPrec] at g
  exact le_of_mul_le_mul_right g l.g_pos


theorem cover_valid (I : Type) [Fintype I] {d L₀ : ℕ} (ha : Average d L₀)
    (hI : l.Tiny 4 (Fintype.card I)) (hd : (d:ℝ) ≤ c.s)
    (hn : l.E 1000 ≤ c.n)
    (hL : (L₀ + 1:ℝ) * l.E 240 ≤ c.goodPrec) :
    (l.cover d).Valid I c l.m := by
  have hl : (L₀ + 1:ℝ) ≤ c.goodPrec / l.E 240 := (le_div_iff₀ (l.pos _)).mpr hL
  have w : ((l.cover d).width:ℝ) ≤ l.E 440 :=
    (ceil_two (l.one_le 400)).trans (((l.const 2).mul (l.e 400)).le _ (by decide))
  refine ⟨?_, l.len_le, Nat.ceil_pos.mpr (l.pos _), w.trans (l.four 110).le,
    Nat.cast_le.mp (w.trans ((l.mono (by decide : 440 ≤ 1000)).trans hn)), ?_, ?_, ?_⟩
  · have h₀ : L₀ ≤ l.len := Nat.cast_le.mp
      ((le_add_of_nonneg_right zero_le_one).trans (hl.trans (Nat.le_ceil _)))
    have hN : l.len ≤ l.N :=
      Nat.cast_le.mp (l.len_le.trans ((l.m_cost.le 180 (by decide)).trans (l.le_t _)))
    simpa [cover, neg_div] using ha.ok _ _ h₀ hN
  · have h := ceil_two ((le_add_of_nonneg_left (Nat.cast_nonneg L₀)).trans hl)
    apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    calc
      _ ≤ l.E 220 * (4 * (2 * (c.goodPrec / l.E 240))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (l.pos _).le
      _ = l.E 220 * 8 * (c.goodPrec / l.E 240) := by ring
      _ ≤ l.E 240 * (c.goodPrec / l.E 240) :=
        mul_le_mul_of_nonneg_right (((l.e 220).mul (l.const 8)).le _ (by decide))
          (div_nonneg l.g_pos.le (l.pos _).le)
      _ ≤ _ := by rw [mul_div_cancel₀ _ (l.pos 240).ne']; exact l.le_m
  · apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l.freq_le d) (by norm_num : (0:ℝ) ≤ 12)) (l.pos 220).le
    have t := ((l.ofSmall (Nat.cast_nonneg _) hd).mul (l.e 181)).mul (l.e 240)
    exact h.trans ((((l.e 220).mul ((l.const 12).mul t)).le 400 (by decide)).trans (Nat.le_ceil _))
  · apply (mul_inv_le_iff₀ (l.pos 220)).mpr
    rw [Config.rankRatio, Real.exp_neg, ← l.four, le_inv_mul_iff₀ (l.pos _)]
    exact ((l.e 200).mul hI).le _ (by decide)

end Ladder


/-! ### Budget allocation -/

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {c : Config} {K : IntermediateField ℚ ℂ} (A : AffRep I B) (L : LogData K I)

namespace Ladder

variable (l : Ladder c)

theorem cover_prec (d : ℕ) : l.E 160 * c.goodPrec ≤ (l.cover d).prec := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm _ 2]
  exact (((l.const 2).times (l.eg 160)).le 180 (by decide)).trans (l.le_t 180)

theorem b_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+3) (l.b i) :=
  (((l.const 99).mul (l.e 16)).times (l.t_cost i)).up _ (by omega)


theorem step_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+25) (c.stepPrec (l.H i)) := by
  rw [Config.stepPrec, ← l.four]
  exact ((l.e 40).times (l.eg (i+24))).up _ (by omega)

theorem step_le :
    c.stepPrec (l.H 32) + 1 + l.t 32 ≤ l.t 80 :=
  let h := ((l.step_cost (le_refl 32)).add (l.const 1).cost).add (l.t_cost 32)
  (h.le 80 (by decide)).trans (l.le_t _)

omit [DecidableEq I] in
theorem loss {i : ℕ} {x : ℝ} (hx : l.Cost i x) (hi : 5 ≤ i) (hI : l.Tiny 4 (Fintype.card I)) :
    l.Cost (i+3) (Thread.loss I x l.m) :=
  (hI.times ((hx.add l.m_cost).add (l.const 2).cost)).up _ (by omega)

variable {A L l} [NeZero c.n] {C : Cover}

omit [DecidableEq B] [NeZero c.n] in
theorem k_pos (v : c.Valid B) : 0 < c.k :=
  Nat.cast_pos.mp ((Real.exp_pos _).trans_le v.k_ge)

theorem Inputs.log_joint_le (e : l.Inputs A C) :
    log (Fintype.card (Joint B c)) ≤ l.E 16 := by
  have hB := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr e.valid.b_le)
  have a := ((l.const 200).mul hB).add (l.const 1)
  refine (log_joint B c (k_pos e.valid)).trans ?_
  have hk := e.hk.trans l.exp_s.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_self (by positivity)) hk)
    (by positivity)).trans ?_
  exact (((l.const 3).mul hB).mul (a.add (l.e 4))).le _ (by decide)


theorem Inputs.certify (e : l.Inputs A C) (hf : Fixed A L c.s)
    {d : ℕ} (hd : Den L d) (hs : (d:ℝ) ≤ c.s) (i : ℕ) (hi : 32 ≤ i) (hi' : i ≤ 80) :
    (l.model A L d i).Criteria C (l.b i) := by
  let M := l.model A L d i
  have mid := ((l.b_cost hi).add ((l.const 3).times (l.t_cost i))).add
    (((l.const 17).add l.s).times l.m_cost)
  have slot : l.Cost (i+12) (M.slotCost (l.b i)) :=
    (l.s.cost.add (mid.add l.m_cost)).up _ (by omega)
  have peel : l.Cost (i+12) (M.peelCost (l.b i)) :=
    ((l.s.times l.m_cost).add mid).up _ (by omega)
  have charge := l.loss slot (by omega) e.hI
  refine ⟨l.m_ge, l.t_pos _, l.g_pos.le, hf, hd, e.cover, e.dim, e.eval, ?_, ?_,
    charge.le (i+24) (by omega), ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (l.pos _).le) (Nat.cast_nonneg _)

  · rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (M.factor_pos hd.pos))]
    have ht := (l.m_cost.le i (by omega)).trans (l.le_t i)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.pos
    exact log_scale (NeZero.pos c.n) hd.pos (l.one_le 16) (Nat.cast_le.mp ht) (l.t_pos i)
      ((e.hn.trans l.exp_s.le).trans (l.mono (by decide)))
      ((Real.log_le_self hd0.le).trans (hs.trans (l.s.le _ (by decide)))) e.log_joint_le
  · have u := (((l.const 9).mul l.s).times l.m_cost).add ((l.const 13).times l.m_cost)
    have v := l.loss ((l.s.mul (l.const 2)).cost.add l.m_cost) (by decide) e.hI
    have g := ((l.s.cost.add u).add l.m_cost).add (l.g.add v)
    exact (g.le i (by omega)).trans (l.le_t i)
  · have u := ((l.s.add (l.s.mul (l.const 2))).cost.add peel).add l.m_cost
    exact ((u.add ((l.step_cost hi).add charge)).le 160 (by omega)).trans e.prec
  · exact l.g.le (i+24) (by omega)
  · rw [← l.four]
    exact (l.eg (i+24)).le 160 (by omega)


end Ladder

/-! ### Early and late choices -/

omit [DecidableEq I] in
theorem eventually_early :
    ∀ᶠ s : ℕ in atTop, ∃ d, Early A L s d := by
  obtain ⟨d,hd⟩ := exists_den L
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_fixed A L),
    eventually_ge_atTop d] with s hf hs
  exact ⟨d, hf, hd, Nat.cast_le.mpr hs⟩

open Topology


theorem eventually_poly (a : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ n ≤ exp x := by
  have h : Tendsto (fun x : ℝ => a * (x ^ n * exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with x hx
  change a * (x ^ n * exp (-x)) ≤ 1 at hx
  rwa [← mul_assoc, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hx

theorem eventually_late (s k n : ℕ) :
    ∀ᶠ ℓ : ℝ in atTop, Late A {s, k, n, ℓ} := by
  let c : Config := {s, k, n, ℓ := 0}
  have h : ∀ᶠ ℓ : ℝ in atTop, ∀ i, (flow A c i).evalCost ≤ exp ℓ :=
    eventually_all.mpr fun _ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, eventually_poly (sizeConst I B c) (Fintype.card I)] with ℓ he hs
  refine ⟨hs, ?_⟩
  intro i
  exact (evalCost_change A (c := c) i ℓ).le.trans (he i)

variable {A L}


theorem Late.size_le [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m × Joint B c):ℝ) ≤ exp c.ℓ := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  have hm : (l.m:ℝ) ≤ 2 * c.goodPrec := Ladder.ceil_two l.g_one
  calc
    _ ≤ ((c.n:ℝ) * (2 * c.goodPrec))^Fintype.card I * Fintype.card (Joint B c) := by gcongr
    _ = sizeConst I B c * c.ℓ ^ Fintype.card I := by
      rw [Config.goodPrec, sizeConst, ← mul_assoc 2, ← mul_assoc (c.n:ℝ), mul_pow _ c.ℓ,
        mul_right_comm]
    _ ≤ _ := e.size

theorem Late.position [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m):ℝ) ≤ exp c.ℓ := by
  refine le_trans ?_ (e.size_le l)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Fintype.card_pos)

theorem Late.dim [NeZero c.n] (e : Late A c) (l : Ladder c) (hm : c.ℓ ≤ l.m) :
    log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m := by
  have : NeZero l.m := ⟨(Nat.ceil_pos.mpr l.g_pos).ne'⟩
  exact le_trans ((Real.log_le_iff_le_exp (by positivity)).mpr (e.size_le l)) hm


theorem build (v : c.Valid B) (hn : log c.n ≤ exp c.s) (hk : log c.k ≤ exp c.s)
    {d L₀ d₁ d₂ : ℕ} (ha : Average d L₀)
    (e₁ : Early A L c.s d₁) (e₂ : Early A (LogData.zero K I) c.s d₂)
    (hs : 1000 ≤ c.s) (hi : Fintype.card I ≤ c.s) (hd : d ≤ c.s)
    (late : Late A c) (hl : 2 ≤ c.ℓ)
    (hl' : (L₀ + 1:ℝ) * rung c.s 240 ≤ c.ℓ) :
    HasWorlds A L c := by
  have hl0 : 0 ≤ c.ℓ := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hg : c.ℓ ≤ c.goodPrec :=
    le_mul_of_one_le_left hl0 (one_le_pow₀ (by exact_mod_cast Ladder.k_pos v))
  let l : Ladder c := ⟨by exact_mod_cast hs, hl.trans hg⟩
  have hn' : l.E 1000 ≤ c.n := (l.four 250).le.trans v.n_ge
  have : NeZero c.n := ⟨(Nat.cast_pos.mp ((l.pos _).trans_le hn')).ne'⟩
  have hI := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
  have hm : c.ℓ ≤ l.m := hg.trans l.le_m
  have inp : l.Inputs A (l.cover d) :=
    ⟨v, hI, l.cover_valid I ha hI (Nat.cast_le.mpr hd) hn' (hl'.trans hg), l.cover_prec _,
      hn, hk, late.dim l hm, fun i => (late.eval i).trans (Real.exp_le_exp.mpr hm)⟩

  have src := inp.certify e₁.fixed e₁.den e₁.small 32 le_rfl (by decide)
  have tgt := inp.certify e₂.fixed e₂.den e₂.small 80 (by decide) le_rfl
  exact src.worlds tgt (late.position l) hl0 l.step_le

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Filter

theorem Spec.assemblyStep : Spec := by
  intro K I B _ _ _ A L
  classical
  obtain ⟨d,L₀,ha⟩ := Fourier.averaging
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_early A L, eventually_early A (LogData.zero K I),
    eventually_ge_atTop 1000, eventually_ge_atTop (Fintype.card I), eventually_ge_atTop d]
    with s e e' hs hi hd k n hn hk
  obtain ⟨_,e⟩ := e
  obtain ⟨_,e'⟩ := e'
  filter_upwards [eventually_late A s k n, eventually_ge_atTop 2,
    eventually_ge_atTop ((L₀ + 1:ℝ) * rung s 240)] with ℓ late hl hl' c v
  exact build v hn hk ⟨ha⟩ e e' hs hi hd late hl hl'

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Theorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic independence and regulators of p-adic logarithms -/

section

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled_oai :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assemblyStep
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled_oai := @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled_oai
