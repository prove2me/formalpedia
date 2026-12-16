-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:28:50.871145+00:00
-- url     : https://prove2.me/submissions/c7ddc1b2-0f57-46e5-913e-03d65be0ea50

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic budgets for affine height

A *budget* is a nonnegative local loss of controlled mean. Typical use:
upper bounds on log-size of entries, simultaneously for a family of algebraic data.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

namespace Budget

variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}

lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx

end Budget

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_AGL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

section
variable (x y : ι → R)

lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])

end

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_symm_reindex _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Block
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums, and continuity of matrix tensor operations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_glBlock (σ : R →+* S) (x : ∀ i, GL (d i) R) :
    GeneralLinearGroup.map σ (glBlock x) =
      glBlock (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (blockDiagonal'_map (fun i => (x i).val) σ (map_zero σ))

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertex operations: scalar base change and finite sums

Ready closure API. `Closure` is an assembly point, so that other modules can
use Gate constructors without waiting for the construction proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix Groups

variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]

namespace Vertex

section
variable (V : ∀ i, Vertex K (δ i))

@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _

end

end Vertex

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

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

lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p

lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p

lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p

end MvPolynomial
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_apply_symm _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_refl _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_symm_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for the drive

* `AGL.block`: direct sums of affine actions.
* `Vertex.block`: direct sums, allowing arbitrary indexing.
* `Representable`: a polynomial with bounded coefficients representing a function;
  how to precompose.
* Dividing a translation into translations on direct summands.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups
open scoped MvPolynomialNorm

/-! ## Direct sums of affine actions -/

namespace AGL

variable {ι J : Type*} {d : J → Type*}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (e : (Σ j, d j) ≃ ι)

lemma block_linear (g : ∀ j, GL (d j) R) :
    block e (fun j => linear (g j)) = linear (glReindex e (glBlock g)) := rfl

lemma block_shift (x : ∀ j, d j → R) :
    block e (fun j => shift (x j)) = shift (vecBlock e x) :=
  AGL.ext (map_one ((glReindex e).toMonoidHom.comp glBlock)) rfl

lemma shift_eq_block (x : ι → R) :
    shift x = block e (fun j => shift (fun i => x (e ⟨j,i⟩))) := by
  rw [block_shift]
  exact congrArg shift (funext fun i => congrArg x (e.apply_symm_apply i).symm)

lemma map_block (f : R →+* S) (g : ∀ j, AGL (d j) R) :
    map f (block e g) = block e (fun j => map f (g j)) := by
  apply AGL.ext
  · change GeneralLinearGroup.map f (glReindex e (glBlock fun j => (g j).lin)) = _
    rw [map_glReindex, map_glBlock]
    rfl
  · rfl

lemma coord_block (z : Coord ι) :
    (∀ g : ∀ j, AGL (d j) R, (block e g).coord z = 0) ∨
    ∃ j z', ∀ g : ∀ j, AGL (d j) R, (block e g).coord z = (g j).coord z' := by
  cases z with
  | lin i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · exact .inr ⟨j, .lin i i', by simp [block]⟩
    · exact .inl (by simp [block, blockDiagonal'_apply_ne _ _ _ h])
  | linInv i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · refine .inr ⟨j, .linInv i i', fun g => ?_⟩
      rw [coord, ← lin_inv, ← map_inv]
      simp [block]
    · refine .inl fun g => ?_
      rw [coord, ← lin_inv, ← map_inv]
      simp [block, blockDiagonal'_apply_ne _ _ _ h]
  | offset i =>
    exact .inr ⟨_, .offset (e.symm i).2, fun _ => rfl⟩
  | offsetInv i =>
    refine .inr ⟨_, .offsetInv (e.symm i).2, fun g => ?_⟩
    rw [coord, ← map_inv]
    rfl

lemma onBlock_eq (j : J) (g : AGL (d j) R) :
    onBlock e j g = block e (Pi.mulSingle j g) := rfl

lemma coord_one (z : Coord ι) :
    (1 : AGL ι R).coord z = 0 ∨ (1 : AGL ι R).coord z = 1 := by
  cases z <;> simp [one_apply] <;> tauto

lemma coord_onBlock (j : J) (z : Coord ι) :
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 0) ∨
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 1) ∨
    ∃ z', ∀ g : AGL (d j) R, (onBlock e j g).coord z = g.coord z' := by
  simp only [onBlock_eq]
  obtain h | ⟨i, z', h⟩ := coord_block (R := R) e z
  · exact .inl fun _ => h _
  · simp only [h]
    rcases eq_or_ne i j with rfl|hne
    · exact .inr (.inr ⟨z', by simp⟩)
    · simpa [hne] using (coord_one (R := R) z').imp_right Or.inl

end AGL

namespace Drive

/-! ## Representing polynomials -/

section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial

variable {coord : α → σ → ℂ} {coord' : β → τ → ℂ} {f : α → ℂ}

/-- Precompose with a map given entrywise by 0, 1, or a coordinate. -/
lemma Representable.restrict (hf : Representable coord d f) (g : β → α)
    (hg : ∀ i, (∀ y, coord (g y) i = 0) ∨ (∀ y, coord (g y) i = 1) ∨
      ∃ j, ∀ y, coord (g y) i = coord' y j) :
    Representable coord' d (f ∘ g) := by
  have H (i) : ∃ p : MvPolynomial τ ℤ, p.totalDegree ≤ 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ y, aeval (coord' y) p = coord (g y) i := by
    rcases hg i with h|h|⟨j,h⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨X j, by simp [h]⟩
  choose p hd hn hp using H
  obtain ⟨q,dq,nq,hq⟩ := hf
  exact ⟨bind₁ p q, le_trans (by simpa using totalDegree_bind₁_le hd q) dq,
    (norm_bind₁_le hn q).trans nq, fun y => by simp [aeval_bind₁, hp, hq]⟩

lemma Representable.bound (hf : Representable coord d f) {x : α} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖coord x i‖ ≤ Real.exp b) :
    ‖f x‖ ≤ Real.exp (d * (1 + b)) := by
  obtain ⟨p,hd,hn,hp⟩ := hf
  have hb' := Real.one_le_exp hb
  have hi (z : ℤ) : ‖algebraMap ℤ ℂ z‖ ≤ ‖z‖ := by simp [Int.norm_eq_abs]
  rw [← hp, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact (norm_eval₂Hom_le_pow hi hb' hx p).trans (mul_le_mul hn
    (pow_le_pow_right₀ hb' hd) (by positivity) (by positivity))

end

variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)

section
variable {ρ : AGL ι ℂ →* Matrix W W ℂ} {D : ℕ}

lemma smallRep_iff :
    SmallRep D ρ ↔
      (Fintype.card W : ℝ) ≤ Real.exp D ∧
      ∀ i j, Representable AGL.coord D (fun g => ρ g i j) := by
  simp only [Representable, MvPolynomial.norm_eq_sum]
  exact ⟨fun h => ⟨h.card, h.polynomial⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩

lemma SmallRep.onBlock (h : SmallRep D ρ) (j : J) :
    SmallRep D (ρ.comp (AGL.onBlock e j)) :=
  smallRep_iff.mpr ⟨h.card, fun i k =>
    ((smallRep_iff.mp h).2 i k).restrict _ (AGL.coord_onBlock e j)⟩

lemma SmallRep.bound (h : SmallRep D ρ) {g : AGL ι ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ z, ‖g.coord z‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ g) := fun i j =>
  ((smallRep_iff.mp h).2 i j).bound hb hg

lemma SmallRep.bound_shift (h : SmallRep D ρ) {x : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ (AGL.shift x)) := by
  apply h.bound hb
  intro z
  cases z with
  | offset i => exact hx i
  | offsetInv i => simpa [AGL.offset_inv] using hx i
  | lin i j | linInv i j =>
    by_cases h : i = j
    · simpa [h] using Real.one_le_exp hb
    · simpa [one_apply, h] using Real.exp_nonneg b

end

/-- A uniform bound for the representation evaluated at translated periods. -/
lemma Vertex.bound_shift (V : Vertex K ι) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {W : Type} [DecidableEq W] [Fintype W] {ρ : AGL ι ℂ →* Matrix W W ℂ}
        {D A : ℕ}, SmallRep D ρ → ∀ a : Cube ι A,
          MatrixApprox.MatSmall (D * (1 + c * A)) (ρ (V.dR (AGL.shift a.1))) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖V.P.val i j‖)).bddAbove
  have c0 : 0 ≤ max 1 c := zero_le_one.trans (le_max_left ..)
  refine ⟨_, le_max_left 1 c, ?_⟩
  intro W _ _ ρ D A h a
  rw [Vertex.dR_shift]
  apply h.bound_shift (by positivity)
  intro i
  rw [mulVec, dotProduct]
  calc
    _ ≤ ∑ j, ‖V.P.val i j‖ * A := (norm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.2 j)) (norm_nonneg _))
    _ ≤ max 1 c * A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hc (Set.mem_range_self i)).trans
        (le_max_right ..)) (by positivity)
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-! ## Direct sums of vertices -/

namespace Vertex

variable (V : ∀ j, Vertex K (d j))

lemma block_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (block e V).galMod n σ = glReindex e (glBlock fun j => (V j).galMod n σ) := by
  simp [block]

lemma block_dR (g : ∀ j, AGL (d j) ℤ) :
    (block e V).dR (AGL.block e g) =
      AGL.block e (fun j => (V j).dR (g j)) := by
  let p := fun j => AGL.linear (V j).P
  have hp : AGL.linear (block e V).P = AGL.block e p :=
    (AGL.block_linear e _).symm
  change AGL.linear _ * AGL.map _ _ * (AGL.linear _)⁻¹ = _
  rw [hp, AGL.map_block, ← map_inv, ← map_mul, ← map_mul]
  rfl

lemma onBlock_dR (j : J) (g : AGL (d j) ℤ) :
    (block e V).dR (AGL.onBlock e j g) = AGL.onBlock e j ((V j).dR g) := by
  rw [AGL.onBlock_eq, block_dR, AGL.onBlock_eq]
  congr 1
  funext k
  rcases eq_or_ne k j with rfl|h
  · simp
  · simp [h]

end Vertex

/-! ## Splitting a translation -/

omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section

variable {A : ℕ}

lemma Cube.sum_part (a : Cube ι A) :
    ∑ j, a.part e j = a.1 := by
  unfold part
  rw [← map_sum, Finset.univ_sum_single (fun j => (a.project e j).1)]
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [AGL.vecBlock_apply]
  rfl

end

lemma Cube.shift_part {A : ℕ} (a : Cube ι A) (j : J) :
    AGL.shift (a.part e j) = AGL.onBlock e j (AGL.shift (a.project e j).1) := by
  rw [part, AGL.onBlock_eq, ← AGL.block_shift]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [h]

/-- Closure follows by treating a finite direct sum in arbitrary indexing. -/
lemma closure_of_block
    (h : ∀ {Q : Prop} {K : IntermediateField ℚ ℂ}
      {ι J : Type} {d : J → Type} [DecidableEq ι] [Fintype ι]
      [DecidableEq J] [Fintype J] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
      (e : (Σ j, d j) ≃ ι) (V : ∀ j, Vertex K (d j)),
        (∀ j, (V j).Ready Q) → (Vertex.block e V).Ready Q) : Closure := by
  constructor
  · intro Q K ι _ _ _ V
    let f : (Σ _ : Empty, ι) ≃ ι := Equiv.equivOfIsEmpty _ _
    rw [Subsingleton.elim V (Vertex.block f (fun _ => V))]
    exact h _ _ (fun j => j.elim)
  · intro Q K ι J dι fι dJ fJ V W hv hw
    let d (b : Bool) := bif b then J else ι
    let _ : ∀ b, DecidableEq (d b) := Bool.rec dι dJ
    let _ : ∀ b, Fintype (d b) := Bool.rec fι fJ
    let f : (Σ b, d b) ≃ ι ⊕ J := (Equiv.sumEquivSigmaBool ..).symm
    let X : ∀ b, Vertex K (d b) := Bool.rec V W
    have he : V.sum W = Vertex.block f X := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
    rw [he]
    exact h f X (by rintro (_|_); exact hv; exact hw)
  · intro Q K ι J _ _ _ _ V hv e
    let f : (Σ _ : Unit, ι) ≃ J :=
      (Equiv.sigmaEquivProd Unit ι).trans ((Equiv.uniqueProd ι Unit).trans e)
    have he : V.reindex e = Vertex.block f (fun _ => V) := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
    rw [he]
    exact h f _ (fun _ => hv)

end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

namespace LowRank

theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _

end LowRank
end rank

section near

variable [NormedField K] [Fintype n]

namespace Near

theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height calculus for arithmetic matrices

The logarithmic affine height of *all* entries in a family, characterized
as the minimum budget cost for adelic entry bounds.
All logs are natural logs.

* `MatHeight a A` for a family of matrices, `SmallHeight` for one.
* `matHeight_iff`, `smallHeight_iff` via `affineHeight`.
* `MatHeight.mul`, `.list_prod`, `.msteps`, `.restrict` etc.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker

variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable {a b : ℝ}

theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)

namespace MatHeight

variable {A B : X → Matrix m n K}

/-- Copy entries (or zero). -/
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l

theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)

end MatHeight

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_symm_reindex _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The path-drive engine

Small calculus to compose drive gates, allowing different stations en route.
We charge one fee per atom and per composition; a subroutine of total fee
`l` thus uses at most `l` precision units from the precision reserve.

Conventions: matrices act on columns; parameters in row/column order (in
particular, for two stations `y x`, the direction is from `x` to `y`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Mobile.Layout

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)

variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)

lemma relative_terminal (g : AGL ι ℤ) :
    relative (D.terminal V) (D.terminal V) g = V.dR g := rfl

lemma aimed_apply (w : Cmd D) (h' b' j' h b j) :
    aimed ρ y x m w ((h', b'), j') ((h, b), j) =
      if h' = w.2 h ∧ b' = b then ρ (relative y x w.1) j' j else 0 := by
  simp [aimed, routed]

lemma aimed_shift (v : ι → ℤ) :
    aimed ρ (D.terminal V) (D.terminal V) m (D.shift v) = D.ideal V ρ m v := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [aimed_apply]
  rfl

variable {ρ z y x V} {B : ℕ}

omit [DecidableEq J] [Fintype J] in
lemma Covariant.invariant {M : Matrix (D.State m J) (D.State m J) qbar}
    (h : Covariant (D.terminal V) (D.terminal V) M) : D.Invariant M :=
  fun σ h' b' j' k b j => h σ ((h', b'), j') ((k, b), j)

lemma Localized.localizes {M : Matrix (D.State m J) (D.State m J) ℂ}
    (h : Localized ρ (D.terminal V) (D.terminal V) B M) :
    D.Localizes V ρ B M := by
  intro h' b' k b
  obtain ⟨t, ht, h⟩ := h (h', b') (k, b)
  exact ⟨t, ht, fun j' j => congrFun (congrFun h j') j⟩

namespace Engine

variable {H : ℝ} (e : Engine V D ρ p A m H)

lemma atom {w : Cube ι A → Cmd D}
    (M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar)
    (cov : ∀ a, Covariant y x (M a))
    (ht : MatHeight H M)
    (size : ∀ a, MatSmall ((m : ℝ) - 1) (ρ (relative y x (w a).1)))
    (ref : ∀ a, MatSmall (-((p : ℝ) * m))
      ((M a).map qbar.val - aimed ρ y x m (w a)))
    (loc : ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((Fintype.card (D.State m J) : ℝ) / ((p : ℝ) * B))
          (-((p : ℝ) * B * m)) ((M a).map qbar.val) L) :
    e.Run 1 y x w := by
  refine ⟨M, cov, by simpa, ?_, ?_, ?_⟩
  · intro a
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    have h : MatSmall ((m : ℝ) - 1) (aimed ρ y x m (w a)) := by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      rw [aimed_apply]
      split
      · exact size _ _ _
      · rw [norm_zero]; positivity
    have hh := (ref a).add h
    rw [sub_add_cancel, max_eq_right] at hh
    · simpa using hh
    · exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hm)
  · intro a
    exact (ref a).near.mono le_rfl (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))
  · intro a B hb hba ha
    obtain ⟨L, h, h'⟩ := loc a hb hba ha
    exact ⟨L, h, h'.mono (by simp)
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))⟩

variable {e} {l r : ℕ}

lemma Shifts.zero : e.Shifts 0 (fun _ => 0) := by
  unfold Shifts
  have h : D.move 0 = 1 := by simpa using (e.move_add 0 0).symm
  have h' : D.shift 0 = 1 := Prod.ext (by simp [Deck.shift]) h
  simpa only [h'] using e.idle (D.terminal V)

lemma Shifts.add {u v : Cube ι A → ι → ℤ}
    (hu : e.Shifts l u) (hv : e.Shifts r v) :
    e.Shifts (l + r + 1) (fun a => u a + v a) := by
  have h (a b) : D.shift (a + b) = D.shift a * D.shift b :=
    Prod.ext (AGL.shift_add _ _) (e.move_add _ _)
  unfold Shifts
  simp_rw [h]
  exact Run.mul hu hv

lemma shifts_sum {I : Type*} [Fintype I] {u : I → Cube ι A → ι → ℤ}
    (hu : ∀ i, e.Shifts l (u i)) :
    e.Shifts ((l + 1) * Fintype.card I) (fun a => ∑ i, u i a) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (Shifts.zero (e := e))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    convert (hu i).add ih using 1
    all_goals try with_reducible_and_instances rfl
    ring

lemma gate {k c d : ℕ} (shift : e.Shifts l (fun a => a.1))
    (hp : l + k + 1 ≤ p) (hc : l * H ≤ c * m * Real.log ((n : ℝ) * d * A)) :
    Nonempty (Gate V D ρ k c A d m) := by
  obtain ⟨M, cov, ht, -, ref, loc⟩ := shift
  refine ⟨⟨M, fun a => (cov a).invariant, ht.affineHeight_le.trans hc, ?_, ?_⟩⟩
  · intro a
    rw [← aimed_shift]
    refine (ref a).small.mono ?_
    rw [← neg_mul, ← sub_mul]
    gcongr
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact_mod_cast show l + k ≤ p by omega
  · intro a B hb hba ha
    obtain ⟨L, hL, hL'⟩ := loc a hb hba ha
    have hp0 : (0 : ℝ) < p := by exact_mod_cast e.p_one
    refine ⟨L, hL.localizes, hL'.mono ?_ ?_⟩
    · calc
        _ ≤ (p : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B) := by
          gcongr
          omega
        _ = _ := mul_div_mul_left _ _ hp0.ne'
    · rw [← neg_mul, ← sub_mul]
      gcongr
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      norm_cast
      calc
        l + B ≤ (l + 1) * B := by
          rw [add_mul, one_mul]
          gcongr
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ p * B := by gcongr; omega

end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning runs into readiness

Criterion `ready_of_runs`: exhibit runs at bounded fee, for every precision
reserve. Includes basic estimates for scaling.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {n d A c m : ℕ}

lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)

lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc

namespace Scale

variable (s : Scale n d A c m)
include s

lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)

lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)

lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge

/-- Enough size for period bounds with a fixed constant. -/
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr

lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge

lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge

lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)

lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]

end Scale

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}

lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }

lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section block

variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}

variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]

theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e

theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _

end block

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Spectator
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a spectator register to a matrix

A matrix `M` on one register acts on a larger register split by `e`, using
the identity on the second factor (the spectator). We record estimates in
the form we will use them, including that this does not raise the joint
affine height and that it preserves relative rank losses.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)

lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)

lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]

lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp

variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}

lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity

lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Closure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_apply_symm _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_refl _root_.OAI.NumberTheory.Transcendence.Groups.glReindex_symm_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums of drive vertices

Product deck. Each summand efficiently realizes a gate acting on just
its component, leaving the other sheet registers as spectators. Compose
these gates, applying the readiness criterion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Block

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι I : Type} {κ : I → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq I] [Fintype I]
variable [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
variable {n A : ℕ}
variable (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i))
    (p : ℕ) (D : ∀ i, Deck K (κ i) n)

lemma center (B : ℕ) (h : (deck e p D).H) :
    (deck e p D).center B h = AGL.block e (fun i => (D i).center (p*B) (h i)) := by
  unfold Deck.center
  simp only [deck, AGL.map_block]
  rw [← map_inv, ← map_mul]
  rfl

lemma widen {x : ℕ} (p : ℕ) (hx : 2 ≤ x*A) :
    x * (p*A) ≤ (x*A)^(p+1) := by
  rw [mul_left_comm]
  exact two_pow_expand p hx

lemma enlarged {p : ℕ} (hp : 1 ≤ p) (A : ℕ) : A ≤ p*A :=
  Nat.le_mul_of_pos_left _ hp

variable {V p D} {c : I → ℕ} {C : ℕ}

omit [DecidableEq I] in
lemma single_cost (h : (p+1) * (∑ i, c i) ≤ C) (i : I) :
    (p+1) * c i ≤ C := by
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (by simp) (Finset.mem_univ i))

lemma good [NeZero n] (hp : 1 ≤ p) (hA : 2 ≤ A)
    (h : ∀ i, (D i).Good (V i) (c i) (p*A))
    (hc : (p+1) * (∑ i, c i) ≤ C) :
    (deck e p D).Good (Vertex.block e V) C A where
  card := by
    have hbase := hA.trans (enlarged (NeZero.pos n) A)
    change Fintype.card (∀ i, (D i).H) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ i, (n*(p*A))^(c i) := Finset.prod_le_prod' (fun i _ => (h i).card)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact exp_expand (by omega) (widen p hbase) hc
  small := by
    intro B hB hBA k z
    change ((AGL.block e (fun i => (D i).tile (p*B) (k i))).coord z).natAbs ≤ _
    obtain hz|⟨i, y, hz⟩ := AGL.coord_block (R := ℤ) e z
    · rw [hz]; simp
    rw [hz]
    exact ((h i).small (hB.trans (enlarged hp B)) (Nat.mul_le_mul_left p hBA) _ _).trans
      (exp_expand (by omega) (two_pow_expand p hB) (single_cost hc i))
  frame_gal := by
    intro σ k
    rw [Vertex.block_galMod, ← AGL.block_linear]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e) (funext fun i => (h i).frame_gal σ (k i))
  frame_move := by
    intro a k
    rw [AGL.shift_eq_block e]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e)
      (funext fun i => (h i).frame_move (fun j => a (e ⟨i,j⟩)) (k i))
  move_add := by
    intro a b
    apply Equiv.ext
    intro k
    funext i
    exact DFunLike.congr_fun ((h i).move_add (fun j => a (e ⟨i,j⟩)) (fun j => b (e ⟨i,j⟩)))
      (k i)

lemma threshold_le {m : ℕ} :
    (deck e p D).threshold ≤ m ↔ ∀ i, (D i).threshold ≤ m := by
  simp [deck]

variable {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
    {ρ : AGL ι ℂ →* Matrix J J ℂ}

variable (p D) (i : I)

omit [DecidableEq J] [Fintype J] in
lemma entry {R : Type*} [Zero R] (M : Matrix ((D i).State m J) ((D i).State m J) R)
    (h' : (deck e p D).H) (b' j') (h : (deck e p D).H) (b j) :
    withSpectator (split e p D i) M ((h', b'), j') ((h, b), j) =
      if ∀ k, k ≠ i → h' k = h k then M ((h' i, b'), j') ((h i, b), j) else 0 := by
  rw [withSpectator_apply]
  exact if_congr (Iff.intro
      (fun hy k hk => congrFun hy ⟨k,hk⟩)
      (fun hy => funext fun k => hy k k.property))
    rfl rfl

variable {e p D i}
local notation "D'" => deck e p D
local notation "V'" => Vertex.block e V
local notation "τ" => Deck.terminal (deck e p D) (Vertex.block e V)

omit [DecidableEq J] [Fintype J] in
lemma covariant {M : Matrix ((D i).State m J) ((D i).State m J) qbar}
    (hM : (D i).Invariant M) :
    Covariant τ τ (withSpectator (split e p D i) M) := by
  rintro σ ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  have aux (u v) (k) : (D').gal σ u k = (D').gal σ v k ↔ u k = v k :=
    ((D k).gal σ).injective.eq_iff
  change _ = withSpectator _ _ (((D').gal σ h', b'), j') (((D').gal σ h, b), j)
  rw [entry, entry]
  simp only [aux]
  split
  · exact hM σ (h' i) _ _ (h i) _ _
  · exact map_zero _

lemma localized {B : ℕ} {M : Matrix ((D i).State m J) ((D i).State m J) ℂ}
    (hM : (D i).Localizes (V i) (ρ.comp (AGL.onBlock e i)) (p*B) M) :
    Localized ρ τ τ B (withSpectator (split e p D i) M) := by
  rintro ⟨h', b'⟩ ⟨h, b⟩
  by_cases hs : ∀ k, k ≠ i → h' k = h k
  · obtain ⟨z, hz, hz'⟩ := hM (h' i) b' (h i) b
    refine ⟨z, fun hne => ?_, ?_⟩
    · rw [center, center]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl|hki
      · exact hz hne
      · simp [hs k hki]
    · have ht : (D').tile B h' * ((D').tile B h)⁻¹ =
          AGL.onBlock e i ((D i).tile (p*B) (h' i) * ((D i).tile (p*B) (h i))⁻¹) := by
        simp only [deck, AGL.onBlock_eq, ← map_inv, ← map_mul]
        congr 1
        funext k
        rcases eq_or_ne k i with rfl|hki
        · simp
        · simp [hs k hki, hki]
      rw [relative_terminal, ht, Vertex.onBlock_dR]
      ext j' j
      rw [Mobile.Layout.blk_apply, entry, ite_eq_left hs]
      exact hz' _ _
  · refine ⟨0, by simp, ?_⟩
    ext
    rw [Mobile.Layout.blk_apply, entry, ite_eq_right hs, zero_smul]
    rfl

lemma move_part (hm : ∀ k, (D k).move 0 = 1)
    (a : Cube ι A) (h' h : (D').H) :
    h' = (D').move (a.part e i) h ↔
      (∀ k, k ≠ i → h' k = h k) ∧ h' i = (D i).move (a.project e i).1 (h i) := by
  let g := (D').move (a.part e i) h
  have hg (k) : g k = (D k).move ((Pi.single i (a.project e i).1 : ∀ k, κ k → ℤ) k) (h k) := by
    change (D k).move (fun j => a.part e i (e ⟨k,j⟩)) (h k) = _
    simp only [Cube.part, AGL.vecBlock_apply]
  have hi : g i = (D i).move (a.project e i).1 (h i) := by simp [hg]
  have hk : ∀ k, k ≠ i → g k = h k := fun k hki => by simp [hg, hki, hm]
  change h' = g ↔ _
  constructor
  · rintro rfl; exact ⟨hk, hi⟩
  · rintro ⟨hs, hi'⟩
    funext k
    by_cases hki : k = i
    · rw [hki, hi, hi']
    · rw [hs k hki, hk k hki]

variable (e V p D ρ i)

lemma ideal (hm : ∀ k, (D k).move 0 = 1) (a : Cube ι A) :
    aimed ρ τ τ m ((D').shift (a.part e i)) =
      withSpectator (split e p D i)
        ((D i).ideal (V i) (ρ.comp (AGL.onBlock e i)) m (a.project e i).1) := by
  rw [aimed_shift]
  ext ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  rw [entry]
  simp only [Deck.ideal, of_apply, move_part hm, and_assoc, Cube.shift_part,
    Vertex.onBlock_dR, MonoidHom.comp_apply, ite_and]

variable {e V p D ρ}

omit [DecidableEq ι] [Fintype ι] [Fintype I]
    [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] in
lemma part_bound (a : Cube ι A) (x : ι) : (a.part e i x).natAbs ≤ A := by
  obtain ⟨⟨k,j⟩, rfl⟩ := e.surjective x
  rw [Cube.part, AGL.vecBlock_apply]
  rcases eq_or_ne k i with rfl|h
  · rw [Pi.single_eq_same]
    exact (a.project e k).2 j
  · simp [h]

lemma run_one {H : ℝ} {cost : ℕ} (eng : Engine V' D' ρ p A m H)
    (hm : ∀ k, (D k).move 0 = 1)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ ((V').dR (AGL.shift a.1))))
    (hcost : cost * m * Real.log ((n : ℝ) * d * ↑(p*A)) ≤ H)
    (g : Gate (V i) (D i) (ρ.comp (AGL.onBlock e i)) p cost (p*A) d m) :
    eng.Shifts 1 (fun a => a.part e i) := by
  let f (a : Cube ι A) : Cube (κ i) (p*A) :=
    ⟨(a.project e i).1, fun j => ((a.project e i).2 j).trans (enlarged eng.p_one A)⟩
  refine eng.atom (fun a => withSpectator (split e p D i) (g.mat (f a)))
    (fun _ => covariant (g.invariant _)) ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((matHeight_iff (A := g.mat)).mpr (g.height.trans hcost)).precomp f
  · intro a
    exact hsize ⟨_, part_bound i a⟩
  · intro a
    rw [ideal _ _ _ _ _ _ hm, withSpectator_map _ _ _ (map_zero _)]
    exact withSpectator_ref _ (g.ref (f a))
  · intro a B hB hBA ha
    have h := enlarged eng.p_one B
    obtain ⟨L, hL, hL'⟩ := g.loc (f a) (hB.trans h) (Nat.mul_le_mul_left p hBA)
      (fun j => (ha (e ⟨i,j⟩)).trans h)
    refine ⟨_, localized hL, ?_⟩
    rw [withSpectator_map _ _ _ (map_zero _)]
    apply withSpectator_loc
    simpa only [Nat.cast_mul] using hL'

lemma run_all {Q : Prop} [NeZero n]
    (s : Scale n d A C m) (hc : (p+1) * (∑ i, c i) ≤ C)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ ((V').dR (AGL.shift a.1))))
    (works : ∀ i, (D i).Works (V i) Q p (c i) (p*A))
    (ht : (D').threshold ≤ m) (hρ : SmallRep d ρ)
    (eng : Engine V' D' ρ p A m (budget n d A C m)) :
    eng.Shifts ((1+1) * Fintype.card I) (fun a => a.1) := by
  simp_rw [show (fun a : Cube ι A => a.1) = (fun a => ∑ i, a.part e i) from
    funext fun a => (a.sum_part e).symm]
  refine Engine.shifts_sum (u := fun i a => a.part e i) (fun i => ?_)
  have hy := widen p s.two
  have hi := single_cost hc i
  obtain ⟨g⟩ := (works i).gate s.d_ge (s.expand hy hi) ((threshold_le e).mp ht i)
    (hρ.onBlock e i)
  refine run_one i eng ?_ hsize ?_ g
  · intro k
    simpa using ((works k).move_add 0 0).symm
  · have hn := s.n_ge
    have hd := s.d_ge
    have ha := s.a_ge
    have hp := eng.p_one
    exact s.pay (by positivity) (by exact_mod_cast hy) hi

theorem ready (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i)) {Q : Prop}
    (hv : ∀ i, (V i).Ready Q) :
    (Vertex.block e V).Ready Q := by
  apply ready_of_runs ((1+1) * Fintype.card I)
  intro p hp
  choose c _ hc using fun i => hv i p
  obtain ⟨f, _, hf⟩ := (Vertex.block e V).bound_shift
  obtain ⟨t, ht⟩ := exists_nat_gt f
  let C := max ((p+1) * (∑ i, c i)) (t+2)
  have hleft : (p+1) * (∑ i, c i) ≤ C := le_max_left _ _
  have hright : t+2 ≤ C := le_max_right _ _
  refine ⟨C, by omega, ?_⟩
  intro n A _ hn hA
  choose D hd using fun i => hc i hn (hA.trans (enlarged hp A))
  refine ⟨deck e p D, good e hp hA (fun i => (hd i).toGood) hleft, ?_, ?_⟩
  · intro hQ
    exact Nat.eq_zero_of_le_zero ((threshold_le e).mpr fun i => ((hd i).quant hQ).le)
  · intro J _ _ ρ d m s hm hρ eng
    exact run_all s hleft (fun a => (hf hρ a).mono (s.shift_room ht.le hright)) hd hm hρ eng

end Block

theorem assemblyStepClosure : Closure :=
  closure_of_block (fun e V => Block.ready e V)

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_RSys
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

@[simp]
lemma sigma_galC {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
    (W : ∀ i, Vertex K (δ i)) (p : Nat.Primes) (σ : GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _

end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_ZetaAndExponentials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zeta And Exponentials -/

section

theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841_oai :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841_oai := @OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841_oai
