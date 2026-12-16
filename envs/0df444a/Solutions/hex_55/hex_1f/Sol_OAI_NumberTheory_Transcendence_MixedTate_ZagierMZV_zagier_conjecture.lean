-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:25.5573+00:00
-- url     : https://prove2.me/submissions/b6dc2b28-dd27-46e4-8eb5-4cd1074b1252
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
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
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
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
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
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
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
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
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.LocallyCompact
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
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis
import Definitions.hex_45.hex_91.Def_ZagierMZV
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008
import Theorems.hex_e3.hex_ae.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_hoffman_basis_rat

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogCoeff
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]

theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]

@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]

theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp

theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp

namespace Confluence

/-! ## Alphabet -/

open Letter

variable {w : W} {a : Letter} {v : List Bool}

theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]

/-! ## Coefficients -/

open Finset

theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact ite_eq_right ha

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity

theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp

theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp <;> positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp

open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)

private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))

theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]

theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)

/-! ## Convergence -/

open Filter Topology

open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]

theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)

variable {A : ℝ}

theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using ite_eq_right hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [ite_eq_right hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n

theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)

/-! ## Merger at 1 -/

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

variable {d : ℕ}

theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h

theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _

theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩

theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]

theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega

theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl

theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]

theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]

theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl

theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp

theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]

/-- A block of weight k gives cumulative summation with denominator exponent k. -/
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]

theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]

theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity

theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn

theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp

@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_ZagierMZV
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Zagier's Conjecture on Multiple Zeta Values

*References:*
- [Za94] Zagier, Don. "Values of zeta functions and their applications."
  First European Congress of Mathematics Paris, July 6–10, 1992: Vol. II: Invited Lectures (Part 2). Basel: Birkhäuser Basel, 1994.
- [Co18] Combariza, Germán AG. "A few conjectures about the multiple zeta values."
  ACM Communications in Computer Algebra 52.1 (2018): 11-20.
- [Te02] T. Terasoma. Mixed Tate motives and multiple zeta values. Invent. Math., 149(2):339–369, 2002.
- [DG05] P. Deligne and A. Goncharov. Groupes fondamentaux motiviques de Tate mixte. Ann. Sci.
  Ecole Norm. Sup. (4), 38(1):1–56, 2005.
- [OEIS A000931](https://oeis.org/A000931)
-/

section

namespace OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV

open Finset BigOperators

open Hoffman.SeriesProof Filter Topology

/-- The two conventions put the largest summation index at opposite ends. -/
private lemma admissible_reverse (s : List ℕ) :
    Hoffman.Admissible s.reverse ↔ AdmissibleIndex s := by
  cases s with
  | nil => simp [AdmissibleIndex]
  | cons k s =>
    rw [List.reverse_cons, AdmissibleIndex]
    constructor
    · rintro ⟨hpos, hlast⟩
      exact ⟨hlast k (by simp), fun i hi => hpos i (by simp [hi])⟩
    · rintro ⟨hk, hs⟩
      constructor
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact hs i (List.mem_reverse.mp h)
        · exact (List.mem_singleton.mp h).symm ▸ (by omega : 0 < k)
      · intro i hi
        simp at hi
        omega

/-- The bounded inner sum is the Hoffman partial sum with the index reversed. -/
private lemma aux_eq (s : List ℕ) (n : ℕ) :
    multiZeta.aux s n = partialValue s.reverse.get n := by
  induction s generalizing n with
  | nil => exact (partialValue_empty _ _).symm
  | cons k s ih =>
    rw [List.reverse_cons]
    induction n with
    | zero => simp [multiZeta.aux, partial_append_zero]
    | succ n hn =>
      rw [multiZeta.aux] at hn
      rw [multiZeta.aux, sum_range_succ, hn, ih]
      rw [eq_add_of_sub_eq' (partial_append_diff s.reverse k n), one_div, mul_comm,
        div_eq_mul_inv]

private lemma multiZeta_eq {s : List ℕ} (hs : AdmissibleIndex s) :
    multiZeta s = Hoffman.mzv s.reverse := by
  cases s with
  | nil => simp [multiZeta]
  | cons k s =>
    have ha := (admissible_reverse _).mpr hs
    have hsum : HasSum (Hoffman.mzvTerm (k :: s).reverse)
        (Hoffman.mzv (k :: s).reverse) := ha.hasSum.summable.hasSum
    rw [multiZeta]
    apply HasSum.tsum_eq
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
    · rw [aux_eq, partialValue]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
    · change Tendsto (fun n => multiZeta.aux (k :: s) n) atTop _
      simp_rw [aux_eq]
      exact hsum.comp (tendsto_box _)

/-- Embedding the real span into ℂ preserves its rational dimension. -/
private lemma finrank_eq (n : ℕ) :
    Module.finrank ℚ (mzvSpanOfWeight n) = Module.finrank ℚ (Hoffman.mzvSpace ℚ n) := by
  let f := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  have hf : Function.Injective f := Complex.ofReal_injective
  rw [(Submodule.equivMapOfInjective f hf (mzvSpanOfWeight n)).finrank_eq]
  have he : f '' mzvSetOfWeight n =
      {z | ∃ s, Hoffman.Admissible s ∧ s.sum = n ∧ (Hoffman.mzv s : ℂ) = z} := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, ⟨ha, hw⟩, rfl⟩, rfl⟩
      exact ⟨s.reverse, (admissible_reverse s).mpr ha, by simpa [weight] using hw,
        congrArg Complex.ofReal (multiZeta_eq ha).symm⟩
    · rintro ⟨s, ha, hw, rfl⟩
      have h : AdmissibleIndex s.reverse := (admissible_reverse _).mp (by simpa)
      refine ⟨multiZeta s.reverse, ⟨s.reverse, ⟨h, by simpa [weight]⟩, rfl⟩, ?_⟩
      rw [multiZeta_eq h, List.reverse_reverse]
      rfl
  rw [mzvSpanOfWeight, Submodule.map_span, he]
  rfl

open PowerSeries in
private lemma coeff_eq (n : ℕ) :
    coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) = (zagierDim n : ℚ) := by
  let P := (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹
  have hp : (1 - X ^ 2 - X ^ 3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h (m : ℕ) := congrArg (coeff m) hp
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one] at h
  change coeff n P = _
  have h0 : coeff 0 P = 1 := by simpa using h 0
  induction n using zagierDim.induct with
  | case1 => simpa [zagierDim] using h0
  | case2 => simpa [zagierDim] using h 1
  | case3 => simpa [zagierDim, h0, sub_eq_zero] using h 2
  | case4 n ih1 ih2 =>
    have hn := h (n + 3)
    rw [zagierDim, Nat.cast_add, ← ih1, ← ih2]
    simp [show 2 ≤ n + 3 by omega] at hn
    linarith

/--
**Zagier's conjecture**

The $\mathbb{Q}$-dimension of the vector space spanned by all multiple zeta values
of weight $n$ equals $d_n$, where $d_n$ is the Zagier dimension sequence
satisfying $d_0 = 1$, $d_1 = 0$, $d_2 = 1$, and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
theorem zagier_conjecture_oai :
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n := by
  intro n
  rw [finrank_eq]
  exact_mod_cast ((Hoffman.hoffman_basis_rat.2.2 n).2.trans (coeff_eq n))

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture_oai := @OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture_oai
