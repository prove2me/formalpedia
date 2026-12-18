-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T22:27:12.288149+00:00
-- url     : https://prove2.me/submissions/cc6fc7e1-eb1e-46d3-9b4d-246a8d71c356

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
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
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.AbsoluteValue.Equivalence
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
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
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
import Mathlib.Analysis.Complex.IsIntegral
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
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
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
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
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
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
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
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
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
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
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
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_4d.hex_61.Def_OAIQ847CP012
import Theorems.hex_2d.hex_eb.Thm_OAI_NumberTheory_Transcendence_Curves_Continuation_ContinuationClaim_assembled_q847
import Theorems.hex_e6.hex_01.Thm_OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled_q847
import Theorems.hex_e1.hex_37.Thm_OAI_NumberTheory_Transcendence_Curves_Cover_HasTransferQual_assembled_q847
import Theorems.hex_85.hex_d3.Thm_OAI_NumberTheory_Transcendence_Curves_CurveConn_assembled_q847
import Theorems.hex_6f.hex_7a.Thm_OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled_q847
import Theorems.hex_7f.hex_5f.Thm_OAI_NumberTheory_Transcendence_Curves_FreeCurve_assembled_q847
import Theorems.hex_d6.hex_73.Thm_OAI_NumberTheory_Transcendence_Curves_LoopCapture_assembled_q847
import Theorems.hex_a1.hex_94.Thm_OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled_q847

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Punctured
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/

/-! ## Segment homotopies and paths -/

/-! ## Punctured line -/
variable (A : Finset ℂ)

variable {A}

lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU

/-! ## Direct paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_JetMat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrices on jets

`jetMat` is multiplication by a power series matrix on finite jets. `translateMat` records
Taylor coefficients of a polynomial at a new center. Matrices act from the left throughout.
These will be the building blocks for continuation gates on curves.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped Kronecker
variable {α β γ R S : Type*}

section jetMat
open PowerSeries

variable [Semiring R]

variable (n : ℕ) (f : Matrix α β R⟦X⟧)

theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..

theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl

theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]

theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]

@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)

theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', ite_eq_right hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl

theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]

end jetMat

section translateMat
variable [CommSemiring R]
open Polynomial

variable (m n : ℕ) (a : R)

theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]

theorem translateMat_map [CommSemiring S] (φ : R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ := by
  ext
  simp [translateMat_apply]

end translateMat

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_TaylorSeries
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp, to_fun taylorSeries_fun_neg] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

@[to_fun taylorSeries_fun_sub]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

/-! ## Composition -/

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic continuation packets — specification

Shared analytic lemma for the jet constructions with curve transports.

A system on a punctured line transports columns and gives holomorphic frames locally.
To transfer a vector of scalar jets along a chain, first multiply by the Taylor series
of the initial frame, then use a universal jet continuation matrix (binomial translations
in global coordinates), then multiply by the Taylor series of the inverse final frame.
This recipe is arithmetic given arithmetic Taylor coefficients and chain points.

The result models actual transport at high precision on projecting to low modes.
More subtly, *even before projecting*, there is a model operator, a sum of transports
tensor arbitrary jet-register operators, differing at extremely high precision modulo low
rank. Its paths are controlled and it behaves the same way on low modes.

No fixed-dimensionality hypothesis; quantitative statement below.
-/

noncomputable section
open Filter
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel MatrixApprox

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

lemma len_eq (m t : ℕ) : len m t = 2^t * m := by
  induction t with
  | zero => simp [len]
  | succ t ih => rw [len, ih, pow_succ', mul_assoc]

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_Group_Relations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial relations on matrices

We use entries of a matrix and of its inverse in polynomial equations. This file
introduces the convention `glEntries`, evaluation, and `GLRelations`. We include
an application to equations for schematic closures of subvarieties of GL.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl

lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p

/-!
Let `s` give the complex points of a reduced closed subscheme in GL over ℚ,
with defining ideal thus `GLRelations ℚ s`. Then its schematic closure in GL
over ℤ has defining ideal `GLRelations ℤ s` — the contraction by
`comap_GLRelations`.
-/

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arcs — a shared path packet for the continuation constructions

This file defines `Available`, a key lemma target used both in the proof
of the drive (arithmetic path shifts) and for sharp approximation
(loop gates). It concerns transport along **one path** and makes no
reference to the applications. As in the analytic continuation lemma,
parameters can grow simultaneously and polynomial savings are explicit;
the fixed constants need not be effective.

* `Transition`: top level data, like the path transfer and the menu
  of all monodromy-translated path transfers at each embedding.
* `Realization`: scalar arithmetic Cauchy matrix, with the analytic
  continuation conclusion after coupling to any polynomial register
  using two endpoint series.
* `Available`: existence with costs; see end of file.

All matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm

/-! ## Auxiliary lifts into a triple tensor product -/

section Tensor

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}

variable {J'' K'' : Type*}

lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]

lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]

lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]

lemma map_onSides [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f) := by
  ext
  simp [onSides_apply, apply_ite f]

end Tensor

variable {ι : Type} [DecidableEq ι] [Fintype ι]

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
lemma map_run {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Poly ι J) (g : GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g) := by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm

variable {n m l : ℕ} [NeZero n]

lemma map_sandwich {S : Type} [CommRing S] (f : qbar →+* S)
    (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))) := by
  simp only [sandwich, Matrix.map_mul, map_onLast, map_onSides, ← map_run, jetMat_map]

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Card
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting sheets -/

section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix

lemma card_sheet_le (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι) := by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _ := by rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_mul]

end OAI.NumberTheory.Transcendence.Arc
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

end LowRank
end rank

section small

variable [NormedField K]

theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]

theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

namespace Near

theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

section basisMap

section

variable [NormedField K] {a r : ℝ}

theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp

end

end basisMap

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

namespace Coord

section

variable [CommSemiring K]

theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm

end

end Coord

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)

namespace Coord

variable {G : Coord m n K}

theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩

theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩

theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)

end Coord

variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}

theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _

end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Route
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Display
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing systems in varying coordinates

Convenient constructors for analytic continuation systems: chart the
slots (fixed register) by varying finite alphabets (e.g. fibres of a
cover); in these coordinates the transport may be simpler, e.g. given
by wreath product matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open scoped Kronecker

variable {A : Finset ℂ}

namespace Display

variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)

lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..

lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]

variable {H H' : Type*} {x y : U A}

lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]

variable [∀ x, DecidableEq (ι x)]

namespace Sound
variable {D} (h : D.Sound)
include h

variable [DecidableEq S]

lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const

lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)

/-- Full transfer in terms of the display. -/
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]

lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p

end Sound
end Display

/-! ## Wreath product displays -/

namespace Wreath

variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]

lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl

variable [∀ x, DecidableEq (ι x)]

lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]

lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]

namespace Sound
variable {W} (h : W.Sound)
include h

variable {H : Type*} (r : H → ι x)

lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl

lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl

end Sound

variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]

lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _

lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)

lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)

end Wreath

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Geometry
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths — basic lemmas

Cores exhaust the punctured plane. Short paths are monotone in both
parameters (for positive radius); every path class is short with
some parameters; can certify by relative motion over subintervals.
-/

noncomputable section

open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ} {R S X : ℝ}

/-! ## Basic geometry parameter -/

lemma Geometry.one_le (h : Geometry A R) : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 100).trans h.large

lemma Geometry.pos (h : Geometry A R) : 0 < R := one_pos.trans_le h.one_le

lemma eventually_geometry (A : Finset ℂ) : ∀ᶠ R in atTop, Geometry A R := by
  have h₁ : ∀ᶠ R in atTop, ∀ a ∈ A, ‖a‖ ≤ R / 4 := by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂ : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b := by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (A.card : ℝ), h₁, h₂]
    with R hR h hc hs
  exact ⟨hR, h, fun {_} => hc _, fun ha => hs _ ha _⟩

/-! ## Cores -/

variable {x y z : U A}

lemma eventually_subset_core {K : Set (U A)} (hK : IsCompact K) :
    ∀ᶠ R in atTop, K ⊆ core A R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ y ∈ K, 1 / R ≤ dist (y : ℂ) a := by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B, hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR, fun ha => hd _ ha y hy⟩

/-! ## Edges -/

lemma Edge.direct_trans (h : Edge R x y) (g : Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble

lemma Edge.segment_core (h : Edge R x y) {t : U A}
    (ht : (t : ℂ) ∈ segment ℝ (x : ℂ) y) : InCore (2 * R) t where
  norm_le := by
    have hx := h.source.norm_le
    have ht' : ‖(t : ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0 : ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x : ℂ)]
  le_dist {a} ha := by
    have hxt : dist (x : ℂ) t ≤ dist (x : ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist (x : ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2, ← div_div]
    linarith [dist_triangle (x : ℂ) t a, h.source.le_dist ha]

/-! ## Short paths -/

variable {n m : ℕ} {p : πpath x y}

lemma Short.symm (hp : Short R n p) : Short R n p.symm := by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans, direct_symm, Nat.add_comm]
    exact h.symm.short.trans ih

lemma Short.cast (hp : Short R n p) {x' y' : U A}
    (hx : x' = x) (hy : y' = y) : Short R n (p.cast hx hy) := by
  subst x' y'
  simpa using hp

/-! Inclusion of punctured lines -/

/-! ## A relative motion criterion -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MatOp
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

section Block

variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)

theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl

end Block

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

end Basic

end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Tracing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracing

A fixed path class admits fine chains in any dense subset containing
the endpoints (and in a fixed core). Also simultaneous version for
finitely many path classes and a jointly dense parametrization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval

variable {A : Finset ℂ} {x y : U A} {t : ℕ}

variable {p : πpath x y} {z : ℕ → U A}

lemma Traces.path_eq (h : Traces p t z) : path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec

/-! ## Sampling a path -/

private lemma uniform_partition (ht : 0 < t) :
    ∃ s : ℕ → I, s 0 = 0 ∧ s t = 1 ∧ ∀ i, dist (s i) (s (i+1)) ≤ 1 / (t : ℝ) := by
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t), ?_, ?_, fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, ← sub_div]
  simp [abs_of_pos ht']

private lemma sample {R : ℝ} (γ : Path x y) (s : ℕ → I)
    (hs : s 0 = 0) (ht : s t = 1)
    (h : ∀ i r, r ∈ uIcc (s i) (s (i+1)) → Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)) := by
  have key (i : ℕ) : path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)) := by
    induction i with
    | zero => rw [path, γ.subpath_self, mk_refl]
    | succ i ih =>
      have E : mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))) := by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩ := (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step, ih, ← E, ← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx : γ (s 0) = x) (hy : γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs, ht]
  exact ⟨γ.source, γ.target, by rw [γ.subpath_zero_one, mk_cast]⟩

lemma eventually_sample (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ z, (∀ i, InCore R (z i)) ∧ (∀ i, dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z := by
  induction p with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε, hε, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het : 1 / (t : ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩ := uniform_partition ht
  have core r := hc (mem_range_self r)
  refine ⟨_, fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R := R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd : dist (s i) r ≤ dist (s i) (s (i+1)) := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))

/-! ## Perturbation -/

lemma path_square {z' : ℕ → U A} {R S : ℝ}
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z') := by
  induction t with
  | zero => rw [path, path, refl_trans, trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step, path_step, ← trans_assoc _ (path i z'), ← ih, trans_assoc, trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]

lemma Traces.congr {z' : ℕ → U A} {R S : ℝ} (hz : Traces p t z)
    (hx : z' 0 = x) (hy : z' t = y)
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) : Traces p t z' := by
  have aux {a b c d : U A} (h₁ : a = x) (h₂ : b = y) (h₃ : c = x) (h₄ : d = y)
      {q : πpath c d} (e : (p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄ := by
    subst a b c d
    simpa using e.symm
  have e := path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx, hy, aux _ _ hx hy e⟩

private lemma perturb {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 3 * ε ≤ δ) (hε : 3 * ε ≤ 1 / (2 * R) / 2)
    (hc : ∀ i, InCore R (z i)) (hd : ∀ i, dist (z i) (z (i+1)) ≤ ε)
    (hz : Traces p t z)
    {w : ℕ → ℂ} (hx : w 0 = x) (hy : w t = y) (hw : ∀ i, dist (z i : ℂ) (w i) ≤ ε) :
    ∃ z', (∀ i, w i = (z' i : ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z' := by
  have hε0 := dist_nonneg.trans (hd 0)
  have hr := one_pos.trans_le hR
  have hε' : ε ≤ 1 / R / 2 := by rw [mul_comm 2, ← div_div] at hε; linarith
  let z' (i) : U A :=
    ⟨w i, (hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw : ∀ i, dist (z i) (z' i) ≤ ε := hw
  have hc' i := (hc i).of_close hR ((hw i).trans hε')
  have hd' i : dist (z' i) (z' (i+1)) ≤ 3 * ε := by
    linarith [hd i, hw i, hw (i+1), dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z', fun _ => rfl, ⟨fun _ => hc' _, fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩

/-! ## Simultaneous tracing -/

variable {K : Type*}

lemma eventually_tracing_pi {ι : Type*} [Finite ι] {A : ι → Finset ℂ}
    {x y : ∀ v, U (A v)} {f : K → ι → ℂ} (hf : DenseRange f)
    {a b : K} (ha : ∀ v, f a v = x v) (hb : ∀ v, f b v = y v)
    (p : ∀ v, πpath (x v) (y v)) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∀ v, ∃ z : ℕ → U (A v), (∀ i, f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z := by
  cases nonempty_fintype ι
  have h : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε := min δ (1 / (2*S) / 2) / 3
  have hs' := one_pos.trans_le hR
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i : ℂ)) ε hε
  let w i := if i = 0 then a else if i = t then b else u i
  have hw : w 0 = a := ite_eq_left rfl
  have hw' : w t = b := by simp [w, ht.ne']
  refine ⟨w, hw, hw', fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw, ha]
  · rw [hw', hb]
  · intro i
    by_cases hi : i = 0
    · rw [hi, hw, ha, (hz v).source, dist_self]
      exact hε.le
    by_cases hi' : i = t
    · rw [hi', hw', hb, (hz v).target, dist_self]
      exact hε.le
    rw [show w i = u i by simp [w, hi, hi']]
    exact (dist_le_pi_dist (fun v => (z v i : ℂ)) _ v).trans (hu i).le

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩

end

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩

lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

open Function

namespace Emb

attribute [local instance] primes_fact

lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le

lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _

lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h

lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv

lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one

end

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _

end

/-! ## Local contributions -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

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

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

/-! ## Mean logs -/

variable [CharZero K]

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _

end Reindex

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

end Scaling

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

end Powers

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

end Budget

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, ite_eq_left rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, ite_eq_right ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne

lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Budget
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩

lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha

lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb

lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx

lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx

end Budget

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)

theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)

theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)

namespace MatHeight

variable {A B : X → Matrix m n K}

theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩

theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))

theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩

end MatHeight

namespace SmallHeight

variable {A B : Matrix m n K}

theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab

theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one

theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'

theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'

end SmallHeight

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Tau
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar continuation matrices
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Real (exp log)
open MatrixApprox

theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _

namespace Curves.Continuation

theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)

theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl

theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl

theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]

end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Cut
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a continuation matrix

Arithmetic height of the jet translation matrix, the chain matrix `tau`,
and the result of cutting a full transfer.
Stability of transport support and estimates when cutting.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix MatrixApprox
open scoped Kronecker

variable {m n : ℕ}

section Arithmetic

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

open Arith Emb

lemma translateMat_family_height (m n : ℕ) {X : Type*} (z : X → K)
    (hz : (Set.range z).Finite) :
    MatHeight ((1 + affineHeight z) * n) (fun x => translateMat m n (z x)) := by
  rw [add_mul, one_mul, mul_comm (affineHeight z)]
  refine ⟨_, (Budget.arch (Nat.cast_nonneg n)).add
    ((Budget.logsAff hz).const_mul (Nat.cast_nonneg n)), ?_⟩
  intro v x i j
  simp only [translateMat_apply]
  apply v.abv_mul_le
  · rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, ← Real.norm_eq_abs]
    exact (norm_natCast_choose_le ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  · refine (v.abv_pow_le (v.abv_le_exp_logsAff hz x) _).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans j.isLt.le)) (v.logsAff_nonneg hz))

lemma translateMat_height (m n : ℕ) (z : K) :
    SmallHeight ((1 + height z) * n) (translateMat m n z) :=
  translateMat_family_height m n (fun _ : Unit => z) (Set.finite_range _)

namespace Curves.Continuation

lemma tau_height (t : ℕ) (z : ℕ → K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, SmallHeight (c * m) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    exact ⟨0, le_rfl, fun m => by rw [tau_zero, zero_mul]; exact SmallHeight.one⟩
  | succ t ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i => z (i+1))
    have hz := height_nonneg (z 1 - z 0)
    refine ⟨c + (1 + height (z 1 - z 0)) * 2^(t+1) + 2^t, by positivity, fun m => ?_⟩
    rw [tau_succ]
    refine ((h m).mul (translateMat_height ..)).mono ?_
    rw [add_mul (c+_), Fintype.card_fin, len_eq, len_eq]
    push_cast
    apply add_le_add
    · rw [add_mul c, mul_assoc]
    · exact Real.log_le_self (by positivity)

end Curves.Continuation
end Arithmetic

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_JetMatHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height of jet matrices -/

section

namespace OAI.NumberTheory.Transcendence

open Matrix MatrixApprox Arith Emb

variable {K I J X : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Control the height by a family containing the relevant coefficients. -/
lemma jetMat_height {n : ℕ} {f : Matrix I J (PowerSeries K)} {x : X → K}
    (hx : (Set.range x).Finite)
    (h : ∀ i j m, m < n → PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f) := by
  refine ⟨_, Budget.logsAff hx, ?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a, ha⟩ := h i.1 j.1 (i.2 - j.2 : ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_Transport_LoopDress
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dressing a sheet step

Put a second local system (on an auxiliary alphabet Y) in parallel with a
given step. The arithmetic prescription is multiplicative on frame changes:
take the jet transform of the starting frame; run the step on sheets and jets;
take jet transform by the terminal inverse frame.

Here pure matrix identities and compatibility with the archimedean model
(one full jet transfer), plus finite place error estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker

variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}

section
variable [CommRing R]

open scoped PowerSeries

section
variable [DecidableEq Y]

lemma widen_mul [Fintype β] [Fintype Y]
    (S : Matrix (γ × Fin k) (β × Fin m) R) (T : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T := by
  unfold widen
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

lemma widen_kron (P : Matrix β α R) (T : Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1 : Matrix Y Y R)) ⊗ₖ T := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..

lemma widen_jet (A : Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1 : Matrix Y Y R⟦X⟧)) := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i' = j' <;>
    simp [widen, swap, jetMat_apply', h]

end

variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]

omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]

omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]

end

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_SlotGate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The scalar arithmetic gate

Once prepared, slot data define the arithmetic gate of the arc for every
base length, independently of the representation (and even of the desired
secondary precision). This file has its invariance, height estimate, and how
it transforms algebraically in the presence of a representation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker

/-! ## Wrapping a bare jet transfer in power series -/

section

variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}

lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl

variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)

lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]

lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [one_apply]
  rw [he]
  rfl

variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, swap, one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]

end

/-! ## Slot gate -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]

namespace Slot

variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}

lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl

lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl

open Real (log exp)

/-- Height slope on the scalar gate, linear in the jet length times log modulus.
We amortize both the slot dimension and the fixed intercept. -/
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]

end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Scene
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arc.run_one _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a test on a scene

Apply the test representation blockwise over the terrain. This gives a
display whose full tag-to-tag transfer is exactly dressing of the arithmetic
gate, by the Taylor series property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}

/-! ## Analyticity and norm for test representations -/

lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]

variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}

lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]

/-! ## On a moderate terrain -/

namespace Terrain

variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}

namespace Moderate
variable (h : T.Moderate gr C H)
include h

lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm

end Moderate
end Terrain

namespace Slot.Scene

variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}

variable (P : s.Scene t h h' σ R δ l w C H)

lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p

lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p

/-- Compatibility of arithmetic and analytic transfers. -/
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]

lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target

section
omit [DecidableEq J]

variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl

lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl

lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, ite_eq_right (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩

end

lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)

/-! ## Growth bounds -/

section
omit [DecidableEq J]

lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _

lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _

end

lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]

end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Matrix_UnitriangularGrowth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial growth of unitriangular products

An entrywise norm bound, with no need for an order on all blocks.
-/

section

namespace Matrix

variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp <;> positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x] <;> positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PowBound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking polynomial growth

Similar to `ExpBound` but for absorbing costs into a polynomial in
the scale. Also works if the scale is bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter

variable {α : Type*}

namespace PowBound

variable {B f g : α → ℝ}

lemma eventual (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |f x| ≤ (_root_.Max.max 2 |B x|)^n := by
  obtain ⟨n,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)

lemma bound (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 2 ≤ B x → f x ≤ B x ^ n := by
  filter_upwards [hf.eventual] with n h x hx
  have hx' : 0 ≤ B x := zero_le_two.trans hx
  simpa [abs_of_nonneg hx', max_eq_right hx] using (le_abs_self _).trans (h x)

lemma self (B : α → ℝ) : PowBound (B := B) B :=
  ⟨1, fun _ => by simp⟩

@[fun_prop] lemma arg : PowBound (fun x : ℝ => x) (fun x => x) := self _

lemma mono (hg : PowBound g B) (h : ∀ x, |f x| ≤ |g x|) : PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)

lemma of_le (hg : PowBound g B) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)

@[fun_prop] lemma add (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x + g x) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n+1, fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)

@[fun_prop] lemma neg (hf : PowBound f B) : PowBound (B := B) (fun x => -f x) :=
  hf.mono fun x => by simp

@[fun_prop] lemma sub (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

@[fun_prop] lemma abs (hf : PowBound f B) : PowBound (B := B) (fun x => |f x|) :=
  hf.mono fun x => by simp

@[fun_prop] lemma max (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => max (f x) (g x)) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n, fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x

@[fun_prop] lemma ceil (hf : PowBound f B) :
    PowBound (B := B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le

end PowBound

/-! Typical use. -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Short
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths across scenes

From controlled growth on edges and unipotence of the terrain
transport, we control even the integral transport matrices at a match.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Terrain.Moderate

variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}

private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM

private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)

end Terrain.Moderate

open Terrain.Moderate

private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e

private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)

lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    fun_prop
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_ProdSwap
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Swapping registers of matrices
-/

section

open scoped Kronecker

variable {m n k p q r R : Type*}

namespace Matrix

variable (A B : Matrix (m × p) (n × q) R)

theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]

theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Semiring R]

theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]

end Matrix
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Model
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport model lemmas

In particular for changing endpoint frames.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩

theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx

theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _

theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Available
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arc.run_one _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc availability from preparation

Apply the analytic continuation theorem after inserting a test
representation. We can choose the localization parameter of the theorem
only linearly larger than our desired precision: the ratio of the slot
cardinality to the number of tagged sheets is bounded. Since our precision
can be independent of the number of sheets, this lets us use the short-path
conclusion of the theorem without getting transport bounds that grow
with the number of sheets.
-/

section
noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

lemma HasModel.widen_span {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {h p r j : ℝ} {S S' : Set (Matrix X Y ℂ)} {d : ℂ} {g : Matrix X Y ℂ}
    {F : Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf : HasModel h p r j S d g F) (hs : S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩

end OAI.NumberTheory.Transcendence.Curves.Continuation

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t : Transition ι}

lemma Light.mono {h : Hol ι} {c c' : ℕ} (hh : Light t c h) (hle : c ≤ c') :
    Light t c' h where
  upper := hh.upper
  constant := hh.constant
  inField := hh.inField
  height N := (hh.height N).trans (by gcongr)

/-! ## Paying growth and intercept costs -/

private lemma scale (Q : Prop) {D : ℝ} (hD : 1 ≤ D) {C : ℕ} (hC : 1 ≤ (C : ℝ))
    (t : Transition ι) :
    ∀ᶠ c : ℕ in atTop, ∀ (n a : ℕ) [NeZero n] (_ : 2 ≤ n) (_ : 2 ≤ a)
      (s : Slot ι n) (H : ℝ) (_ : 1 ≤ H) (_ : Q → H ≤ (n : ℝ)^C)
      (_ : s.Controlled t C H),
      ∃ e : ℕ, (Q → e = 0) ∧ ∀ m : ℕ, e ≤ m →
        ∀ b d : ℕ, 2 ≤ b → b ≤ a → 1 ≤ d → (n*a)^c * d ≤ m →
        let r := (D * b)^20
        (Fintype.card s.S : ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r := by
  let f := Fintype.card ι * Fintype.card ι
  let r (x : ℝ) := (D*x)^20
  have h₁ : PowBound (fun x => (24 * x^C) * r x) (fun x => x) := by unfold r; fun_prop
  have h₂ : PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x) := by unfold r; fun_prop
  have h₃ : PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x) := by unfold r; fun_prop
  filter_upwards [h₁.bound, h₂.bound, h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y : ℝ := ((n*a : ℕ) : ℝ)
  have hnya : n ≤ n*a := Nat.le_mul_of_pos_right _ (by omega)
  have haya : a ≤ n*a := Nat.le_mul_of_pos_left _ (by omega)
  have hny : (n : ℝ) ≤ y := Nat.cast_le.mpr hnya
  have hy : 2 ≤ y := le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊, fun h => ite_eq_left h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : y^c * d ≤ m := by unfold y; exact_mod_cast hm'
  have hm₀ : y^c ≤ (m : ℝ) := (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr : 1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega : 1 ≤ b)))
  have hr' : r b ≤ r y := by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh : 24 * H * r b ≤ m := by
    by_cases h : Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu := (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [ite_eq_right h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs' : 24 * Fintype.card s.S * r b ≤ m := by
    have hsheet : (Fintype.card (Sheet ι n) : ℝ) ≤ (n : ℝ)^f := by
      exact_mod_cast card_sheet_le ι n
    have hs'' : (Fintype.card s.S : ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc : (24 * (C * r b)) * r b * d ≤ m := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry := hr.trans hr'
    gcongr
  have aux {x : ℝ} (hx : 0 ≤ x) : x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs', (aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh, ?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh, hs', hc]

private lemma rank_budget {n : ℕ} [NeZero n] {s : Slot ι n} {C D H : ℝ}
    (hs : s.Controlled t C H) (hD : 0 < D) (hCD : C ≤ D)
    (J : Type) [Fintype J] (m b : ℕ) :
    Fintype.card (s.S × J) * (m : ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m : ℝ) / b := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc D, ← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)

/-! ## Main implication -/

lemma Prepared.available (hc : ContinuationClaim) {Q : Prop}
    (hp : Prepared t Q) : Available t Q := by
  intro k
  obtain ⟨hf, R, hR₀, prep⟩ := hp
  have hR : 1 ≤ R := by linarith only [hR₀]
  obtain ⟨δ, hδ, cont⟩ := hc R (k+1) hR₀ (by simp)
  obtain ⟨l, w, C, h, h', hw, hdelta, hC, hh, hh', prep⟩ := prep δ hδ
  obtain ⟨U, _, hcont⟩ := cont l
  obtain ⟨X₀, kont⟩ := eventually_atTop.1 hcont
  obtain ⟨D, hDC, hDR, hDX⟩ :=
    ((eventually_ge_atTop (C : ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD := hR.trans hDR
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨B,hB⟩ := Slot.gate_height t l w C
  obtain ⟨c, hc2, hcl, hcC, hcB, hcU, scl, short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩ := prep n hn
  obtain ⟨e,he,scl⟩ := scl n a hn ha s H hH hQ hs
  refine ⟨e, he, ?_⟩
  intro m hm he
  refine ⟨{
    l := len m l
    le := by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge := le_len _ _
    F := s.gate m l w
    height := ?_
    invariant := hs.gate_invariant hw _ _
    model := ?_ }⟩
  · obtain ⟨hs',hh',-⟩ := scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩ := scl m he b d hb hba hd hmd
    obtain ⟨P⟩ := scenes σ hσ
    have hDb : D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨u,v,y,z⟩ := P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M := kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_, P.thru_target hp, ?_⟩
    rw [← P.full_gate hp, hdelta, map_sub, P.base, P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩, e.symm⟩

end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_OneForm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveComplex _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic 1-forms on curves

We evaluate 1-forms on germs of holomorphic maps from ℂ. On a curve, evaluation
in a chart determines this data by the chain rule.

We also define the map from algebraic to holomorphic 1-forms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Set Topology Filter Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q : ℂ → C} {z : ℂ}

namespace OneForm

variable (ω η : OneForm C)

theorem pull_eval (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) (hp : HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp

end OneForm

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves

open OneForm Analytic KaehlerDifferential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)

/-- Compatibility with any map of affine schemes over a map on base rings,
and in particular with base extension. -/
theorem oneForm_map {L B : Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ : L →+* ℂ)
    (f : Sol κ B → Sol ι A) (hf : ∀ x, HolAt f x)
    (hf' : ∀ x a, f x a = x (algebraMap A B a)) (ω : Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω) := by
  ext p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D, oneForm_eval_D _ hp, oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply, hf']
  | add _ _ h₁ h₂ => simp only [map_add, add_eval, h₁, h₂]
  | smul a ω h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul B a, oneForm_eval_smul, oneForm_eval_smul, h]
    simp only [Function.comp_apply, hf']

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_PathDeriv
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Differentiating functions on path classes

Analytic continuation naturally lives on path classes (the universal cover).
Instead of topologizing a universal cover we use predicates about functions
on path classes directly.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}

variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}

open unitInterval

variable [Plots C]

namespace HasPathDerivAt

variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}

theorem map [Plots D] {f : C(C, D)} {F : PathFn (f x) ℂ} {ω : (ℂ → D) → ℂ → ℂ}
    (h : HasPathDerivAt F (γ.map f) ω) (hf : HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)) := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  refine ⟨g ∘ f, ⟨_, hf.continuousAt hU, fun _ p hp => ?_⟩, ?_⟩
  · beta_reduce
    have eq : (γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)) := by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p := f ∘ p) rfl (hf.comp hp)

end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated integrals on complex curves

Via analytic continuation and the initial value problem for iterated integrals.
Reverse chronological convention: the leading letter is integrated **last**.
We only need the definition on spaces with complex curve charts; to keep the
chart existence proof out of types, we specify arbitrary values elsewhere.

* `iteratedIntegral`: a complex number attached to a path class and a list of
  holomorphic 1-forms.
* `iteratedIntegral_deriv`: the key characterization by differentiation.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic

variable {C : Type*} [TopologicalSpace C] [Plots C]

open Iterated
variable {x y : C}

variable [IsAnalyticCurve C]

section Map

variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]

/-- Holomorphic functoriality. -/
theorem iteratedIntegral_map (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x)
    (l : List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have : (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl
      simp [this]
    · intro y γ
      refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp, ih]

end Map

/-! ## Single integrals -/

/-- Vanishing on loops gives a global holomorphic primitive.
We assume connectedness to test loops at one point only. -/
theorem exists_primitive [ConnectedSpace C] (x : C) (ω : OneForm C)
    (h : ∀ γ : πpath x x, iteratedIntegral γ [ω] = 0) :
    ∃ f, ∃ hf, OneForm.d f hf = ω := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  have hpc : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let γ (y : C) : πpath x y := .mk (PathConnectedSpace.somePath x y)
  let f y := iteratedIntegral (γ y) [ω]
  have u {y} (δ : πpath x y) : iteratedIntegral δ [ω] = f y := by
    apply add_right_cancel (b := iteratedIntegral (γ y).symm [ω])
    simp only [f, ← single_trans, h]
  have der (p : ℂ → C) z (hp : HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_, univ_mem, fun _ _ _ => u _⟩ hp rfl
  have hf y : HolAt f y := by
    obtain ⟨e, hy⟩ := IsAnalyticCurve.charts y
    rw [← e.left_inv hy, ← e.symm.regAt_comp_iff le_rfl (e.map_source hy), holAt_iff]
    have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f, hf, ?_⟩
  ext p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Algebra
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.IsFormBasis.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

attribute [local instance] SMulCommClass.of_commMonoid

section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]

lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end

lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]

end Omega

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _

namespace HdR

@[simp]
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]

end HdR

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

attribute [local instance] SMulCommClass.of_commMonoid

namespace HdR

@[simp]
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl

/-- Cohomology is compatible with field extension. -/
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w

end HdR

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance instSmoothCurveTensorProduct (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_SolMaps
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal and finite maps on affine points

* Points of localizations and the corresponding open embedding
* Properness and finite fibres for finite algebra extensions
-/

section
noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]

variable {B}

theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩

end Away

open Analytic

section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]

theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const

include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding

end AwayComplex

end OAI.NumberTheory.Transcendence.Sol
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_ShrinkSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instAwayHMulSQPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.toU_coe _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking an affine curve

For a smooth affine curve over a field of characteristic zero we need
cofinal charts by finite étale covers of punctured lines. We state the
projection and navigation specifications here:

* `Shrinking.projection`: a finite projection étale over 0, taking prescribed
  closed points to 0. Over a punctured line, this gives the desired cover.
* `Shrinking.inside`: basis of principal neighbourhoods of cover type.
* `CurveTopo`: charts, and lifting paths up to homotopy upon deleting finitely
  many points.
* `CurveConn`: comparison of geometric and analytic connectivity.

Also provides APIs for points, projection on complex points and so forth.
-/

section
noncomputable section

open Polynomial TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

variable (P : Projection k A)

variable {K : Type} [Field K] {ι : k →+* K}

lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl

lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good

section

variable [Algebra k[X] A] [IsScalarTower k k[X] A]

private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]

end

lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..

variable (σ : k →+* ℂ)

lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]

lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]

lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z

end Projection

open Analytic Topology

variable [SmoothCurve k A]

lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h

namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)

lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1

lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y

end Projection

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_ComparisonSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Words of regular forms; first comparison

Defines `regularWord` for an ordered list of regular forms and a homotopy
class of paths between two complex points, first listed form integrated last.
Provides length-one, multilinearity, and functoriality APIs.

`Perfect` specifies first comparison (de Rham's theorem for affine curves):
over any subfield of the complex numbers, integration identifies complexified
differentials modulo exact with all additive characters on the fundamental group,
assuming analytically connected.
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]

section

variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}

/-- Compatibility with maps, allowing also a change of base. -/
lemma mapTo (γ : πpath y z) (f : A →ₐ[k] B) (g : C(Sol σ B, Sol ι A))
    (h : ∀ p a, g p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : SMulCommClass K A B := .of_commMonoid ..
  have hg (p) : HolAt g p := by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord, regularWord, iteratedIntegral_map γ g hg,
    List.map_map, List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end

section

variable {B : Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z : Sol ι B}

lemma comp (γ : πpath y z) (f : A →ₐ[k] B) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, Sol.continuous_comp f⟩) w =
    regularWord γ (w.map (omegaMap f)) :=
  mapTo γ f _ (fun _ _ => rfl) w

lemma restrict [Algebra A B] [IsScalarTower k A B] (γ : πpath y z) (w : List Ω[A⁄k]) :
    regularWord (γ.map (Sol.restrictC A)) w =
    regularWord γ (w.map (omegaMap (IsScalarTower.toAlgHom k A B))) :=
  comp γ _ w
end

end regularWord


lemma cast_map_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {x y : X} (γ : πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ := by
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))

lemma regularWord.homeo {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {σ : K →+* ℂ} [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol σ B)]
    (γ : πpath x y) (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (h : ∀ p a, e p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, e.symm.continuous⟩) (w.map (omegaMapTo K f)) =
      regularWord γ w := by
  rw [← regularWord.mapTo _ f ⟨_,e.continuous⟩ h, ← regularWord.cast _
    (show x = _ from (e.apply_symm_apply x).symm)
    (show y = _ from (e.apply_symm_apply y).symm), cast_map_map_symm]

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_BasisSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

section
variable {C : Type*} [TopologicalSpace C]

namespace PathBasis
variable {α : Type*} (b : PathBasis C α)

include b in
theorem finite_loopChar [Finite α] (x : C) : Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm

include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

end PathBasis
end

namespace PathBasis

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)

variable [Perfect]

include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩

variable [FreeCurve]
variable (ι)

/-- Given a basis for de Rham, one can use the same index type on the Betti side. -/
theorem nonempty_of_basis (c : Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α) := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  obtain ⟨e⟩ := b'.indices_equiv c
  exact ⟨b'.reindex e⟩

end PathBasis

theorem FreeCover.loopChar [FreeCover] {k : Type} [Field k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x : A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨α, _, ⟨b⟩, _, he⟩ := FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x, by rwa [b.finrank_loopChar x]⟩

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

theorem pathBasis [Perfect] [FreeCurve] [SmoothCurve k A] (h : IsFormBasis ω)
    (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Nonempty (PathBasis (Sol ι A) α) :=
  PathBasis.nonempty_of_basis ι h.basis

end IsFormBasis

end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splittings of finite étale algebras

Given points over a fixed map R→S, evaluation at these points is a
candidate splitting. We collect criteria and formulas, particularly
with S a field. We also give a trace criterion for étaleness.

For covers, use `A.IsSplitting x` (over an arbitrary target ring) where
`x` enumerates fiber points. In particular over an algebraically closed field
use `A.isSplitting` for the identity enumeration; or over any field use
`IsSplitting.of_injective` / `isSplitting_of_card`. Methods include
`trace`, `charpoly`, `basis`, `matrix_mul` and `idempotent_zero`.
`A.traceDual b` is the dual basis for the trace pairing; `A.dual b` then
gives access to the generic API in `EtaleTrace.Dual`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Module Polynomial

variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}

open scoped Matrix
variable {I J : Type}

namespace EtaleTrace

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _

theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]

open KaehlerDifferential

end Dual

end EtaleTrace

namespace Sol.IsSplitting

variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)

include h d

theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e

end Sol.IsSplitting

end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

variable {A}

namespace IsSplitting

variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)

include h

theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)

variable [Fintype I]

theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card

theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a

theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'

end IsSplitting

section Field
variable (A) (τ : k →+* K) (z : K)

variable {A τ z}

theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..

end Field

namespace Change

variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)

theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)

end Change

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}

theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero

namespace Cover

variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]

theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]

theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Analytic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveComplex _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic finite covers

Using local holomorphic inverse for étale maps (`Geo.An.Etale`),
we show complex points of any finite cover give a covering space of
the punctured line, with projection holomorphic local isomorphism.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]

namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)

lemma isLocalHomeomorph_z : IsLocalHomeomorph (A.z (ι := ι)) :=
  HolIsoAt.isLocalHomeomorph (A.holIsoAt_z ι)

lemma coe_chart (x : A.Pt ι) : ⇑(A.chart ι x) = A.z :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.2

lemma chart_apply (x y : A.Pt ι) : A.chart ι x y = A.z y :=
  congrFun (A.coe_chart ι x) y

lemma z_chart_symm (x : A.Pt ι) {w : ℂ} (hw : w ∈ (A.chart ι x).target) :
    A.z ((A.chart ι x).symm w) = w :=
  (A.chart_apply ..).symm.trans ((A.chart ι x).right_inv hw)

lemma z_mem_chart_target (x : A.Pt ι) : A.z x ∈ (A.chart ι x).target := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).map_source (A.mem_chart_source ι x)

lemma chart_symm_z (x : A.Pt ι) : (A.chart ι x).symm (A.z x) = x := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).left_inv (A.mem_chart_source ι x)

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Covering
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Covering maps and monodromy

A few API additions to Mathlib's monodromy:

* Continuous lifts on a locally path connected domain are
  characterized by compatibility with monodromy.
* Coverings over such spaces embed fully faithfully into path actions.
  Also classification at a single fiber in the connected case.
* Lifting profinite paths to finite covers.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Topology

namespace Covering

variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}

theorem monodromy_lift (f : C(Y,X)) (g : Y → E) (hc : Continuous g)
    (h : ∀ y, p (g y) = f y) {u v : Y} (γ : πpath u v) :
    hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  exact hp.monodromy_eq_of_map_eq (γ.map ⟨g,hc⟩)
    (Path.Homotopic.Quotient.map_comp.symm.trans (πpath.map_congr _ h))

theorem continuous_lift_iff [LocallyPathConnectedSpace Y]
    (f : C(Y,X)) (g : Y → E) (h : ∀ y, p (g y) = f y) :
    Continuous g ↔ ∀ ⦃u v : Y⦄ (γ : πpath u v),
      hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  refine ⟨fun hc _ _ => monodromy_lift hp f g hc h, fun hg =>
    continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨e,hu,rfl⟩ := hp.isLocalHomeomorph (g u)
  obtain ⟨s,⟨hs,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis u).mem_iff.mp
    ((e.open_target.preimage f.continuous).mem_nhds (show f u ∈ _ from h u ▸ e.map_source hu))
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  let i : C(s,Y) := ⟨_,continuous_subtype_val⟩
  let a : s := ⟨u,mem_of_mem_nhds hs⟩
  let k := e.symm ∘ f
  have hk : ContinuousOn k s := e.continuousOn_symm.comp f.continuous.continuousOn hsub
  have hk' (v : s) : e (k v) = (f.comp i) v := e.right_inv (hsub v.property)
  have he : (⟨k a,hk' a⟩ : Pfiber e ((f.comp i) a)) = ⟨g a,h a⟩ := by
    exact Subtype.ext (show e.symm (f u) = g u by rw [← h, e.left_inv hu])
  refine (hk.congr ?_).continuousAt hs
  intro v hv
  let γ := ProPath.route (PathConnectedSpace.joined a ⟨v,hv⟩)
  have hl := monodromy_lift hp _ _ hk.domRestrict hk' γ
  erw [he, Path.Homotopic.Quotient.map_comp] at hl
  exact congrArg Subtype.val ((hg (γ.map i)).symm.trans hl)

section
variable {q : D → Y} (hq : IsCoveringMap q)

omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_proj {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : E) : q (total g a) = f (p a) :=
  (g (p a) ⟨a,rfl⟩).property

omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_apply {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : Pfiber p x) : total g a = (g x a).val := by
  obtain ⟨a,ha⟩ := a
  change p a = x at ha
  subst x
  rfl

/-- Full faithfulness (also across a map of bases). -/
theorem continuous_total [LocallyPathConnectedSpace X]
    (f : C(X,Y)) (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (h : (action hp).Map ((action hq).pull f) g) :
    Continuous (total g) := by
  have := locallyPath hp
  refine (continuous_lift_iff hq (f.comp ⟨p,hp.continuous⟩) _ (total_proj g)).mpr
    (fun {a b} Γ => ?_)
  rw [Path.Homotopic.Quotient.map_comp]
  exact (h _ ⟨a,rfl⟩).trans (congrArg _ (hp.monodromy_map Γ))

end

section
variable {q : D → X} (hq : IsCoveringMap q)

variable [LocallyPathConnectedSpace X]

theorem exists_continuous (g : ∀ x, Pfiber p x → Pfiber q x)
    (h : (action hp).Map (action hq) g) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (g x a).val := by
  refine ⟨total (f := id) g, continuous_total hp hq (.id X) g ?_,
    total_proj (f := id) g, fun _ => total_apply (f := id) g⟩
  intro x y γ a
  change (action hq).act (γ.map (.id X)) _ = _
  rw [πpath.map_id]
  exact h γ a

theorem exists_homeo (i : (action hp).Iso (action hq)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (i.e x a).val := by
  obtain ⟨f,cf,hf,ef⟩ := exists_continuous hp hq (fun x => i.e x) (fun _ _ => i.commutes)
  obtain ⟨g,cg,_,eg⟩ := exists_continuous hq hp (fun x => i.symm.e x)
    (fun _ _ => i.symm.commutes)
  refine ⟨⟨⟨f,g,?_,?_⟩,cf,cg⟩,hf,ef⟩
  · intro a
    rw [show f a = _ from ef (p a) ⟨a,rfl⟩, eg]
    simp
  · intro b
    rw [show g b = _ from eg (q b) ⟨b,rfl⟩, ef]
    simp

theorem exists_homeo_loops [PathConnectedSpace X]
    (e : Pfiber p x ≃ Pfiber q x)
    (he : ∀ (γ : πpath x x) a, hq.monodromy γ (e a) = e (hp.monodromy γ a)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧ ∀ a : Pfiber p x, f a = (e a).val := by
  obtain ⟨i,rfl⟩ := PathAction.isoOfLoops (action hp) (action hq) e he
  obtain ⟨f,hf,ef⟩ := exists_homeo hp hq i
  exact ⟨f,hf,ef x⟩

end

end Covering

/-! ## Profinite lifting through finite covers -/

universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}

namespace Covering

variable {p : E → X} (hp : IsCoveringMap p)

section
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

theorem monodromy_fst (γ : πpath x y) (a : A) :
    (covering_fst A).monodromy γ ⟨(x,a),rfl⟩ = ⟨(y,a),rfl⟩ := by
  simpa using monodromy_lift (covering_fst A) (.id X) (·,a) (by fun_prop) (fun _ => rfl) γ

end

theorem trivial_of_monodromy [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (h : ∀ (γ : πpath x x) (a : Pfiber p x), hp.monodromy γ a = a) :
    ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a := by
  have := (hp x).discreteTopology_fiber
  let e : Pfiber p x ≃ Pfiber (Prod.fst : X × Pfiber p x → X) x :=
    { toFun := fun a => ⟨(x,a),rfl⟩
      invFun := fun a => a.val.2
      left_inv _ := rfl
      right_inv a := Subtype.ext (Prod.ext a.property.symm rfl) }
  obtain ⟨f,hf,_⟩ := exists_homeo_loops hp (covering_fst _) e (fun γ a => by
    rw [h]
    exact monodromy_fst _ γ a)
  exact ⟨f,hf⟩

include hp in
theorem trivial_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) : ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a :=
  trivial_of_monodromy hp x (fun γ a => by
    rw [Subsingleton.elim γ (.refl x), hp.monodromy_refl]; rfl)

end Covering

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_Route
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multi-embedding route

Common setup for arcs physically realized by paths on the curve.
We specify frames at a number of complex embeddings, and a compatibility
of this setup with transition data.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix KaehlerDifferential

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}

namespace Family

variable (F : Family A α V) [Finite α] [DecidableEq α]

variable {F} {t : Transition (Word α n)} (R : F.Route t)

namespace Route

include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ, t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite := by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ, h, rfl | rfl⟩
  · exact .inl ⟨_, (R.src h).period.symm⟩
  · exact .inr ⟨_, (R.dst h).period.symm⟩

end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MumfordTate_M_RHRadial
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl

end Moderate

/-- Polynomial Gronwall along an outward-running parameter. -/
lemma power_bound [NormedSpace ℝ E] {f : ℝ → E} {K R C : ℝ} {n : ℕ}
    (h : ∀ t, R ≤ t → ∃ d, HasDerivAt f d t ∧ t * ‖d‖ ≤ K * ‖f t‖)
    (hR : 0 < R) (hC : 0 < C) (h0 : ‖f R‖ ≤ C * R ^ n) (hn : K < n) :
    ∀ u, R ≤ u → ‖f u‖ ≤ C * u ^ n := by
  intro u hu
  have d (t : ℝ) (ht : R ≤ t) : HasDerivAt f (deriv f t) t := by
    obtain ⟨y, hy, -⟩ := h t ht
    rw [hy.deriv]
    exact hy
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    (f' := deriv f)
    (fun t ht => (d t ht.1).hasDerivWithinAt)
    (B := fun t => C * t ^ n) (B' := fun t => C * (n * t ^ (n - 1))) h0
    (fun t => (hasDerivAt_pow n t).const_mul C) ?_
    (right_mem_Icc.mpr hu)
  intro t ht he
  have hp := hR.trans_le ht.1
  obtain ⟨y, hy, hy'⟩ := h t ht.1
  rw [hy.deriv, ← mul_lt_mul_iff_right₀ hp]
  apply hy'.trans_lt
  rw [he]
  apply (mul_lt_mul_of_pos_right hn (mul_pos hC (pow_pos hp n))).trans_eq
  cases n with
  | zero => simp
  | succ n => rw [pow_succ, Nat.add_sub_cancel]; ring

variable {S : Finset ℂ} {x : U S}

open Path.Homotopic.Quotient Metric in
/-- Continue a path class over a convex parameter domain. -/
lemma continue_on_convex [NormedSpace ℝ E] {s : Set E} {y : E → U S} {u : E}
    (hs : Convex ℝ s) (ho : IsOpen s) (hy : ContinuousOn y s)
    (hu : u ∈ s) (p : πpath x (y u)) :
    ∃ q : ∀ t, πpath x (y t), q u = p ∧
      ∀ t ∈ s, ∀ᶠ t' in 𝓝 t, q t' = (q t).trans (direct (y t) (y t')) := by
  classical
  let Y : C(s, U S) := ⟨fun t => y t, hy.domRestrict⟩
  let path (t t' : s) := segPath t t' (hs.segment_subset t.prop t'.prop)
  let q (t : E) : πpath x (y t) := if ht : t ∈ s then
    p.trans ((path ⟨u, hu⟩ ⟨t, ht⟩).map Y) else direct x _
  refine ⟨q, ?_, fun t ht => ?_⟩
  · simp [q, hu, path]
    exact trans_refl p
  obtain ⟨r, hr, hr'⟩ := isOpen_iff.mp (isOpen_U S) _ (y t).prop
  have h := (continuous_subtype_val.continuousAt.comp
    (hy.continuousAt (ho.mem_nhds ht))).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht, ball_mem_nhds t hδ] with t' ht' ht'δ
  have e : (path ⟨t, ht⟩ ⟨t', ht'⟩).map Y = direct (y t) (y t') := by
    dsimp only [path]
    rw [segPath, ← mk_map]
    refine eq_direct (convex_ball ..) hr' fun b => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) ht'δ
      (segPathRep_mem (x := (⟨t, ht⟩ : s)) (y := ⟨t', ht'⟩) _ b))
  dsimp only [q]
  rw [dite_eq_left ht, dite_eq_left ht', ← e, trans_assoc, ← πpath.map_trans]
  congr 2
  exact πpath.allEq_of_convex hs _ _

variable {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}

lemma compact_branch_bound {s : Set ℂ} (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ p : πpath x (y z),
      ContinuousAt (fun w => f w (p.trans (direct (y z) (y w)))) z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ s, ∃ p, ‖f z p‖ ≤ M := by
  refine hs.induction_on (p := fun t => ∃ M : ℝ, 0 < M ∧ ∀ z ∈ t, ∃ p, ‖f z p‖ ≤ M)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨M, hM, hb⟩
    exact ⟨M, hM, fun z hz => hb z (huv hz)⟩
  · rintro u v ⟨M, hM, hu⟩ ⟨N, _, hv⟩
    refine ⟨max M N, lt_max_of_lt_left hM, ?_⟩
    rintro z (hz|hz)
    · exact (hu z hz).imp fun _ => le_max_of_le_left
    exact (hv z hz).imp fun _ => le_max_of_le_right
  · intro z hz
    obtain ⟨p, hp⟩ := h z hz
    obtain ⟨M, hM⟩ := exists_gt ‖f z (p.trans (direct (y z) (y z)))‖
    exact ⟨_, hp.norm.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hM),
      M, (norm_nonneg _).trans_lt hM, fun _ hw => ⟨_, le_of_lt hw⟩⟩

open Metric

variable [NormedSpace ℂ E]

/-- Some choice of branches gives moderate growth if we have a
regular-singular type estimate on derivatives. -/
theorem moderate_branch {K : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ K * ‖f z p‖) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨n, hn⟩ := exists_nat_gt K
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hrp := inv_pos.mpr hr
  obtain ⟨R, hR⟩ := exists_gt r⁻¹
  have hRp := hrp.trans hR
  have hδ := inv_pos.mpr hRp
  obtain ⟨M, hM, hM'⟩ := compact_branch_bound (f := f) (isCompact_sphere a R⁻¹) (by
    intro z hz
    have hz' : z ∈ ball a r ∩ {a}ᶜ := by
      rw [mem_sphere] at hz
      refine ⟨?_, dist_pos.mp (hδ.trans_eq hz.symm)⟩
      rwa [mem_ball, hz, inv_lt_comm₀ hRp hr]
    obtain ⟨d, hd, -⟩ := (hr' hz').2 (direct x _)
    exact ⟨_, hd.continuousAt⟩)
  let C := M / R ^ n
  have hC : 0 < C := div_pos hM (pow_pos hRp n)
  have hC' : C * R ^ n = M := div_mul_cancel₀ M (pow_pos hRp n).ne'
  suffices bound : ∀ z ∈ ball a R⁻¹ ∩ {a}ᶜ, ∃ p, ‖f z p‖ ≤ C * ‖z - a‖⁻¹ ^ n by
    let : ∀ z, Nonempty (πpath x (y z)) := fun _ => ⟨direct _ _⟩
    choose! p hp using bound
    refine ⟨p, n, .of_bound C (Metric.mem_nhdsWithin_iff.mpr ⟨_, hδ, fun z hz => ?_⟩)⟩
    simpa only [Set.mem_ofPred_eq, norm_pow, norm_inv] using hp z hz
  intro z hz
  -- Radial path
  let u := ‖z - a‖⁻¹
  have hz' : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hu : R ≤ u := ((lt_inv_comm₀ hRp hz').mpr (mem_ball_iff_norm.mp hz.1)).le
  let v := u • (z - a)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (hRp.le.trans hu)]
    exact inv_mul_cancel₀ hz'.ne'
  let w (t : ℝ) := a + t⁻¹ • v
  have hwu : w u = z := by
    dsimp only [w, v]
    rw [inv_smul_smul₀ (hRp.trans_le hu).ne', add_sub_cancel]
  have rad {t : ℝ} (ht : 0 < t) : ‖w t - a‖ = t⁻¹ := by
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, hv, mul_one]
    exact Real.norm_of_nonneg (inv_pos.mpr ht).le
  have der {t : ℝ} (ht : 0 < t) :
      HasDerivAt w ((-(t ^ 2)⁻¹) • v) t :=
    ((hasDerivAt_inv ht.ne').smul_const v).const_add a
  have disk {t : ℝ} (ht : r⁻¹ < t) : w t ∈ ball a r ∩ {a}ᶜ := by
    have ht' := hrp.trans ht
    constructor
    · rwa [mem_ball_iff_norm, rad ht', inv_lt_comm₀ ht' hr]
    exact dist_pos.mp (by rw [dist_eq_norm, rad ht']; exact inv_pos.mpr ht')
  have sphereR : w R ∈ sphere a R⁻¹ := mem_sphere_iff_norm.mpr (rad hRp)
  obtain ⟨p, hp⟩ := hM' _ sphereR
  have cont : ContinuousOn (fun t => y (w t)) (Ioi r⁻¹) :=
    fun _ ht => ((hr' (disk ht)).1.comp (der (hrp.trans ht)).continuousAt).continuousWithinAt
  obtain ⟨q, hqR, hq⟩ := continue_on_convex (convex_Ioi _) isOpen_Ioi cont hR p
  suffices ∃ p, ‖f (w u) p‖ ≤ C * u ^ n by rwa [hwu] at this
  refine ⟨q u, power_bound (f := fun t => f (w t) (q t)) ?_ hRp hC
    (by rwa [hqR, hC']) hn _ hu⟩
  intro t ht
  have ht1 := hR.trans_le ht
  have ht0 := hrp.trans ht1
  obtain ⟨d, hd, hd'⟩ := (hr' (disk ht1)).2 (q t)
  refine ⟨_, (hd.scomp _ (der ht0)).congr_of_eventuallyEq ?_, ?_⟩
  · exact (hq _ ht1).mono fun t' ht' => congrArg (f (w t')) ht'
  rw [norm_smul, norm_smul, hv, mul_one, norm_neg, norm_inv, Real.norm_of_nonneg (sq_nonneg t),
    ← mul_assoc, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  rwa [rad ht0] at hd'

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Liouville
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Entire functions of polynomial growth are polynomials
-/

section
noncomputable section

open Bornology Filter Asymptotics Polynomial

namespace Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

/-- **Liouville's theorem**, polynomial-growth version: an entire function
that grows at most polynomially at infinity is a polynomial. -/
theorem exists_sum_of_isBigO_pow {f : ℂ → E} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range (n + 1), z ^ i • c i := by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    obtain ⟨C, hC⟩ := hb.bound
    simp only [pow_zero, norm_one, mul_one] at hC
    obtain ⟨s, hs, ho⟩ := mem_cocompact.mp hC
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
    have b : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C D, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ s
      · exact le_max_of_le_right (hD z hz)
      exact le_max_of_le_left (ho hz)
    exact ⟨fun _ => f 0, fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact h.differentiableOn
    have b : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      obtain ⟨C, hC⟩ := hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖, ?_⟩
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz h1
      replace h1 : 1 ≤ ‖z‖ := h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1), ← norm_smul]
      have e := sub_smul_dslope f 0 z
      rw [sub_zero] at e
      rw [e, mul_left_comm, ← norm_mul, ← pow_succ', add_mul]
      apply (norm_sub_le ..).trans
      refine add_le_add hz (le_mul_of_one_le_right (norm_nonneg _) ?_)
      rw [norm_pow]
      exact one_le_pow₀ h1
    obtain ⟨c, hc⟩ := ih d b
    refine ⟨(Nat.casesOn · (f 0) c), fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', mul_smul, ← Finset.smul_sum, pow_zero, one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1), z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))

/-- **Liouville's theorem**, polynomial-growth version. -/
theorem exists_polynomial_of_isBigO {f : ℂ → ℂ} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  obtain ⟨c, hc⟩ := h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1), monomial i (c i), ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

end Differentiable
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Tame
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame functions on coverings

By `TameFn` here we mean holomorphic with moderate growth at the
punctures. We test growth along meromorphic approaches, requiring
moderate growth along arbitrary pointwise lifts (the convenient
form for taking traces). We show they give exactly elements of
finite covers over ℂ.
-/

section
noncomputable section

open Polynomial Filter Topology Bornology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

lemma pow {E : Type*} [NormedRing E] {f : ℂ → E} {a : ℂ}
    (hf : Moderate f a) (n : ℕ) : Moderate (fun z => f z ^ n) a := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

-- Promoted from private lemma in PV.
lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
    (hd : DifferentiableAt ℂ d a) (h0 : d a = 0) (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, DifferentiableAt ℂ (fun z => d z ^ n * f z) a := by
  have dd : d =O[𝓝[≠] a] (· - a) := by
    simpa only [h0, sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F := fun z => d z ^ (n + 2) * f z
  have F0 : F a = 0 := by simp [F, h0]
  have sf : slope F a =O[𝓝[≠] a] (· - a) := by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module, F0, sub_zero, smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr hz
      rw [add_comm n, pow_add, mul_assoc _ ((z - a)^n), ← mul_pow, mul_inv_cancel₀ this,
        one_pow, mul_one, sq, inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {a}ᶜ) (a := a) tendsto_id).sub_const a

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate

namespace OAI.NumberTheory.Transcendence.Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {k : Type} [Field k]

namespace Line
variable (L : Line ℂ)

lemma rational {f : L.Base → ℂ} (h : TameFn Subtype.val f) :
    ∃ r : L.R, ∀ z, L.baseEval z r = f z := by
  let S := L.poles (RingHom.id ℂ)
  have hco : (fun w => (toU S w : ℂ)) =ᶠ[cofinite] id :=
    S.finite_toSet.eventually_cofinite_notMem.mono fun _ => coe_toU
  let g (n : ℕ) (w : ℂ) := L.d.eval w ^ n * f (toU S w)
  have hd (w : ℂ) : DifferentiableAt ℂ (fun w => L.d.eval w) w :=
    (L.d.hasDerivAt w).differentiableAt
  have aux : ∀ᶠ n in atTop, ∀ a ∈ S, DifferentiableAt ℂ (g n) a := by
    refine (eventually_all_finset _).mpr fun a ha =>
      Moderate.pole_extend (hd a) ((L.mem_poles ..).mp ha)
        (h.growth (s := toU S) (analyticAt_id.meromorphicAt.congr ?_))
    exact hco.symm.filter_mono (nhdsNE_le_cofinite a)
  obtain ⟨n,hn⟩ := aux.exists
  have ent : Differentiable ℂ (g n) := by
    intro a
    by_cases ha : a ∈ S
    · exact hn a ha
    let z : U S := ⟨a, ha⟩
    refine ((hd a).pow n).mul (h.hol (s := toU S) ?_ ?_).differentiableAt
    · change ContinuousAt (toU S) z
      rw [ContinuousAt, toU_coe]; exact tendsto_toU _
    · exact analyticAt_id.congr (EventuallyEq.symm (eventually_coe_toU z))
  have hi : Moderate (fun w => g n w⁻¹) 0 := by
    have e : (fun w => (toU S w⁻¹ : ℂ)) =ᶠ[𝓝[≠] 0] Inv.inv :=
      (hco.comp_tendsto inv_injective.tendsto_cofinite).filter_mono (nhdsNE_le_cofinite _)
    have m : MeromorphicAt (Subtype.val ∘ toU S ∘ Inv.inv) 0 :=
      analyticAt_id.meromorphicAt.inv.congr e.symm
    refine Moderate.mul (Moderate.pow ?_ n) (h.growth m)
    apply ((L.tame_baseEval (algebraMap ℂ[X] L.R L.d)).growth m).congr
    filter_upwards [e] with w ew
    rw [Function.comp_apply, Function.comp_apply, L.sol_poly, L.baseEval_t, ew]; rfl
  obtain ⟨k,hk⟩ := hi
  have hb : g n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨q,-,hq⟩ := ent.exists_polynomial_of_isBigO hb
  obtain ⟨r,hr⟩ := (L.d_unit.pow n).exists_left_inv
  refine ⟨r * algebraMap ℂ[X] L.R q, fun z => ?_⟩
  have he : L.baseEval z r * L.d.eval z.val ^ n = 1 := by
    simpa only [map_mul, map_pow, map_one, L.sol_poly, L.baseEval_t] using! congrArg (L.baseEval z) hr
  rw [map_mul, L.sol_poly, L.baseEval_t]
  change _ * q.eval z.val = _
  rw [← hq]; unfold g; rw [toU_coe, ← mul_assoc, he, one_mul]

end Line

end OAI.NumberTheory.Transcendence.Curves


namespace OAI.NumberTheory.Transcendence.Curves

variable {X : Type} [TopologicalSpace X] {S : Finset ℂ}
    {p : X → U S}

lemma TameFn.trace {f : X → ℂ} (hf : TameFn (Subtype.val ∘ p) f)
    (hp : FinCovering p) :
    TameFn Subtype.val (fun a => ∑ᶠ x : Pfiber p a, f x.val) := by
  have := hp.finite
  let (a : U S) : Fintype (Pfiber p a) := Fintype.ofFinite _
  let lift (s : ℂ → U S) (a : ℂ) (x : Pfiber p (s a)) (w : ℂ) :=
    (hp.covering.monodromy (direct _ (s w)) x).val
  have key s a : (fun b => ∑ᶠ x : Pfiber p b, f x.val) ∘ s =
      fun w => ∑ x, f (lift s a x w) := by
    funext w
    rw [Function.comp_apply, finsum_eq_sum_of_fintype]
    exact (((Covering.action hp.covering).act (direct (s a) (s w))).sum_comp
      (fun x => f x.val)).symm
  have proj s a x : (Subtype.val ∘ p) ∘ lift s a x = Subtype.val ∘ s :=
    funext fun w => congrArg Subtype.val (hp.covering.monodromy (direct _ (s w)) x).property
  constructor
  · intro s a hs h
    rw [key s a]
    refine Finset.analyticAt_fun_sum _ fun x _ => hf.hol ?_ (by rwa [proj])
    unfold ContinuousAt
    have : lift s a x a = x.val := by simp [lift, hp.covering.monodromy_refl]
    rw [this]; exact (hp.covering.tendsto_monodromy_direct x).comp hs
  · intro s a h
    rw [key s a]
    exact Moderate.sum fun x _ => hf.growth (by rwa [proj])

namespace Cover

variable {L : Line ℂ} (A : Cover L)
local notation "ι" => RingHom.id ℂ

lemma pt_baseEval (x : L.Base) (p : A.Fiber ι x.val) (r : L.R) :
    p.val (algebraMap L.R A r) = L.baseEval x r := by
  have e : A.res p.val = L.baseEval x := L.sol_ext (p.property.trans (L.baseEval_t _).symm)
  exact DFunLike.congr_fun e r

lemma algebraize {f : A.Pt ι → ℂ} (h : TameFn A.z f) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  classical
  let b := A.basis
  let c := A.traceDual b
  have hcoeff i : ∃ r : L.R, ∀ x : L.Base,
      L.baseEval x r = ∑ p : A.Fiber ι x.val, f p.val * p.val (c i) := by
    obtain ⟨r,e⟩ := L.rational ((h.mul (A.tame_eval ι (c i))).trace (p := A.proj ι) (A.proj_finCovering ι))
    refine ⟨r,fun x => ?_⟩
    rw [e x, ← finsum_comp_equiv (A.projFiber ι x).symm, finsum_eq_sum_of_fintype]
    rfl
  choose r hr using hcoeff
  refine ⟨∑ i, b i * algebraMap L.R A (r i), ?_⟩
  suffices ∀ x : L.Base, ∀ p : A.Fiber ι x.val,
      p.val (∑ i, b i * algebraMap L.R A (r i)) = f p.val from
    fun p => this (A.proj ι p) ⟨p,rfl⟩
  intro x p
  have dot := (A.isSplitting (L.eval_isUnit_coe ι x).ne_zero).dot b p
  simp only [map_sum, map_mul, A.pt_baseEval x p, hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold c
  simp_rw [mul_left_comm (p.val (b _)) (f _), ← Finset.mul_sum, dot]
  simp

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary Taylor series on étale covers of punctured lines

* `A.taylor p : A.Pt ...` is the ring hom giving the series at a point
  (with respect to the pulled-back coordinate, parameter positive).
* `A.jets a l` gives jets on all sheets at `a`, truncation length `l`.
* `A.hasse n` is the corresponding Hasse derivative on `A`.
* `A.δ` is derivative w.r.t. the coordinate.
* `A.ω` identifies `A` with its Kähler differentials over the base field.

No characteristic assumption needed here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}

attribute [local instance] etale_poly

section Hasse

/-- Naturality with simultaneous change of cover and of base field. -/
theorem hasse_naturality {k' : Type} [Field k'] {L' : Line k'} (B : Cover L')
    (σ : k →+* k') (f : A →+* B)
    (hk : ∀ c, f (algebraMap k A c) = algebraMap k' B (σ c)) (ht : f A.t = B.t)
    (n : ℕ) (x : A) : B.hasse n (f x) = f (A.hasse n x) := by
  let p : A.Pt ((algebraMap k' B).comp σ) := ⟨f, hk⟩
  have : A.taylor p x = B.τ (f x) := by
    apply taylor_eq _ _ (B.τ.toRingHom.comp f) _ _ _ x
    · simp [hk]
    · simp [z, p, ht]
    · simp [p]
  rw [← coeff_τ, ← this, coeff_taylor]; rfl

end Hasse

/-- Chain rule test along a point; no explicit algebra instances on the target needed. -/
theorem derivation_at (p : A.Pt ι) (d : A → M)
    (hadd : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = p x * d y + p y * d x)
    (hk : ∀ c : k, d (algebraMap k A c) = 0)
    (x : A) : d x = p (A.δ x) * d A.t := by
  let := ι.toAlgebra
  let := p.toRingHom.toAlgebra
  let : IsScalarTower k A M := .of_algebraMap_eq fun c => (p.commutes c).symm
  let d' : Derivation k A M := {
    toFun := d
    map_add' := hadd
    map_smul' := by
      intro c y
      rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Sol.commutes]
      rfl
    leibniz' := hmul
    map_one_eq_zero' := by simpa using hk 1 }
  exact derivation_apply A d' x

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Lcm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_FormalHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear height growth for formal series & holonomies

`LinearJetHeight` means the joint affine height of coefficients through degree n
is O(n+1). The condition is preserved by arithmetic, and also by integration
(lcm estimate). We apply it to formal holonomy series, both directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PowerSeries Real Emb

variable {K : Type*} [Field K] [CharZero K]

namespace LinearJetHeight

variable {f g : K⟦X⟧}

lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]

variable [Algebra.IsAlgebraic ℚ K]

lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)

end LinearJetHeight

variable [Algebra.IsAlgebraic ℚ K]

lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Curves

open Arith PowerSeries

/-- Lift word series lying in a subring; apply for inverting a normalized frame. -/
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by ext l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property

namespace FormalHol

variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}

lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem

lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l

end FormalHol

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Change
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series under base extension
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change

variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)

@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a

@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a

section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}

theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]

end

variable {R : Type} [CommRing R] {ι' : k' →+* R}

@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _

theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp

end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_FrameDefs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sections on a finite cover

`A.reg` is the normalization over the affine line, `A.W n` the corresponding
global sections with pole bound n at infinity (using power-series points).
A frame is an `L.R`-basis giving a splitting: sections are uniquely polynomial
combinations with known degree bounds.
We use these notions in characteristic zero, so that tame Puiseux expansions suffice.
`Frame.regBasis` is the corresponding basis over the polynomial ring and
`Frame.WBasis` a monomial basis of `A.W n`. Their coordinates extract from
`Frame.coordPoly`. Existence of frames will be proved separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

open HahnSeries
open scoped LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

variable {A} {m n : ℤ} {a b : A}

variable (A)

variable {A}

variable (A)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

theorem mem_reg (i : ι) : F i ∈ A.reg := (F.mem_W i).1

variable (n)

theorem finrank_W [Fintype ι] :
    finrank k (A.W n) = ∑ i, (n - F.wt i + 1).toNat := by
  rw [finrank_eq_card_basis (F.WBasis n)]
  simp [WIdx]

variable {κ : Type}

variable {n}

include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MumfordTate_Laurent_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Cusp.overfield_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance instIsScalarTowerPolynomial_solutions [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

end Algebra

/-! ## Lower bounds on the order -/

variable {x y : R⸨X⸩} {m n : ℤ}

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

/-! ## Coefficient maps -/

variable (f : R →+* S)

variable {f}

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

/-! ## Expansion `X ↦ X^e` -/

variable (e d : ℕ+)

/-! ## Rescaling `X ↦ u * X` -/

variable (u v : Rˣ)

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

end LaurentSeries
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Branch
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal branches near a point (or infinity) on a finite cover

* `Line.coord x e` is $x+X^e$ for a finite center, $X^{-e}$ for infinity.
* `L.subst ι x e` evaluates the line at that coordinate, giving Laurent series.
* `A.Branch ι x e` is a point on the finite cover above that coordinate;
  evaluate as `p.val a`.
* `A.Unwinds ι x e` says we have as many such points as possible.
  `A.exists_unwinds ι x` over an algebraically closed field in characteristic 0,
  for some positive ramification index, follows from Puiseux.

This file also computes coefficients and orders of polynomials under substitution.
We then combine local tests for elements of A:
* `reg_of_branch` and `Branch.hasOrder_some`: regularity (integrality over the
  polynomial ring) iff all branches over finite points are bounded. It is enough to check
  unwinding branches over the zeros of d.
* `mem_W_iff_charpoly`: the pole-order filtration is exactly characterized by
  degree bounds for characteristic polynomial coefficients.
  `A.chi a i` is the i-th coefficient as a polynomial (for regular a).
* `Unwinds.initial`: when all branches above a fixed point have order ≥n, their
  n-th coefficients are roots of a monic polynomial with coefficients read from
  the characteristic polynomial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open LaurentSeries HahnSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Cover

variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)

variable {A ι x e}

theorem IsSplitting.unwinds {I : Type} [Fintype I] {b : I → A.Branch ι x e}
    (h : A.IsSplitting b) : A.Unwinds ι x e := by
  rw [Unwinds, ← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
  exact h.card

namespace Branch

variable (p : A.Branch ι x e)

theorem ext {p q : A.Branch ι x e} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (DFunLike.ext _ _ h)

theorem expand_injective (d : ℕ+) :
    Function.Injective (fun p : A.Branch ι x e => p.expand d) := fun _ _ h =>
  ext fun a => LaurentSeries.expand_injective d
    (DFunLike.congr_fun (congrArg Subtype.val h) a)

theorem rescale_bijective (u : Kˣ) (hu) :
    Function.Bijective (fun p : A.Branch ι x e => p.rescale u hu) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    ext fun a => LaurentSeries.rescale_injective u
      (DFunLike.congr_fun (congrArg Subtype.val h) a)

end Branch

theorem splitting_branches_of_injective {I : Type} [Fintype I]
    {b : I → A.Branch ι x e} (hb : Function.Injective b)
    (h : Fintype.card I = A.deg) : A.IsSplitting b :=
  .of_injective (Line.eval₂_coord_ne x e ι L.ne) hb h

namespace Unwinds
variable (h : A.Unwinds ι x e)
include h

theorem splitting_expand (d : ℕ+) :
    A.IsSplitting (fun p : A.Branch ι x e => p.expand d) :=
  splitting_branches_of_injective (Branch.expand_injective d) h

theorem expand (d : ℕ+) : A.Unwinds ι x (d*e) :=
  (h.splitting_expand d).unwinds

theorem of_dvd {d : ℕ+} (hd : e ∣ d) : A.Unwinds ι x d := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm]
  exact h.expand c

end Unwinds

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_RCost_TracePoly
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace of sections on a finite cover

Trace on `A` of an integral element is a polynomial (integrality over k[X]).
With a frame, this is immediate from coordinates. Here we record API using that argument.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

include F

theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i

theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)

theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h

variable {R : Type*} [CommRing R] {σ : k →+* R}

theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]

end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Spectral
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sup norm of sections over a disk

The spectral norm is the sup norm over sheet values on the closed disk, omitting
punctures. Basic inequalities here, using regularity (integrality) to ensure boundedness.
Usually the target field is algebraically closed and nontrivially normed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial
open scoped NNReal

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)

theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..

theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..

private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)


private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)

variable {A ι c r}

theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)

theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩

theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)

section
variable (A ι c r)

@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)

@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

variable {L : Type*} [Field L]

theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)

variable (L) [Algebra A L] [IsFractionRing A L]

theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _

end Fractions

end Gauss

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _

end

variable {Ω : Type*} [NormedField Ω]

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

variable [IsUltrametricDist Ω]

theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)

theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']

omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩

theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx

variable [IsUltrametricDist Ω]

theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩

end IsGauss

theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i

theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX

theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_SpectralKit
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral and window inequalities: local interface

Spectral norm = maximum modulus over sheets above a disk, omitting punctures.

`Cover.SpectralKit` for characteristic zero, complex and finite places:
* `.complex`, `.finite`: trace test, growth off disk.
* `.diskComplex`, `.diskFinite`: Cauchy estimates and short-window bounds.
* `.gauss`: to test spectral norm it suffices to consider a Gauss fiber.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)

namespace SpectralBounds

variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p

/-- If a disk is contained in the dilation of another by s,
the norm there is at most s^n times the norm on the other for degree n. -/
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)

theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id

end SpectralBounds

open PowerSeries

theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_WindowKit
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic window estimates: interface

See `Window` for the local hypotheses and bounds at one center, and `WindowKit`
for how the constants are controlled.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open PowerSeries LaurentSeries Arith Real
attribute [local instance low] HahnSeries.powerSeriesAlgebra

variable {L : Line qbar}

theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_JetHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear height growth for expansions of functions

Qualitative consequence of the more precise window estimates.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Arith PowerSeries Real

/-- With loss b for short jets after clearing, estimate series at another center. -/
theorem Window.series_le {L : Line qbar} {A : Cover L} {a c : qbar}
    {v : Emb qbar} {l : ℝ} (ha : A.Window a v l) (hc : A.Window c v l)
    {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
    {b : ℝ} (h : ∀ j, v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p : A.Fiber (.id _) c) {i m : ℕ} (him : i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ exp ((2 * n + r + 2 + m) * l + b) := by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← exp_add, ← add_mul, ← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith) ha.nonneg) _)

variable [WindowKit]

private theorem jetHeight_id {L : Line qbar} (A : Cover L) (p : A.Pt (.id qbar)) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  let a := A.z p
  let J := A.jets a (n+1) (L.d ^ r • x)
  let g := A.deg.factorial
  have ha : L.d.eval a ≠ 0 := (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩ := WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩ := h g
  specialize h (A := A) (.inr rfl)
  have hC' : 0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ := affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ, fun m => ?_⟩
  have b1 := b.mul (by positivity : 0 ≤ 2 * (n : ℝ) + r + 2 + m)
  have b2 := Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J), mul_right_comm _ (C * _) ((m : ℝ) + 1)]
  gcongr
  · rw [mul_add, mul_one, add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)

/-- Taylor coefficients at an algebraic point have linear joint height growth. -/
theorem taylor_height {k : Type} [Field k] {L : Line k} (A : Cover L)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : k →+* K} (p : A.Pt ι) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  let e := A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ, ← taylor_map,
    ← e.taylor_pt_symm (ι' := .id _) (p.map σ)]
  exact jetHeight_id _ _ _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_RationalGrowth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Growth bounds over normed fields

Elementary inequalities for use in finite cover estimates. DFT bounding
coefficients by values. Bounding moduli by power sums. Growth of complex
sheet values in terms of distance from punctures.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates

open Polynomial Filter
open scoped Topology

/-! ## Dense values and left limits -/

section

variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]

theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]

theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩

end

/-! ## Fourier bound -/

theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)

theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')

/-- Coefficient bound from values on one circle. -/
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])

theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i

/-- You can exclude finitely many bad centers when bounding values in an open set. -/
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs

/-! ## Spectral radius by traces

If all the power sums tend to zero then 1 can't be among the points:
apply a polynomial in the shift operator to annihilate all points except 1.
-/

section

variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]

theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)

/-- Bound moduli by power sum estimates, allowing an affine-linear prefactor. -/
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i

end

section

variable {K : Type*} [NormedField K]

theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound

/-- Evaluate power sum polynomials of linearly increasing degree.
Pointwise evaluation loses a linear factor, which doesn't affect the conclusion. -/
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring

/-! ## Rational growth -/

/-- Lower bound at distance at least r from all roots. -/
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg

/-- Constant modulus on an ultrametric open disk free of roots. -/
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]

end

end DiskEstimates

namespace Line

open DiskEstimates Polynomial

variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)

theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb

theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring

end Line

open Polynomial

theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))

namespace Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)

theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)

open Filter

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_HolMat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holonomic transport on a finite cover

Basic estimates: polynomial growth along direct edges; entries at algebraic
centers have algebraic Taylor series of linear jet height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix KaehlerDifferential Filter Set
open scoped Topology

variable {k : Type} [Field k] {α : Type*}

namespace Cover

variable {L : Line k} (A : Cover L) {ι : k →+* ℂ}

open Analytic

variable (w : α → Ω[A⁄k]) (n : ℕ) (x : U (L.poles ι)) (a : A.Fiber ι x)

open PowerSeries FormalHol
variable {K K' : Type*} [Field K] [Field K'] {σ : k →+* K}

section

variable [Finite α] [DecidableEq α]

theorem forward_coe (y : U (L.poles ι)) :
    A.forward w n x a y = holMat w n (A.lift (direct x y) a) := by
  rw [forward, toU_coe]

theorem constant_holMatSeries (p : A.Pt σ) :
    GeneralLinearGroup.map (constantCoeff (R := K)) (A.holMatSeries w n p) = 1 := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map constantCoeff = 1
  rw [holMatSeries_val, Series.map_leftMatrix, holSeries, constantCoeff_frame, map_one]

theorem holMatSeries_inv_val (p : A.Pt σ) :
    ((A.holMatSeries w n p)⁻¹).val =
      Series.leftMatrix (Ring.inverse (A.holSeries w n p)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [holMatSeries_val, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_holSeries ..), map_one]

open Arith
variable [WindowKit] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem holMatSeries_height (p : A.Pt σ) (i j) :
    LinearJetHeight ((A.holMatSeries w n p).val i j) := by
  rw [holMatSeries_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem

theorem holMatSeries_inv_height (p : A.Pt σ) (i j) :
    LinearJetHeight (((A.holMatSeries w n p)⁻¹).val i j) := by
  rw [holMatSeries_inv_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height_inv (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem

end

/-! ## Growth -/

open Kernel

theorem exists_core_growth (ι : k →+* ℂ) (v : A) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ p : A.Pt ι, InCore (2*R) (A.proj ι p) → ‖p v‖ ≤ R^N := by
  obtain ⟨C, n, hC, h⟩ := A.exists_growth_bound ι v
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+2*n, fun R hR p hp => (h (2*R) (by linarith) p hp.norm_le
    (fun _ => hp.le_dist)).trans ?_⟩
  rw [pow_add, pow_mul]
  gcongr
  · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) hR m)
  · nlinarith

theorem directHol_growth (ι : k →+* ℂ) (l : List α) (hl : l.length ≤ n) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ a : A.Fiber ι x, ∀ t ∈ segment ℝ (x : ℂ) y,
        ‖A.directHol w n x a t l‖ ≤ R^N := by
  induction l with
  | nil =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ => by simp [directHol_nil]⟩
  | cons i l ih =>
    obtain ⟨m, hm⟩ := A.exists_core_growth ι (A.ω.symm (w i))
    obtain ⟨k, hk⟩ := ih (le_of_lt hl)
    refine ⟨m+k+3, fun R hR x y e a t ht => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    have c := convex_segment (𝕜 := ℝ) (x : ℂ) y
    have hx := left_mem_segment ℝ (x : ℂ) y
    have core (s : ℂ) (hs : s ∈ segment ℝ (x : ℂ) y) :
        InCore (2*R) (A.proj ι (A.directSection x a s)) := by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection a (e.segment_subset hs)]
    have ht' : ‖t‖ ≤ 2*R := by
      simpa only [show (A.proj ι (A.directSection x a t) : ℂ) = t from
        A.z_directSection a (e.segment_subset ht)] using (core t ht).norm_le
    have ht'' : ‖t - x.val‖ ≤ R^3 :=
      (norm_sub_le ..).trans (by
        have : 2^2 ≤ R^2 := by gcongr
        nlinarith [e.source.norm_le])
    rw [pow_add, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht'' (by positivity))
    rw [← sub_zero (A.directHol w n x a t (i::l)),
      ← show A.directHol w n x a x (i::l) = 0 by simp [directHol_self]]
    refine c.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => A.directHol w n x a s (i::l))
      (fun s hs => (A.directHol_deriv w n x a
        ((c.segment_subset hx hs).trans e.segment_subset) i hl).hasDerivWithinAt) ?_ hx ht
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hm R hR _ (core s hs)) (hk R hR x y e a s hs)
      (norm_nonneg _) (by positivity)

theorem holMat_growth [Finite α] [DecidableEq α] (ι : k →+* ℂ) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ (a : A.Fiber ι x) i j,
        ‖(holMat w n (A.lift (direct x y) a)).val i j‖ ≤ R^N := by
  choose N h using fun l : Word α n => A.directHol_growth w n ι l.val l.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun R hR x y e a i j => ?_⟩
  rw [← forward_coe, forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    have hl : l.length ≤ n := le_trans (by rw [←he, List.length_append]; omega)
      (show i.val.length ≤ n from i.2)
    exact (h ⟨l, hl⟩ R hR x y e a y (right_mem_segment ..)).trans
      (pow_le_pow_right₀ (by linarith) (hM (mem_range_self _)))
  · rw [Series.leftMatrix_eq_of_non_suffix _ he, norm_zero]
    positivity

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteHol
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport and holomorphic endpoint series on a route
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Curves Matrix Arith Groups

namespace Arc

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Light.inv {t : Transition ι} {c : ℕ} {h : Hol ι}
    (hh : Light t c h) : Light t c h⁻¹ where
  upper := hh.upper.left_inverse (Units.inv_mul h)
  constant := by rw [map_inv, hh.constant, inv_one]
  inField v j := by rw [glEntries_inv]; exact hh.inField ..
  height N := by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩, rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_, i), rfl⟩

end

variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}

open Curves.Series

namespace Family

variable (F : Family A α V)

variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)

namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}

variable (z : Sol (RingHom.id k) A)

lemma hol_inField (v) (l : ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K := by
  have : R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this, glEntries_map, Function.comp_apply, PowerSeries.coeff_map]
  exact R.ρ_mem _

lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c : ℕ in Filter.atTop, Light t c (R.hol z) := by
  obtain ⟨C,hC,h⟩ := LinearJetHeight.family (F := glEntries (R.hol z)) (by
    rintro ⟨_ | _, i, j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc : C ≤ (c : ℝ))
  refine ⟨?_, A.constant_holMatSeries .., R.hol_inField z, ?_⟩
  · rw [R.grade, hol, A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries, FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))

end Route

end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Sheets
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

namespace FrameSheet

variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)

include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)) := by
  have hz := (A.eval_isUnit (a.extend ι)).ne_zero
  have h := Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card, s.E.card_fiber hz,
    Nat.card_eq_fintype_card, A.card_fiber hz] at h
  exact h

end FrameSheet
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteLabels
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tags on the route and their Galois compatibility
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}

variable (g : GK t.K)

lemma spotsPerm_apply (z q b) : (R.spotsPerm s g z q).val b = (g : GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..

lemma tag_gk {z e} (he : F.Reads R.high (R.low g) g z e) (u b) :
    (g : GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b := by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer kernels with controlled Taylor coefficients

The `Transfer` structure packages two families of regular functions on the open curve
which give mutually dual bases at every ordinary point. The kernel identifies the space
on a fiber with the constant space based on a **slot** fiber, at one fixed ordinary
value. We build transfers with controlled *kernel* (not necessarily controlled bases).

This file: definitions, properties, and the statements to be proved.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k}
open PowerSeries Arith Filter
open scoped Classical Topology

namespace Transfer

variable {A : Cover L} (T : A.Transfer)

theorem coeff_mem (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ)
    (b : Bool) (p : A.Pt ρ) (hp : A.z p ∈ Z) (q : A.Fiber ρ (ρ a))
    (i : ℕ) (hi : i ≤ m) :
    coeff i (T.series b p q.val) ∈ Set.range (T.coeffs ρ a Z m) :=
  ⟨(⟨⟨_,hp⟩, ⟨p,rfl⟩⟩, q, b, ⟨i, Nat.lt_succ_iff.mpr hi⟩), rfl⟩


end Transfer

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_TransferChart
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate charts from transfer kernels

Coordinates for fibers in terms of slots in a fixed fiber. We also
give a rescaled transfer estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

lemma HasTransfer.eventually_bound [NumberField k] {Q : Prop} (h : HasTransfer Q)
    (L : Line k) (ρ : k →+* qbar) (a : k) (ha : L.d.eval a ≠ 0)
    (Z : Finset qbar) (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B : Cover L}, A.SplitBy B → B.Regular → A.deg + B.deg + 2 ≤ n^d →
        ∃ (T : A.Transfer) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧ T.Bound ρ a Z n C H := by
  obtain ⟨c, _, h'⟩ := h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩ := h' hs hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg' : (A.deg : ℝ) + B.deg + 2 ≤ (n : ℝ)^d := by exact_mod_cast hg
  refine ⟨T, H, hH, fun q => (hQ q).trans ?_, ⟨fun m => (ht.height m).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow, ← mul_assoc, mul_comm _ (d:ℝ), ← mul_assoc]
    have := Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property, ← dist_eq_norm, Real.exp_neg, ← one_div]
      exact hx.le_dist hz
    · gcongr

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteScene
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic slot and embedding scenes on the route

Take the modular frame cover and a transfer kernel. Slots are the
spots at the source-coordinate fiber. At each embedding of interest
we have a terrain on this slot, using the transfer kernel for coordinates
and lifting and transporting along paths. We verify all the gauges,
match with the tags to produce the scene for the given path.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)

lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}


lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero

variable (T : s.E.Transfer) {C H : ℝ}

lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs

lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arc_RouteAvailable
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routes delivering arc availability

Given a transition realizable in the multi-embedding format, we can trace
its paths using weak approximation. Invoke the transfer theorem for the
sheet cover to obtain preparation, then the continuation theorem.
-/

section

namespace OAI.NumberTheory.Transcendence.Arc.Family.Route

open Curves Cover Continuation Kernel Filter

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n : ℕ}
variable {F : Family A α V} {t : Transition (Word α n)} (R : F.Route t) {Q : Prop}

include R in
private lemma split_bound :
    ∃ d : ℕ, ∀ m : ℕ, [NeZero m] → 2 ≤ m → ∀ s : A.FrameSheet F.a α n m,
      ∃ B : Cover L, s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d := by
  let l := Fintype.card (Word α n)
  let e := Nat.card (Word α n) ^ 2 * A.deg
  have h : PowBound (fun x => (A.deg : ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) := by fun_prop
  obtain ⟨d, hd⟩ := h.bound.exists
  refine ⟨d, fun m _ hm s => ?_⟩
  obtain ⟨B, hr, hs, hB⟩ := s.split
  have hE : s.E.deg ≤ A.deg * m ^ (l*l) := by
    rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B, hs, hr, le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)

variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]

include R

theorem prepared (hT : HasTransfer Q) : Prepared t Q := by
  have ha (z v) : F.σ v (F.f (A.z z)) = (F.mark v z : ℂ) := F.restrict ..
  obtain ⟨B, hB, hg, trace⟩ := ((eventually_ge_atTop (100 : ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩ := R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods, B, hB, fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩ := (trace δ hδ).exists
  refine ⟨l, fun i => R.r (w i), C, _, _, fun i => R.mem _, ?_, hC, hx, hy.inv, ?_⟩
  · simp only [w₀, w₁, R.delta]
  intro m _ hm
  obtain ⟨s⟩ := FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_, hs, hr, hb⟩ := hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩ := hT' (by omega : 1 ≤ m) hs hr hb
  refine ⟨_, H, hH, hQ, R.slot_controlled s T (Nat.cast_le.mpr hA) ht, fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩ := hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩

theorem available (hT : HasTransfer Q) (hc : ContinuationClaim) : Available t Q :=
  Prepared.available hc (R.prepared hT)

end OAI.NumberTheory.Transcendence.Arc.Family.Route
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Int
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine height of integer entries
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

open Real NumberField

variable {ι : Type*}

private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]

variable (K : Type*) [Field K] [CharZero K]

private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _

theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]

theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]

theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)

theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_AbsoluteLaws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauge system laws and heights over algebraic extensions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct


variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}

instance instLawsEmb : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section

namespace Repeat

end Repeat
end

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

variable {K n} {m : Type} [Fintype m] [DecidableEq m]

variable [NumberField K]

omit [DecidableEq n] in
lemma Comparison.entry_mem (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) (k l : n) :
    c.mat v k l ∈ c.entryField i v :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,l,rfl⟩)

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Drive_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_frame _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_yStep _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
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
variable (V : Vertex K ι) (W : Vertex K J)

@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _

end

end Vertex

end OAI.NumberTheory.Transcendence.Drive
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Drive_RSys
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_frame _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_yStep _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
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
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _

end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_Frame
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

variable [Finite α] [DecidableEq α]

theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl

end PathFrame

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_MatrixField
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The field of a matrix

We abbreviate here a frequently needed adjunction, to streamline talking about
fields of comparison matrices (`GL`) in different settings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {K} {p q : GL n Ω} {F : IntermediateField K Ω}

theorem matrixField_le_iff : matrixField K p ≤ F ↔ ∀ i j, p i j ∈ F := by
  simp [matrixField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

theorem matrixField_le_iff_mem_range : matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range := by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u : Matrix n n F := of (fun i j => ⟨p i j, hp i j⟩)
    have iu : IsUnit u := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ i j
    exact (u i j).prop

@[simp] theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range, matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_RSys_Period
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_frame _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galMod
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluated period rings and fields

`matrixAlg` complements `matrixField`, using entries of matrix and inverse.
`RSys.GeneratedBy.matrixAlg_le` and `.matrixField_le` show monotonicity under generation.

For a class `p` of systems, `p.periodRing` is generated by the entries of all
comparisons and inverses, equivalently (if `p` closed under duality) just the
comparisons. Ring and field unchanged on taking tensor closure.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

section

variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable {K} {p : GL n Ω} {A : Subalgebra K Ω}

variable (K) (p)

variable {K p}

theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩

variable (K) (p)

@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩

end

section

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl

variable (K)

@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]

end

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_CaptureSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing curve periods in matrices

Tuple form of the ordinary loop-field theorem, for application in EI and EP etc.
-/

section
namespace OAI.NumberTheory.Transcendence.Curves

open Drive Groups

variable {K : IntermediateField ℚ ℂ}

lemma matrixField_sum {ι κ : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] (V : Vertex K ι) (W : Vertex K κ) :
    matrixField qbar (V.sum W).P = matrixField qbar V.P ⊔ matrixField qbar W.P :=
  matrixField_glSum qbar V.P W.P

lemma LoopCapture.lower [LoopCapture] (E : IntermediateField ℚ ℂ) [NumberField E]
    (M : IntermediateField qbar ℂ)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], E ≤ K → Complex.I ∈ K →
      ∀ (L : Line K), 2 ≤ (L.poles (algebraMap K ℂ)).card →
      ∀ (A : Cover L), GeoConn K A →
      ∀ {α : Type} [Finite α] [DecidableEq α] (F : PathFrame K A α), F.x = F.y →
      ∀ j : ℕ, 0 < j → matrixField qbar (F.vertex j).P ≤ M) :
    periodField ≤ M := by
  intro z hz
  obtain ⟨K,_,hK,hI,ι,_,_,V,hV,hz⟩ :=
    capture E (Set.finite_singleton z) (Set.singleton_subset_iff.mpr hz)
  suffices matrixField qbar V.P ≤ M from this (hz rfl)
  clear hz
  induction hV with
  | frame hL A hA F he j hj => exact h K hK hI _ hL A hA F he j hj
  | sum _ _ ih jh => rw [matrixField_sum]; exact sup_le ih jh

end OAI.NumberTheory.Transcendence.Curves
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Path
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms from path frames

This proves that arms with the arc property suffice as primitives
for sharp approximation. Take loop frames on a cover (the loop capture
theorem says this suffices); allow a larger number field for indexing
the comparisons. Weak approximation for this field lets us realize
the transitions for all the required embeddings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith

namespace CurvePeriods

open Arc Curves Matrix KaehlerDifferential

variable {α : Type}

section

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {K : Type} [Field K] [NumberField K]

namespace LoopFrames

variable (F : LoopFrames A α) (n : ℕ) (i : RootI K) (f : k →+* K)

variable [Finite α] [DecidableEq α]

variable [ProGalois]

variable [NumberField k]

variable [Curves.Perfect] [CurveTopo]

variable (v : InfinitePlace K)

lemma arm_cmp :
    (F.arm n i f).cmp.mat v = (F.cmp n ((i.embedding v).comp f)).val := rfl

open Cover Continuation

theorem primitive [FrameSheets] [WindowKit]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitives.mem i (F.arm n i f) := by
  classical
  rintro v g ⟨q, hq⟩
  let γ : ∀ w, F.Loop i f w := Function.update (fun _ => .refl _) v q
  have hv : γ v = q := Function.update_self ..
  have hg : g = (F.family i f).transport n v (γ v) := by rw [hv]; exact Units.ext hq.symm
  rw [hg]
  exact (F.route n i f v γ).available hT hc

end LoopFrames
end

open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo] [FrameSheets] [WindowKit]

variable {k : IntermediateField ℚ ℂ} [NumberField k] {L : Line k} {A : Cover L}
    [Finite α] [DecidableEq α]

lemma LoopFrames.generates (hT : HasTransferQual) (hc : ContinuationClaim)
    (F : LoopFrames A α) (n : ℕ) (a b) :
    Generates ArcPrimitives ((F.cmp n (algebraMap k ℂ)).val a b) := by
  refine ⟨k, inferInstance, fun K _ _ i v f hf =>
    ⟨_, _, _, F.arm n i f, F.primitive n i f hT hc, ?_⟩⟩
  have hf' : (i.embedding v).comp f = algebraMap k ℂ := RingHom.ext hf
  rw [← hf', ← F.arm_cmp]
  exact Comparison.entry_mem _ i v a b

theorem ArcPrimitivesGenerate.assemblyStep [CurveConn] [FreeCurve] [LoopCapture]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitivesGenerate := by
  classical
  apply LoopCapture.lower ⊥
  intro k _ _ _ L _ A ha α _ _ F he n _
  have := ha.connected
  let b := Function.update (fun ι => (F.basis.pathBasis ι).some) (algebraMap k ℂ) F.b
  let G : LoopFrames A α := ⟨F.x, b, F.ω, F.basis⟩
  have hb : G.b (algebraMap k ℂ) = F.b := by simp [G, b]
  have hp : (F.vertex n).P = G.cmp n (algebraMap k ℂ) := by
    rw [PathFrame.vertex_P, PathFrame.yc, ← he, LoopFrames.cmp, hb]
  rw [hp, Groups.matrixField_le_iff]
  exact fun i j => IntermediateField.subset_adjoin _ _ (G.generates hT hc n i j)

end CurvePeriods
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Position
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.block_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.delta_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.delta_yStep _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.controlled_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.sheetAction_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galMod _root_.OAI.NumberTheory.Transcendence.Groups.matrixAlg_glSum _root_.OAI.NumberTheory.Transcendence.Groups.matrixField_glSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positions (Sharp swap)

Our position group is the affine group with a common linear part and
many offsets. Its phase translations are pure translations in this
group. We give the block-matrix operations, including the central
displacements and transport to different frames, and extend the tiling
construction to this group.

`Atlas` also provides the packing into coarse blocks and payloads,
the slot density/cardinality bounds and the ideal exchange identity.

Paper 6 §i19, i21 (variant for dual scalar clocks).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map

/-! ## Two-block positions

The first block is for outer covectors `η`, the second for the slow
clock covectors `y`. In the representation on `[η, y, s]` (where `s`
is scalar clock variables, one per cell), a position acts by right
multiplication
```
  [η, y] ↦ [η, y] lin,    s ↦ s + [η, y] off.
```
-/

namespace Position

open Groups

variable {d C R S : Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]

variable (p : Panel d C R) (g h : GL d R) (z : R) (x y : Matrix d C R) (f : R →+* S)

@[simp] theorem map_frame :
    map f (frame C g) = frame C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_yStep :
    map f (yStep C g) = yStep C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_transport :
    map f (transport g p) = transport (GeneralLinearGroup.map f g) (map f p) := by
  simp [transport_apply]

end Position

/-! ## Packing positions

Here we generalize over the block type `d` again. We pack a `d × C`
payload matrix over `ZMod U` in the offset: simply read it by reduction,
and let the remainder be the coarse part. A good coarse part is one that
allows at least one payload very interior. Then *all* payloads on that
coarse part are interior, since we can change between them by short moves. -/

open Position

open Fintype (card)

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Frame
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Existence of frames

We prove the splitting theorem surprisingly directly. Use a single fiber at a
finite point x that has not been removed. Evaluation is defined using raw
coordinates of an auxiliary basis (the fiber need not split over k). Lift an
evaluation basis as cheaply as possible for the W filtration. Each section in
W(n) now has its evaluation reproduced by sections of weight at most n;
the difference divides by (t-x) into W(n-1). So these lifts generate, with
the required bounds.
Frames and W spaces are absolute under scalar extension. For that we
descend invariant subspaces under automorphisms of an algebraically closed
extension. In detail, W(n) after base change is a finite-dimensional space,
separated by coordinates in any basis changed from downstairs. It is carried
to itself when these coordinates are moved by automorphisms. A pivot basis
therefore has fixed coordinates; these descend by the characteristic zero
fixed-field theorem.

Main API (in `Cover`):

* `A.frame`, `A.exists_frame_mem`: latter chooses a frame within prescribed
  spanning sets for each W(n). Another construction: `frame_of_specialization`.
* `A.finite_W`, `A.finrank_W_le`.
* `Change.frame`, `Change.span_W`, `Change.isBC_W`, `Change.isChange_reg`.
  For instance `(u.isBC_W n).basis b` base changes a basis of `A.W n`.
* `divide_d`: recognition of d times all sections of a given twist, from
  local orders at all punctures (including infinity).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}

namespace Cover
open LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

variable {A : Cover L} {a : A}

/-- Divide an element by a polynomial invertible in L.R, testing
vanishing at removed fibers via branches. -/
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])

variable [CharZero k]

variable [IsAlgClosed k] {x : k} {e : ℕ+}

theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Different
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame different bounds

At a finite point, a frame evaluates on branches to give a matrix with
regular entries; when all branches defined, we prove its inverse has entries of order >−1. Similarly
at infinity after the frame weight shift. Orders here are relative to the base
coordinate: multiply by the ramification index in Laurent series.

The key is that the reduction of the evaluation matrix modulo the local
base parameter is injective on **constant** vectors by our frame properties.
Averaging rotations then lets us recognize constant terms of regular vectors,
controlling the inverse matrix.

Multiplying the trace-dual basis by d therefore makes it regular at all
finite points, with a controlled twist at infinity. This forces each weight
to be at most deg d.
We apply the results locally at zero to the cusp algebra, in particular
to show integrality of idempotents against any frame. Then we analyze
differentiation: a primitive whose derivative has at most a simple pole
is regular, in a sense normalized to the punctured line. The resulting
dimension count will give a lower bound on the number of independent periods.

* `Frame.traceDual_some`, `Frame.traceDual_none`,
  `Frame.d_traceDual_W`, `Frame.wt_le`
* `Frame.local_order_iff`, `Frame.branch_order_iff`
* `Cusp.evalBranch`, `Frame.order_cusp_iff`, `Frame.mulMat_idempotent`
* `LaurentSeries.euler` log-parameter derivative
* `Branch.euler_apply`, `d_delta_mem`, `smul_delta_mem_iff`,
  `finrank_W_sub`, `irregularity_le`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open HahnSeries LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}

private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]

variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred

theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)

theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero

end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}

theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame

variable (F : A.Frame I) {x : Option K} {e : ℕ+}

theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)

theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp

theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]

private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed

variable [CharZero k] [IsAlgClosed k] [Fintype I]

private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _

omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))

private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh

end Closed
variable [CharZero k]

theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]

theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i

theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))

theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega

theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))

theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))

end Frame
open TensorProduct Module

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
open HahnSeries

variable {R : Type*} [CommRing R]

theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl

@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp

theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]

theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'

theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring

end LaurentSeries

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra
open Polynomial hiding C expand

variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}

theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul] <;> ring)
    (by simp) a

private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)

variable [CharZero K] {a : A} {q : k[X]}

private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf

theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf

variable {n : ℤ}

theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩

theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)

variable [CharZero k] (A)
open Module

theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Lower bound for the dimension of periods, given a linear test whose
vanishing only happens for differentials of functions. -/
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  classical
  let q := ∏ y ∈ S, (X - Polynomial.C y)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hc : q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hu : IsUnit (algebraMap k[X] A q) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    refine IsUnit.map _ ?_

    unfold q
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun y hy => isUnit_of_dvd_unit
      (_root_.map_dvd _ (dvd_iff_isRoot.mpr ((hS y).mp hy))) L.d_unit
  have hz : ∀ y, L.d.eval₂ (.id k) y = 0 → rootMultiplicity y (q.map (.id k)) = 1 := by
    intro y hy
    rw [Polynomial.map_id, ← count_roots, roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.2 ((hS y).mpr hy)
  let n : ℤ := L.d.natDegree
  let m := n + q.natDegree - 1
  have hn : 0 ≤ n := by omega
  let d : A.W n →ₗ[k] A.W m :=
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ A.δ.toLinearMap).restrict
      (fun a ha => by
        change algebraMap k[X] A q * A.δ a ∈ _
        rw [← Algebra.smul_def]
        exact (smul_delta_mem_iff hq hz hn).mpr ha)
  have hker : d.ker ≠ ⊥ := by
    let x : A.W n := ⟨1,A.W_mono hn A.one_mem_W⟩
    have hx : x ∈ d.ker := LinearMap.mem_ker.mpr (Subtype.ext (by
      change _ * A.δ 1 = 0
      simp))
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact one_ne_zero (congrArg (fun x : A.W n => (x:A)) hx)
  let g := (hu.unit⁻¹ : Aˣ)
  let p : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (g:A) ∘ₗ (A.W m).subtype
  have hp : p.ker ≤ d.range := by
    intro a ha
    obtain ⟨b,hb⟩ := hf ((g:A) * a) ha
    have he : algebraMap k[X] A q * A.δ b = a := by
      rw [hb, ← mul_assoc, ← hu.unit_spec]
      simp [g]
    exact ⟨⟨b,(smul_delta_mem_iff hq hz hn).mp (by rw [Algebra.smul_def, he]; exact a.2)⟩,
      Subtype.ext he⟩
  have := A.finite_W n
  have := A.finite_W m
  rw [show (S.card : ℤ)-1 = m-n by omega, ← A.finrank_W_sub (by omega) (by omega),
    ← p.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker]
  have h1 := Submodule.finrank_mono hp
  have h2 := p.range.finrank_le
  have h3 : finrank k d.ker ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
  omega

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Perfect
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First comparison for finite covers of the punctured line

We show the integral map injective using tameness, and surjective
using the irregularity bound from `Different` (and `FreeCover`).
For tameness, the point is that an analytic primitive of a tame
differential has moderate growth under meromorphic approaches. We
apply the radial-growth result for estimates on derivatives of a
vector-valued multivalued function by adjoining a suitable term to
absorb arbitrary moderately growing derivative bounds.
-/

section
noncomputable section

open Filter Topology Asymptotics OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {S : Finset ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma moderate_branch_of_moderate_deriv
    {a : ℂ} {x : U S} {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}
    {g : ℂ → ℝ} (hg : Moderate g a)
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ g z) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  obtain ⟨n,hn⟩ := hg
  obtain ⟨C,hC⟩ := hn.bound
  let t : ℤ := -n
  refine (moderate_branch (K := max C ‖(t : ℂ)‖)
    (f := fun z p => (f z p, (z - a) ^ t)) (a := a) ?_).imp (fun _ hp =>
    hp.of_isBigO (.of_bound 1 (.of_forall fun z => by
      rw [one_mul, Prod.norm_def]; exact le_max_left ..)))
  filter_upwards [h, hC, self_mem_nhdsWithin] with z hh hc hz
  refine ⟨hh.1, fun p => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hh.2 p
  have hnz := sub_ne_zero.mpr hz
  have hD := (hasDerivAt_zpow t _ (.inl hnz)).comp (h := fun z => z - a) z
    ((hasDerivAt_id' z).sub_const a)
  rw [mul_one] at hD
  refine ⟨_, hd.prodMk hD, ?_⟩
  rw [Prod.norm_def, mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖(z - a) ^ t‖ ≤ _ from le_max_right ..)
    ((norm_nonneg _).trans (le_max_right ..)))
  apply max_le
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hc
    exact hd'.trans ((le_abs_self _).trans (hc.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))
  change ‖z - a‖ * ‖(t : ℂ) * (z - a) ^ (t - 1)‖ ≤ _
  rw [← norm_mul, mul_left_comm, ← zpow_one_add₀ hnz, add_sub_cancel, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.Curves

lemma TameFn.of_deriv {S : Finset ℂ} {X : Type} [TopologicalSpace X]
    {p : X → U S} (hp : FinCovering p) {f g : X → ℂ}
    (hg : TameFn (Subtype.val ∘ p) g)
    (hd : ∀ (s : ℂ → X) (z : ℂ), ContinuousAt s z →
      AnalyticAt ℂ ((Subtype.val ∘ p) ∘ s) z →
      AnalyticAt ℂ (f ∘ s) z ∧ HasDerivAt (f ∘ s)
        (g (s z) * deriv ((Subtype.val ∘ p) ∘ s) z) z) :
    TameFn (Subtype.val ∘ p) f := by
  refine ⟨fun hs h => (hd _ _ hs h).1, fun {s a} hy => ?_⟩
  let y := p ∘ s
  let b := Subtype.val ∘ y
  change MeromorphicAt b a at hy
  have hne (z) : Nonempty (Pfiber p (y z)) := ⟨⟨s z, rfl⟩⟩
  have := hp.finite
  choose x hx using fun z => Finite.exists_max fun i : Pfiber p (y z) => ‖g i‖
  have mg : Moderate (fun z => g (x z)) a := hg.growth (s := fun z => (x z).val) <| by
    convert! hy using 1; exact funext fun z => congrArg Subtype.val (x z).property
  have m := (Moderate.of_continuousAt (a := a)
    ((continuousAt_id.sub_const a).norm)).mul
    (mg.norm.mul (Moderate.of_meromorphicAt hy.deriv).norm)
  let T := Covering.action hp.covering
  let := Fintype.ofFinite (Pfiber p (y a))
  let F (z) (q : πpath (y a) (y z)) (i) := f (T.act q i)
  suffices ∃ q : ∀ z, πpath (y a) (y z), Moderate (fun z => F z (q z)) a by
    obtain ⟨q,hq⟩ := this
    refine hq.of_isBigO (.of_bound 1 (.of_forall fun z => ?_))
    rw [one_mul]
    simpa only [F, Equiv.apply_symm_apply] using!
      norm_le_pi_norm (F z (q z)) ((T.act (q z)).symm ⟨s z, rfl⟩)
  apply moderate_branch_of_moderate_deriv m
  filter_upwards [hy.eventually_analyticAt] with z hz
  have cy : ContinuousAt y z := tendsto_subtype_rng.mpr hz.continuousAt
  refine ⟨cy, fun q => ⟨fun i => g (T.act q i) * deriv b z, hasDerivAt_pi.mpr (fun i => ?_), ?_⟩⟩
  · simp_rw [F, T.act_trans]
    let r w := (T.act (direct (y z) (y w)) (T.act q i)).val
    have rz : r z = T.act q i := by simp [r]
    have cr : ContinuousAt r z := by
      rw [ContinuousAt, rz]
      exact (hp.covering.tendsto_monodromy_direct _).comp cy
    have he := hd r z cr
    rw [rz, show (Subtype.val ∘ p) ∘ r = b from
      funext fun w => congrArg Subtype.val (T.act (direct _ (y w)) (T.act q i)).property] at he
    exact (he hz).2
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx ..) (norm_nonneg _)

namespace Cover

open Analytic KaehlerDifferential

variable {L : Line ℂ} (A : Cover L)
local notation "ι" => RingHom.id ℂ

lemma primitive_tame (a : A) {f : A.Pt ι → ℂ} {hf : ∀ p, HolAt f p}
    (h : OneForm.d f hf = oneForm ι (A.ω a)) : TameFn A.z f := by
  refine TameFn.of_deriv (A.proj_finCovering ι) (A.tame_eval ι a) fun s z hs hz => ?_
  have h2 : HolAt s z := (A.regAt_z_iff hs).mp (holAt_iff.mpr hz)
  have han := ((hf _).comp h2).analyticAt
  refine ⟨han, ?_⟩
  have hd := han.differentiableAt.hasDerivAt
  rw [← OneForm.d_eval f hf h2, h, ω_apply, oneForm_eval_smul, oneForm_eval_D _ h2] at hd
  exact hd

section

variable {k : Type} [Field k] {M : Line k} (B : Cover M) (σ : k →+* ℂ)

theorem oneForm_ω_eval (a : B) (x : B.Pt σ) :
    (oneForm σ (B.ω a)).eval (B.chart σ x).symm (B.z x) = x a := by
  have hz := B.z_mem_chart_target σ x
  rw [ω_apply, oneForm_eval_smul, oneForm_eval_D _ ((B.chart σ x).symm.regAt hz),
    chart_symm_z]
  have h : (fun t => (B.chart σ x).symm t B.t) =ᶠ[𝓝 (B.z x)] id :=
    ((B.chart σ x).open_target.eventually_mem hz).mono fun _ ht => B.z_chart_symm σ x ht
  rw [h.deriv_eq, deriv_id, mul_one]

theorem oneForm_injective : Function.Injective (oneForm σ (A := B)) := by
  rintro s t h
  obtain ⟨a,rfl⟩ := B.ω.surjective s
  obtain ⟨b,rfl⟩ := B.ω.surjective t
  exact congrArg B.ω (B.pt_ext σ fun p => by rw [← oneForm_ω_eval, h, oneForm_ω_eval])

end

variable [IsAnalyticCurve (A.Pt ι)] [ConnectedSpace (A.Pt ι)] (x : A.Pt ι)

theorem integral_injective : Function.Injective (HdR.integral x) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨s, rfl⟩ := classOf_surjective _ _ c
  obtain ⟨a, rfl⟩ := A.ω.surjective s
  obtain ⟨f, hf, he⟩ := exists_primitive x (oneForm ι (A.ω a))
    (fun γ => DFunLike.congr_fun hc γ)
  obtain ⟨b, hb⟩ := A.algebraize (A.primitive_tame _ he)
  obtain rfl := funext hb
  rw [classOf_eq_zero]
  exact ⟨b, A.oneForm_injective ι (by rw [oneForm_D]; exact he)⟩

theorem integral_bijective [FreeCover] : Function.Bijective (HdR.integral x) := by
  obtain ⟨hf, he⟩ := FreeCover.loopChar A ι x
  have := Module.Finite.of_injective _ (A.integral_injective x)
  refine ⟨A.integral_injective x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (A.integral_injective x)) ?_)
    ).mp (A.integral_injective x)⟩
  have := x.toRingHom.domain_nontrivial
  let f := (classOf ℂ A).comp (A.ω.toLinearMap.restrictScalars ℂ)
  have h := A.irregularity_le _ (L.mem_poles ι) f fun a ha => by
    obtain ⟨b,hb⟩ := (classOf_eq_zero (A.ω a)).mp ha
    exact ⟨b, A.ω.injective (by rw [ω_δ, hb])⟩
  rw [mul_sub, mul_one, ← Nat.cast_mul] at h
  omega

end Cover

theorem PerfectCover.assemblyStep [FreeCover] : PerfectCover where
  bijective := fun B _ _ x => B.integral_bijective x

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_FieldDerivation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/import changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

/-! # Independent coordinates and derivations of field extensions -/

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-- Prescribe increments over an arbitrary derivation on the coefficient field. -/
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

/-- The infinitesimal increments of an independent family may be prescribed arbitrarily. -/
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

/-! ## Uniqueness and converses -/

variable {y : E}

theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

open IntermediateField

end

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Shrink
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instAwayHMulSQPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite projection

We prove the shrinking specifications for smooth affine curves in characteristic zero:

1. Start with any finite projection (Noether normalization) and replace it by a high
power plus a low-order correction so as to kill the given closed points. Call this t.
2. Use CRT to find a function g vanishing simply at all zeros of t.
3. The function t^N + c g is again finite if N sufficiently large.
4. Choose c so all zeros are simple, by generic smoothness. The argument uses a
product of residue fields to capture putative bad zeros at every c simultaneously.
Differentiating the pencil in that product yields dc = 0 away from base locus, so
the tuple c would be algebraic, impossible.
5. Use Jacobi–Zariski for étaleness, then shrink target.
-/

open KaehlerDifferential TensorProduct Polynomial

namespace OAI.NumberTheory.Transcendence.Curves
namespace ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section

variable {R : Type} [CommRing R]

lemma exists_residue_injective [IsDomain R] [Algebra k R] (f : R →ₐ[k] A)
    (hf : Function.Injective f) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f) := by
  obtain ⟨p, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p, hp, (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩

lemma algebraic_of_D_zero [CharZero k] {x : A} (h : D k A x = 0) :
    IsAlgebraic k x := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := exists_residue_injective (aeval (R := k) x)
    (transcendental_iff_injective.mp hx)
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let y := (IsScalarTower.toAlgHom k A K) x
  have hd : D k K y = 0 := by
    rw [show y = algebraMap A K x from rfl, ← map_D k k, h, map_zero]
  have ht : Transcendental k y := by
    rwa [transcendental_iff_injective, aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd

end

variable (k A) in
lemma rank_one [SmoothCurve k A] (R : Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free, SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R := A) (M := Ω[A⁄k]) p

section

variable [SmoothCurve k A] [CharZero k]

lemma dim_bound {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) : n ≤ 1 := by
  obtain ⟨p, hp, h⟩ := exists_residue_injective f hf
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i := f (MvPolynomial.X i)
  have hi : AlgebraicIndependent k (fun i => algebraMap A K (x i)) := by
    have e : MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f := by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent, e]
  have hi' : LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)) := by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd, mapBaseChange_tmul, his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank

variable (k A) in
lemma normalization : ∃ t : A, (aeval (R := k) t).Finite := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg k A
  have hn := dim_bound f hf
  obtain ⟨g, hg⟩ : ∃ g : k[X] →ₐ[k] MvPolynomial (Fin n) k, Function.Surjective g := by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0, fun p => ⟨C (p.coeff 0), ?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X, ?_⟩
  rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)

end

section

open Submodule Set

lemma generators {t : A} (ht : (aeval (R := k) t).Finite) :
    ∃ B : Finset A, ∀ M : Submodule k A, (B : Set A) ⊆ M →
      (∀ x ∈ M, t * x ∈ M) → M = ⊤ := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top (R := k[X]) (M := A))
  refine ⟨B, fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx : x ∈ span k[X] (B : Set A) := hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ', mul_assoc]; exact hm _ ih

lemma power_finite {t : A} (ht : (aeval (R := k) t).Finite)
    {W : Submodule k A} (hW : W.FG) :
    ∃ N > 1, ∀ a ∈ W, (aeval (R := k) (t ^ N + a)).Finite := by
  obtain ⟨B, hB⟩ := generators ht
  let r (n : ℕ) := (fun p : ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B : Set A))
  let F n := span k (r n)
  have mem {i n : ℕ} {b} (hi : i < n) (hb : b ∈ B) : t ^ i * b ∈ r n :=
    ⟨(i, b), ⟨hi, hb⟩, rfl⟩
  have sub {n} (hn : 0 < n) : (B : Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo : Monotone F := fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top : ⨆ n, F n = ⊤ := by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n, F n) ≤ comap (LinearMap.mul k A t) (⨆ n, F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i, b⟩, ⟨-, hb⟩, rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n, F n)
      rw [← mul_assoc, ← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact := hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact, CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n, F n by rw [top]; exact le_top)
  let N := n+2
  have hN : 1 < N := by omega
  refine ⟨N, hN, fun a ha => ?_⟩
  let z := t ^ N + a
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M := span k[X] (r N)
  have Bsub : (B : Set A) ⊆ M := (sub (by omega)).trans subset_span
  have Fsub : F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable : M ≤ comap (LinearMap.mul k[X] A t) M := by
    apply span_le.mpr
    rintro _ ⟨⟨i, b⟩, ⟨(hi : i < N), hb⟩, rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h, show t ^ N = z - a from (add_sub_cancel_right _ _).symm, sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R := k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm : M = ⊤ := by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)

variable (k) [SmoothCurve k A]

attribute [local instance] Ideal.Quotient.field

lemma finite_quotient (m : Ideal A) [m.IsMaximal] : Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _

lemma normalization_zero [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ t : A, (aeval (R := k) t).Finite ∧ ∀ m ∈ S, t ∈ m.asIdeal := by
  let f : A →ₗ[k] ((m : S) → A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m : S) : Module.Finite k (A ⧸ m.val.asIdeal) := finite_quotient ..
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite ht (Module.Finite.fg_top.map g)
  let y := f.rangeRestrict (t^N)
  refine ⟨_, h (-g y) (neg_mem (mem_map_of_mem mem_top)), ?_⟩
  have hz : f (t^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m, hm⟩)

end

attribute [local instance] Ideal.Quotient.field

section

variable (k) [SmoothCurve k A]

variable (A) in
lemma dual_family :
    ∃ (n : ℕ) (w : Fin n → Ω[A⁄k]) (d : Fin n → Derivation k A A),
      ∀ x, D k A x = ∑ i, d i x • w i := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A), fun x => ?_⟩
  change _ = ∑ i, g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R := A) (D k A x), ← hg]
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]

lemma exists_good (m : Ideal A) [m.IsMaximal] : ∃ x, Good k x m := by
  obtain ⟨n, w, d, h⟩ := dual_family k A
  by_contra! hh
  let K := A ⧸ m
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y, hy⟩ := exists_ne (0 : K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | zero => first | simp | rfl
  | add y z hy hz => rw [hy, hz, add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add, hv, hv', add_zero]
    | term b x =>
      rw [← smul_tmul, h x, tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz : algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i, hn⟩)
      rw [← smul_tmul, Algebra.smul_def (d i x), hz, zero_mul, zero_tmul]

variable [CharZero k]

lemma exists_good_zero (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Good k x m := by
  obtain ⟨x, d, hd⟩ := exists_good k m
  let q := Ideal.Quotient.mkₐ k m
  let p := minpoly k (q x)
  have := finite_quotient k m
  have h : aeval (q x) p = 0 := minpoly.aeval ..
  refine ⟨aeval x p, Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h), d, ?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))

lemma simultaneous (S : Set (Ideal A)) [Finite S]
    (hm : ∀ m ∈ S, m.IsMaximal) :
    ∃ x : A, ∀ m ∈ S, x ∈ m ∧ Good k x m := by
  have (m : S) : m.val.IsMaximal := hm _ m.property
  have pair : Pairwise (Function.onFun IsCoprime fun m : S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m : S => exists_good_zero k m.val
  obtain ⟨x, hx⟩ := (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun m hm => ?_⟩
  let i : S := ⟨m, hm⟩
  have eq : x - y i ∈ m ^ 2 := Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h, d, hd⟩ := hy i
  refine ⟨?_, d, fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub, sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C := fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)

end

lemma fiber_zero {t : A} (ht : (aeval (R := k) t).Finite) :
    {m : Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m : Ideal A, m.IsPrime → t ∈ m → m.IsMaximal := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  let I := RingHom.ker (evalRingHom (0:k))
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x, eval_C⟩
  have eq (m : Ideal A) (hm : m.IsPrime) (h : t ∈ m) :
      I = m.comap (algebraMap k[X] A) := by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    show aeval t (X : k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S := A) I).subset ?_, fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1, ⟨eq m h.1 h.2⟩⟩

section

variable (k) [SmoothCurve k A] [CharZero k]

/-- Generic pencil away from base points. -/
lemma pencil (r g : A) :
    ∃ c : k, c ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  let S := ({0}ᶜ : Set k)
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz

lemma finite_simple (S : Finset (MaximalSpectrum A)) :
    ∃ z : A, (aeval (R := k) z).Finite ∧ (∀ m ∈ S, z ∈ m.asIdeal) ∧
      ∀ m : Ideal A, m.IsPrime → z ∈ m → Good k z m := by
  obtain ⟨t, ht, hS⟩ := normalization_zero k S
  obtain ⟨hf, hm⟩ := fiber_zero ht
  have := hf.to_subtype
  obtain ⟨g, hg⟩ := simultaneous k {m : Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N, hN, h⟩ := power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c, hc, hgen⟩ := pencil k (t^N) g
  have fin := h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_, fin, fun m hM => ?_, fun m hp hz => ?_⟩
  · have ht := hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance, ht⟩).1)
  · by_cases hmg : g ∈ m
    · have hmt : t ∈ m := hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d, hd⟩ := (hg m ⟨hp, hmt⟩).2
      refine ⟨d, fun hz' => hd ?_⟩
      have hdt : d (t^N) ∈ m := by
        rw [d.leibniz_pow, smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add, d.map_smul] at hz'
      simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg

end

lemma etale_of_mapBaseChange (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  constructor
  · suffices h0 : ∀ x : Ω[T⁄S], x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0 : ∀ x : Algebra.H1Cotangent S T, x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz : Algebra.H1Cotangent.δ R S T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0, map_zero]

lemma unit_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : M →ₗ[R] R) (x : M) (h : IsUnit (f x)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_, fun r => ?_⟩
  · have eq := congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul, map_smul]; exact mul_comm ..)
    rw [map_smul, map_smul, hy, smul_zero, smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c, rfl⟩ := h.dvd (a := r)
    exact ⟨c • x, by rw [map_smul]; exact mul_comm ..⟩

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma mem_etale (p : PrimeSpectrum A) (h : Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A := by
  obtain ⟨d, hd⟩ := h
  let R := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyEtale A R := .of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e := tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀ := ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ := φ₀.comp e.symm.toLinearMap
  let f := mapBaseChange k k[X] R
  let x := (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu : IsUnit (φ (f x)) := by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul, map_D, one_smul, IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_, hd⟩ : p.asIdeal.primeCompl)
  have hφ : Function.Bijective φ := by
    have : Module.Free R (R ⊗[A] Ω[A⁄k]) := Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R, Module.finrank_self]
  have hf := unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h), fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩

end

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]

lemma open_etale (h : ∀ m : Ideal A, m.IsPrime → algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L : Line k, L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)) := by
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad := PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb : IsClosed bad := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero : PrimeSpectrum k[X] := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
  have hz : zero ∈ badᶜ := by
    rintro ⟨p, hp, e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d := p * (X ^ 2 - 1)
  have hd : d.eval 0 ≠ 0 := by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he : Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d, fun e => hd (by rw [e, eval_zero])⟩, hd, by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d], he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd' : d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal := hq
  have hp' : p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q, hn, rfl⟩

end

attribute [local instance] Algebra.TensorProduct.rightAlgebra

lemma projection [SmoothCurve k A] [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal := by
  obtain ⟨z, hfin, hS, h⟩ := finite_simple k S
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := hfin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, h1, h2, het⟩ := open_etale (by simpa only [hz] using h)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  have : Algebra.Etale L.R B := .of_restrictScalars k[X] _ _
  have : IsScalarTower k A B := IsScalarTower.to₁₃₄ k k[X] A B
  let C : Cover L := { carrier := B }
  refine ⟨{ t := z
            finite := hfin
            L := L
            B := C
            alg := inferInstanceAs (Algebra A B)
            tower := inferInstanceAs (IsScalarTower k A B)
            t_map := ?_
            away := inferInstanceAs (IsLocalization.Away s B)
            good := h0
            one := h1
            neg_one := h2 }, hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm

end ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma Projection.notMem (P : Projection k A) {m : Ideal A} [m.IsPrime]
    (h : P.t ∈ m) : P.s ∉ m := by
  let K := m.ResidueField
  let x : Sol (algebraMap k K) A :=
    ⟨algebraMap A K, fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz : P.z x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)

variable (k) [CharZero k] [SmoothCurve k A]

/-- Make the shrinking contain a given finite set of primes. -/
theorem projection_at (S : Finset (PrimeSpectrum A)) :
    ∃ P : Projection k A, ∀ p ∈ S, P.s ∉ p.asIdeal := by
  classical
  have h (p : PrimeSpectrum A) : ∃ m : MaximalSpectrum A, p.asIdeal ≤ m.asIdeal := by
    obtain ⟨m, hm, h⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m, hm⟩, h⟩
  choose m hm using h
  obtain ⟨P, hP⟩ := ProjectionProof.projection (k := k) (S.image m)
  exact ⟨P, fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩

end OAI.NumberTheory.Transcendence.Curves
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Patching
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

section Points

variable {k A K : Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

theorem Sol.exists_over_maximal (ι : k →+* K) (m : Ideal A) [m.IsMaximal] :
    ∃ x : Sol ι A, RingHom.ker x = m := by
  let := ι.toAlgebra
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)), ?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- Nullstellensatz for points. -/
theorem Sol.eq_of_forall [IsReduced A] (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b := by
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices a - b ∈ (⊥ : Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have : m.IsMaximal := hm.2
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub, h x, sub_self])

theorem Sol.coprime_of_forall (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = 0 → x b ≠ 0) : IsCoprime a b := by
  suffices Ideal.span {a, b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))

end Points

namespace Curves

section ModuleMV

variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]

open Submonoid

theorem mv_inj {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf : f x = f y) (hg : g x = g y) : x = y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hf
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  rw [← one_smul R x, ← one_smul R y, ← e]
  simp only [add_smul, mul_smul, hn, hm]

theorem mv_surj {s t : R} (h : IsCoprime s t)
    (f : N →ₗ[R] Q) (g : P →ₗ[R] Q)
    [IsLocalizedModule (powers t) f] [IsLocalizedModule (powers s) g]
    (x : Q) : ∃ y z, x = f y + g z := by
  obtain ⟨⟨y, _, m, rfl⟩, hm⟩ := IsLocalizedModule.surj (powers t) f x
  obtain ⟨⟨z, _, n, rfl⟩, hn⟩ := IsLocalizedModule.surj (powers s) g x
  change t^m • x = f y at hm
  change s^n • x = g z at hn
  obtain ⟨a, b, e⟩ := h.symm.pow (m := m) (n := n)
  refine ⟨a • y, b • z, ?_⟩
  rw [map_smul, map_smul, ← hm, ← hn, ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]

private theorem mv_half (s : R)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ (k : ℕ) (z : M), f z = s^k • x ∧ g z = s^k • y := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg : g' (g z) = g' (s^n • y) := by rw [← comm, ← hz, map_smul, map_smul, eq]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hg
  refine ⟨m+n, s^m • z, ?_, ?_⟩
  · rw [map_smul, pow_add, mul_smul, hz]
  · rw [map_smul, pow_add, mul_smul]; exact hm

theorem mv_glue {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ z, f z = x ∧ g z = y := by
  obtain ⟨n, z, hx, hy⟩ := mv_half s f g f' g' comm eq
  obtain ⟨m, w, hy', hx'⟩ := mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  refine ⟨a • z + b • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, hx, hx', hy, hy', ← mul_smul, ← add_smul, e, one_smul]

end ModuleMV

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

open TensorProduct

namespace Pair

variable (T : Pair k A)

lemma ext_funcs {a b : A}
    (h : algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h' : algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'

open Submonoid

attribute [local instance] locFunc

lemma glue_funcs {p : T.P.B} {q : T.Q.B}
    (h : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a : A, algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h

lemma split_funcs (x : T.R) :
    ∃ p q, x = algebraMap T.P.B T.R p + algebraMap T.Q.B T.R q :=
  mv_surj T.coprime ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A) x

end Pair
end Projection

section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]

attribute [local instance] SMulCommClass.of_commMonoid
open KaehlerDifferential

lemma omegaMap_eq_pull (w) : omegaMap (IsScalarTower.toAlgHom k A B) w = omegaPull k A B w := by
  rw [omegaMap, omegaMapTo_toAlgHom]
  rfl

lemma omegaPull_D (a : A) :
    omegaPull k A B (D k A a) = D k B (algebraMap A B a) :=
  map_D k k A B a

lemma omegaPull_tower (w) :
    omegaPull k B R (omegaPull k A B w) = omegaPull k A R w := by
  rw [← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_comp]
  apply congrArg (fun f => omegaMap f w)
  exact AlgHom.ext fun a => (IsScalarTower.algebraMap_apply A B R a).symm

end Pull

namespace Projection.Pair

variable (T : Projection.Pair k A)

attribute [local instance] locForm

open KaehlerDifferential

lemma ext_forms {a b : Ω[A⁄k]}
    (h : omegaPull k A T.P.B a = omegaPull k A T.P.B b)
    (h' : omegaPull k A T.Q.B a = omegaPull k A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B) h h'

lemma glue_forms {p : Ω[T.P.B⁄k]} {q : Ω[T.Q.B⁄k]}
    (h : omegaPull k T.P.B T.R p = omegaPull k T.Q.B T.R q) :
    ∃ a : Ω[A⁄k], omegaPull k A T.P.B a = p ∧ omegaPull k A T.Q.B a = q :=
  mv_glue T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B)
    ((omegaPull k T.P.B T.R).restrictScalars A) ((omegaPull k T.Q.B T.R).restrictScalars A)
    (fun a => (omegaPull_tower k A T.P.B T.R a).trans
      (omegaPull_tower k A T.Q.B T.R a).symm) h

variable [SmoothCurve k A] (ι : k →+* ℂ)

lemma connected_iff [CurveTopo] :
    ConnectedSpace (Sol ι T.R) ↔ ConnectedSpace (Sol ι A) := by
  refine (CurveTopo.finite (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away T.R (T.Q.s*T.P.s)) ?_).2.1
  have hp := T.P.finite_compl ι
  have hq := T.Q.finite_compl ι
  rw [Sol.range_restrict_away T.P.s] at hp
  rw [Sol.range_restrict_away T.Q.s] at hq
  rw [Sol.coe_restrictC, Sol.range_restrict_away (T.Q.s*T.P.s)]
  refine (hq.union hp).subset ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr fun x h =>
    show IsUnit (x (T.Q.s*T.P.s)) from map_mul x _ _ ▸ IsUnit.mul h.1 h.2

/-- A covering pair of projections including a finite set of complex points
in the overlap. -/
lemma exists_through (S : Finset (Sol ι A)) :
    ∃ T : Pair k A, ∀ x ∈ S, ∃ y : Sol ι T.R, y.restrict A = x := by
  classical
  have : CharZero k := ι.charZero
  let pt (x : Sol ι A) : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  obtain ⟨P, hP⟩ := projection_at k (S.image pt)
  have hf := P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q, hQ⟩ := projection_at k ((S ∪ hf.toFinset).image pt)
  have cop : IsCoprime P.s Q.s := by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T, hp, hq⟩ := exists_pair P Q cop
  refine ⟨T, fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B := T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s), hp, hq]
  rw [Set.mem_ofPred, map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))

end Projection.Pair

open TensorProduct

lemma Cover.reduced {L : Line k} (B : Cover L) : IsReduced B := by
  let K := FractionRing L.R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)

lemma reduced_curve (ι : k →+* ℂ) [SmoothCurve k A] : IsReduced A := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through ι (A := A) ∅
  have := T.P.B.reduced
  have := T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero

lemma ext_points [SmoothCurve k A] (ι : k →+* ℂ) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b :=
  have := reduced_curve ι (A := A)
  Sol.eq_of_forall ι h

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_PathTopology
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paths on complex manifolds

* Path induction principles, including a relative variant with endpoints
  in a dense set
* Disk bases, local path connectedness
* Removing countably many points (+ dimension) doesn't affect connectivity,
  gives surjection of path classes
-/

section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient

section Path

open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace Y]

private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h

/-- Path classes are generated by arbitrarily small paths. -/
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h

/-- Paths in a simply connected subset have the same class. -/
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)

end Path
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Lisse_TopPath
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path transport for local systems

Local systems on a topological space are the sheaves whose total spaces are coverings.
Thus we have `Sheets.IsLocal.tr`, transport along paths, using the actual
monodromy of the covering. Also the map to finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}

namespace Sheets

namespace IsLocal

open scoped unitInterval

variable {x y z : X}

theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩

end IsLocal

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_TopRealize
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing path actions on good spaces

* `FrameAtlas` constructs local systems by frames with compatible transitions.
  Also useful as a way to construct path actions (e.g., freely assigning
  transitions on overlap bands for a bipartite nerve).
* For strongly locally contractible spaces, all path actions are realized
  by covering spaces and sheaves.
* The path groupoid of the site of a space. Image of ordinary paths dense
  (locally path connected), and identification with profinite completed paths
  (strongly locally contractible).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function Set

namespace Curves

universe u

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}

namespace FrameAtlas

variable {I : Type*} (A : FrameAtlas F I)

theorem act_val (i : I) (p : Path x y) (hp : range p ⊆ A.patch i) (v : A.label i) :
    A.action.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
      A.val i y (hp p.target_mem_range) v :=
  A.isLocal.tr_good ((A.frame i).good v) p (fun _ => hp (mem_range_self _))
    ⟨hp p.source_mem_range⟩ ⟨hp p.target_mem_range⟩

end FrameAtlas

/-! ## Profinite paths -/

end Curves

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path coordinates from a bipartite decomposition

Suppose a space is covered by two opens U, V, each made up of
contractible patches, and likewise for the overlap. We use
a spanning tree of the resulting graph; paths carry words in the
remaining edges. A positive crossing goes **from U to V**.

Construction via monodromy: glue two frames using edge labels.
* Generation (surjectivity) by connectedness of the tree.
* Faithfulness (injectivity): every monodromy factors through ours,
  because we can trivialize on each patch and renormalize along the tree
  (possible by acyclicity).
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite

variable {X A B : Type} [TopologicalSpace X]

namespace Parts

variable {U : Set X} (P : Parts U A)

include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part

lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _

lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dite_eq_left (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]

end Parts

section Tree

/-! A tree criterion with just what we'll need. -/

variable {V E : Type} (l r : E → V)

variable {l r}

private lemma Partial.flip {T : Set E} {s : Set V} (h : Partial l r T s) :
    Partial r l T s where
  ends e he := (h.ends e he).symm
  joins P hp := h.joins P fun e he => (hp e he).symm
  sync := by
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync (fun e => (f e).symm)
    exact ⟨g, fun e he => by rw [← hg e he, Equiv.apply_symm_apply]⟩
  card := h.card
  ne := h.ne

variable [Finite V] [Finite E]

private lemma Partial.step {T : Set E} {s : Set V} (h : Partial l r T s)
    {e} (hl : l e ∈ s) (hr : r e ∉ s) : Partial l r (insert e T) (insert (r e) s) where
  ends := by
    rintro d (rfl|hd)
    · exact ⟨.inr hl, .inl rfl⟩
    · exact ⟨.inr (h.ends d hd).1, .inr (h.ends d hd).2⟩
  joins := by
    intro P hp
    have j := h.joins P fun d hd => hp d (.inr hd)
    have k : ∀ x ∈ insert (r e) s, P (l e) ↔ P x := by
      rintro x (rfl|hx)
      · exact hp e (.inl rfl)
      · exact ⟨j _ hl _ hx, j _ hx _ hl⟩
    exact fun a ha b hb => ((k a ha).symm.trans (k b hb)).mp
  ne := insert_nonempty ..
  card := by
    rw [ncard_insert_of_notMem hr, ncard_insert_of_notMem
      (show e ∉ T from fun he => hr (h.ends e he).2), h.card]
  sync := by
    classical
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync f
    refine ⟨fun v => if v ∈ s then g v else f e (g (l e)), ?_⟩
    rintro d (rfl|hd) <;> dsimp only
    · rw [ite_eq_left hl, ite_eq_right hr]
    · rw [ite_eq_left (h.ends d hd).1, ite_eq_left (h.ends d hd).2, hg d hd]

lemma exists_tree [Nonempty V] (connected : Joins l r univ univ) :
    ∃ T, Tree l r T ∧ Nat.card T + 1 = Nat.card V := by
  let S := {s | ∃ T, Partial l r T s}
  have ne : S.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    refine ⟨{v}, ∅, ⟨by simp, by simp [Joins], ?_, by simp, singleton_nonempty v⟩⟩
    intro G _ f
    exact ⟨fun _ => Classical.ofNonempty, by simp⟩
  obtain ⟨s, ⟨T, h⟩, max⟩ := S.toFinite.exists_maximal ne
  have edge (e) : l e ∈ s ↔ r e ∈ s := by
    constructor <;> intro hl <;> by_contra hr
    · exact hr (max ⟨_, h.step hl hr⟩ (subset_insert ..) (.inl rfl))
    · exact hr (max ⟨_, (h.flip.step hl hr).flip⟩ (subset_insert ..) (.inl rfl))
  obtain ⟨v, hv⟩ := h.ne
  obtain rfl : s = univ := eq_univ_of_forall fun b =>
    connected _ (fun e _ => edge e) v trivial b trivial hv
  exact ⟨T, ⟨h.joins, h.sync⟩, by simpa using h.card⟩

end Tree

variable {G : Type} [Group G]

namespace Trace

variable (t : Trace X G)

lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm

lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dite_eq_left (hq q.source_mem_range), dite_eq_left (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))

lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this

lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let a : FrameAtlas (fun _ : X => G) Bool :=
    { patch := fun b => if b then V else U
      isOpen := fun | true => ov | false => ou
      covers := fun x => (cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
      label := fun _ => G
      val := fun b x _ => Equiv.mulLeft (h b x)
      compat := by
        intro i j r s x m n e
        by_cases eq : i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx : x ∈ U ∩ V := by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b) : h b y = h b x := by cases b <;> simp [h, hy]
        rw [g, g]
        exact e }
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right : ∀ x y (p : πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hi⟩ := a.covers x
      refine ⟨_, (a.isOpen i).mem_nhds hi, fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r, loc i p hp, mul_assoc (h i y), loc i p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans, right, one_mul]⟩
  have flat (i) : t.Flat (a.patch i) (h i) := by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩

end Trace

namespace Split

variable {U V : Set X} {E : Type} (D : Split U V A B E)

lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _

lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)

lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)

lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)

lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]

lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec

lemma joins [PreconnectedSpace X] : Joins D.l D.r univ univ := by
  intro P h i _ j _
  have a {x k} (mx : x ∈ D.patch k) : P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc : IsLocallyConstant (P ∘ D.vertex) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x, hx⟩ := (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y, hy⟩ := (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx, ← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)

lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]

variable {T : Set E}

lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]

lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx

lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]

variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}

lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩

lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]

variable {α : Type}

lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dite_eq_left m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)

variable (D)

include D in
/-- Basis rank + #vertices = 1 + #edges. -/
lemma rank [ConnectedSpace X] [Finite A] [Finite B] [Finite E] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      Nat.card α + (Nat.card A + Nat.card B) = 1 + Nat.card E := by
  have : Nonempty (A ⊕ B) := ⟨D.vertex Classical.ofNonempty⟩
  obtain ⟨T, tree, c⟩ := exists_tree D.joins
  obtain ⟨b, -⟩ := tree_basis tree (Equiv.refl _)
  refine ⟨_, inferInstance, ⟨b⟩, ?_⟩
  rw [← Nat.card_sum, ← c]
  have := Set.ncard_add_ncard_compl T
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega

end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Pieces
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport of bipartite patches

Topological lemmas for splitting patches after pullback, unramified
or with one critical value.
-/

section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}

namespace Parts

lemma of_cover [LocallyPathConnectedSpace X] (ou : IsOpen U) (ct : ContractibleSpace U)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    {x} (hx : x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)) := by
  let x' : U := ⟨x, hx⟩
  have := ou.locallyPathConnectedSpace
  have c := h.isCoveringMap_restrictPreimage U
  have := (c x').discreteTopology_fiber
  obtain ⟨e, -⟩ := Covering.trivial_of_simplyConnected c x'
  let r : Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun := fun y => ⟨y.val.val, congrArg Subtype.val y.property⟩
      invFun := fun y => ⟨⟨y.val, show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_val]

lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P : Parts U A)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    (hf : ∀ x ∈ U, Finite (Pfiber f x)) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d, (∀ x ∈ U, Nat.card (Pfiber f x) = d) → Nat.card B = Nat.card A * d := by
  choose x hx using fun a => (P.path a).nonempty
  let Q := fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have : ∀ a, Finite (Pfiber f (x a)) := fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a, Pfiber f (x a), inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion, P.union])⟩,
    fun d hd => ?_⟩
  let := Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)), Nat.card_eq_fintype_card]

end Parts

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Cuts
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

namespace Cuts

variable {p : α → ℂ}

lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)

end Cuts

variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

theorem rank_cover [ConnectedSpace X] (s : Finset ℂ)
    (hc : Continuous f) (hm : ∀ x, f x ∉ s) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf : ∀ z ∉ s, Finite (Pfiber f z))
    (d) (hd : ∀ z ∉ s, Nat.card (Pfiber f z) = d) :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A : Type} [Finite A] {U : Set ℂ} (P : Parts U A) (sub : U ⊆ (range p)ᶜ) :
      ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d := by
    rw [e] at sub
    obtain ⟨B, h₁, h₂, g⟩ := P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B, h₁, h₂, g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_, _, ⟨L⟩, l⟩ := pull C.slitParts C.slit_sub
  obtain ⟨_, _, ⟨R⟩, r⟩ := pull C.spikeParts C.spikes_sub
  obtain ⟨_, _, ⟨M⟩, m⟩ := pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β, n, b, k⟩ := Split.rank {
    left:=L, right:=R, band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β, n, b, ?_, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, hf _ (hm x)⟩
  · rw [l, r, m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Topology of smooth affine curves

Using shrinking and a slit partition, decompose complex points into a union of
two opens, each (like the intersection) a finite disjoint union of contractible
opens. Apply bipartite path calculation and Mayer–Vietoris for Betti cohomology.
-/

section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite

theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Perfect
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.IsFormBasis.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathModule.toLoopAlgebra_of _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.direct_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.segPath_refl _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_id _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_of_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_trans_trans _root_.OAI.NumberTheory.Transcendence.Curves.πpath.trans_symm_trans _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First comparison on affine curves

Reduction to the cover case by explicit patching on two principal opens.
There are separate injectivity and surjectivity arguments in that order;
this enables using injectivity for the overlap when proving surjectivity.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

namespace PerfectProof

section Paths

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

lemma pullEquiv_apply (f : X ≃ₜ Y) (x : X) (v) (p : πpath x x) :
    pullEquiv f x v p = v (p.map ⟨_, f.continuous⟩) := by obtain ⟨_⟩ := p; rfl

lemma pull_injective (f : C(X, Y)) (e : f x = y)
    (h : Function.Surjective (fun γ : πpath x x => γ.map f)) :
    Function.Injective (pull f e) := by
  subst y
  intro v w h'
  ext γ
  obtain ⟨⟨γ⟩, rfl⟩ := h γ
  exact DFunLike.congr_fun h' (.mk γ)

end Paths

attribute [local instance] analyticCurve

variable [CurveTopo]

local notation "pt" => Sol (RingHom.id ℂ)

variable {A B : Type} [CommRing A] [Algebra ℂ A] [SmoothCurve ℂ A]
  [CommRing B] [Algebra ℂ B] [SmoothCurve ℂ B]

open HdR

lemma kills_D (x : pt A) (a : A) : formIntegral x (D ℂ A a) = 0 :=
  LoopChar.ext fun _ => by simp

lemma natural [Algebra A B] [IsScalarTower ℂ A B]
    {x : pt A} {y : pt B} (e : y.restrict A = x) (w : Ω[A⁄ℂ]) :
    formIntegral y (omegaPull ℂ A B w) =
      pull (Sol.restrictC A) e (formIntegral x w) := by
  subst x
  ext γ
  obtain ⟨p⟩ := γ
  rw [← omegaMap_eq_pull]
  exact (regularWord.restrict (A := A) (.mk p) [w]).symm

variable [ConnectedSpace (pt A)]

lemma D_inj (x : pt A) {a b : A}
    (h : D ℂ A a = D ℂ A b) (hx : x a = x b) : a = b := by
  have := CurveTopo.loc A (RingHom.id ℂ)
  have : PathConnectedSpace (pt A) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ext_points (RingHom.id ℂ) fun y => ?_
  have := congrArg (fun w => regularWord (.mk (PathConnectedSpace.somePath x y)) [w]) h
  simpa only [regularWord.single_d, hx, sub_left_inj] using this

variable [PerfectCover]

lemma projection_exact (P : Projection ℂ A) (x : pt A) (y : pt P.B)
    (e : y.restrict A = x) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ b, D ℂ P.B b = omegaPull ℂ A P.B w ∧ y b = 0 := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  have hc : classOf ℂ P.B (omegaPull ℂ A P.B w) = 0 := by
    apply (PerfectCover.bijective P.B y).1
    rw [map_zero]
    change formIntegral y _ = 0
    rw [natural e, h, map_zero]
  obtain ⟨b, hb⟩ := (classOf_eq_zero _).mp hc
  exact ⟨b - algebraMap _ _ (y b), by simp [hb], by simp⟩

omit [ConnectedSpace (pt A)] [PerfectCover] [CurveTopo] in
lemma pair (x : pt A) :
    ∃ (T : Projection.Pair ℂ A) (y : pt T.R),
      y.restrict A = x ∧ (y.restrict T.P.B).restrict A = x ∧ (y.restrict T.Q.B).restrict A = x := by
  obtain ⟨T, h⟩ := Projection.Pair.exists_through (RingHom.id ℂ) {x}
  obtain ⟨y, rfl⟩ := h x (Finset.mem_singleton_self _)
  refine ⟨T, y, rfl, Sol.ext fun a => ?_, Sol.ext fun a => ?_⟩ <;>
    rw [Sol.restrict_apply, Sol.restrict_apply, Sol.restrict_apply,
      ← IsScalarTower.algebraMap_apply]

lemma vanishing (x : pt A) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ a, D ℂ A a = w := by
  obtain ⟨T, y, -, e, e'⟩ := pair x
  have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨p, hp, vp⟩ := projection_exact T.P x _ e w h
  obtain ⟨q, hq, vq⟩ := projection_exact T.Q x _ e' w h
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    apply D_inj y _ _
    · rw [← omegaPull_D, ← omegaPull_D, hp, hq, omegaPull_tower, omegaPull_tower]
    · exact vp.trans vq.symm
  obtain ⟨a, rfl, rfl⟩ := T.glue_funcs eq
  exact ⟨a, T.ext_forms (by rw [omegaPull_D, hp]) (by rw [omegaPull_D, hq])⟩

lemma projection_surj (P : Projection ℂ A) {x : pt A} {y : pt P.B}
    (e : y.restrict A = x) (v : LoopChar x) :
    ∃ w, formIntegral y w = pull (Sol.restrictC A) e v := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨w, h⟩ := (PerfectCover.bijective P.B y).2 (pull (Sol.restrictC A) e v)
  obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
  exact ⟨w, h⟩

lemma bijective (x : pt A) : Function.Bijective (integral x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w h
    obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
    exact (classOf_eq_zero w).mpr (vanishing x w h)
  · intro v
    obtain ⟨T, y, e₀, e, e'⟩ := pair x
    have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
    obtain ⟨p, hp⟩ := projection_surj T.P e v
    obtain ⟨q, hq⟩ := projection_surj T.Q e' v
    have hz : formIntegral y
        (omegaPull ℂ T.P.B T.R p - omegaPull ℂ T.Q.B T.R q) = 0 := by
      rw [map_sub, natural rfl, natural rfl, hp, hq, sub_eq_zero]
      trans pull (Sol.restrictC A) e₀ v
      · apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm
      · symm; apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.Q.B T.R a).symm
    obtain ⟨z, hz⟩ := vanishing y _ hz
    obtain ⟨a, b, rfl⟩ := T.split_funcs z
    have eq : omegaPull ℂ T.P.B T.R (p - D ℂ T.P.B a) =
        omegaPull ℂ T.Q.B T.R (q + D ℂ T.Q.B b) := by
      rw [map_add] at hz
      rw [map_sub, map_add, omegaPull_D, omegaPull_D, sub_eq_iff_eq_add, add_assoc,
        add_comm (D ℂ T.R (algebraMap _ _ b)), hz, add_sub_cancel]
    obtain ⟨w, hw, -⟩ := T.glue_forms eq
    refine ⟨classOf ℂ A w, ?_⟩
    change formIntegral x w = v
    apply pull_injective (Sol.restrictC A) e (T.P.surjective_path _ _ _)
    rw [← natural, hw, map_sub, hp, kills_D, sub_zero]

end PerfectProof

open PerfectProof

attribute [local instance] analyticCurve

private theorem perfectGeneral [CurveTopo] [PerfectCover]
    {k A B : Type} [Field k] [Algebra k ℂ] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra ℂ B] [IsScalarTower k ℂ B]
    [SmoothCurve k A] [SmoothCurve ℂ B]
    [ConnectedSpace (Sol (algebraMap k ℂ) A)]
    (f : A →ₐ[k] B) (hf : IsBaseChange ℂ (HdR.mapTo ℂ f))
    (e : Sol (RingHom.id ℂ) B ≃ₜ Sol (algebraMap k ℂ) A)
    (he : ∀ p a, e p a = p (f a)) (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w] := by
  have : ConnectedSpace (Sol (RingHom.id ℂ) B) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨hf.equiv.trans
    ((LinearEquiv.ofBijective (HdR.integral _) (bijective (e.symm x))).trans
      (pullEquiv e.symm x)), ?_⟩
  intro w γ
  simp only [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul, HdR.mapTo_classOf,
    pullEquiv_apply, LinearEquiv.ofBijective_apply, HdR.integral_classOf]
  exact regularWord.homeo γ f e he [w]

theorem Perfect.assemblyStep [CurveTopo] [PerfectCover] : Perfect where
  equiv_exists {k A} _ _ _ _ _ _ x := by
    let e : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol (algebraMap k ℂ) A :=
      Sol.tensorHomeomorph
    exact perfectGeneral _ (HdR.isBaseChange_tensor k ℂ A) e (fun _ _ => rfl) x

end OAI.NumberTheory.Transcendence.Curves
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_RCost_TraceSplit
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace-polynomial identities over split fibers
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_FiberField
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field of the fiber

Consider the field generated by all values of fiber points, inside an
algebraically closed field extension of a field containing the base point.
In characteristic zero this field is finite Galois. If a regular trivializer
is given, the degree of the field divides the trivializer degree; without
one, we can use the factorial of the cover degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]

variable {A ι x E}

variable {E' : Type} [Field E'] [Algebra K E']

variable (A ι x)

theorem bijective_pushFiberOver [IsAlgClosed E] (σ : E →ₐ[K] E') :
    Function.Bijective (pushFiberOver σ : A.FiberOver ι x E → _) := by
  have h : σ.toRingHom.comp ((algebraMap K E).comp ι) = (algebraMap K E').comp ι :=
    DFunLike.ext _ _ fun _ => σ.commutes _
  let e := A.mapFiberOf σ.toRingHom h (σ.commutes x)
  have he : ∀ p, pushFiberOver σ p = e p := fun _ =>
    Subtype.ext (Sol.ext fun _ => (A.mapFiberOf_apply ..).symm)
  rw [funext he]
  exact e.bijective

theorem map_fiberField_le (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ ≤ A.fiberField ι x E' := by
  rw [IntermediateField.map_le_iff_le_comap, fiberField_le_iff]
  exact fun p a => mem_fiberField (pushFiberOver σ p) a

theorem map_fiberField [IsAlgClosed E] (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ = A.fiberField ι x E' := by
  refine (A.map_fiberField_le ι x σ).antisymm ?_
  rw [fiberField_le_iff]
  intro p a
  obtain ⟨p, rfl⟩ := (A.bijective_pushFiberOver ι x σ).2 p
  exact ⟨_, mem_fiberField p a, rfl⟩

variable (E)

instance normal_fiberField [IsAlgClosed E] : Normal K (A.fiberField ι x E) := by
  let σ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have h : Normal K (A.fiberField ι x (AlgebraicClosure K)) :=
    IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.map_fiberField_le ι x _
  rw [← A.map_fiberField ι x σ]
  exact Normal.of_algEquiv ((A.fiberField ι x (AlgebraicClosure K)).equivMap σ)

instance isGalois_fiberField [IsAlgClosed E] [CharZero K] :
    IsGalois K (A.fiberField ι x E) := by
  exact .mk

section Action

local notation "M" => A.fiberField ι x E
variable {A ι x E}

variable (A ι x E)

variable {A ι x E}

variable (A ι x E)

theorem fiberPerm_injective : Function.Injective (A.fiberPerm ι x E) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨p, a, rfl⟩
  exact Subtype.ext <| congrArg (fun π : Equiv.Perm (A.FiberOver ι x E) => (π p).val a) h

instance finiteDimensional_fiberField [IsAlgClosed E] [CharZero K] :
    FiniteDimensional K M := by
  have : Finite (M ≃ₐ[K] M) := Finite.of_injective _ (A.fiberPerm_injective ι x E)
  exact IsGalois.finiteDimensional_of_finite ..

end Action

theorem finrank_fiberField_dvd_factorial [IsAlgClosed E] [CharZero K] :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg.factorial := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective _ (A.fiberPerm_injective ι x E)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (A.card_fiber_le ..)

theorem card_fiberOver [IsAlgClosed E] (hx : L.d.eval₂ ι x ≠ 0) :
    Fintype.card (A.FiberOver ι x E) = A.deg :=
  A.card_fiber (by rw [← Polynomial.hom_eval₂]; simpa using hx)

private theorem dvd_of_free (G X : Type*) [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g g' : G, g • x = g' • x → g = g') :
    Nat.card G ∣ Nat.card X := by
  let s := MulAction.orbitRel G X
  let f : G × Quotient s → X := fun (g, q) => g • q.out
  have hf (g : G) (q : Quotient s) : Quotient.mk s (f (g, q)) = q :=
    Eq.trans (Quotient.sound (show s (f (g, q)) q.out from ⟨g, rfl⟩)) (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ e
      have hq : q = q' := (hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
      subst q'
      exact Prod.ext (h _ _ _ e) rfl
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact ⟨(g, Quotient.mk s x), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  exact dvd_mul_right _ _

variable {A} {T : Cover L}

theorem fiberPerm_pull
    (f : A →ₐ[L.R] A)
    (σ : A.fiberField ι x E ≃ₐ[K] A.fiberField ι x E) (p : A.FiberOver ι x E) :
    A.fiberPerm ι x E σ (pullFiber f p) =
      pullFiber f (A.fiberPerm ι x E σ p) :=
  rfl

variable [IsAlgClosed E]

theorem Regular.finrank_fiberField_dvd [CharZero K]
    (h : A.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg := by
  rw [← IsGalois.card_aut_eq_finrank, ← A.card_fiberOver ι x E hx, ← Nat.card_eq_fintype_card]
  let := A.fiberAction ι x E
  refine dvd_of_free _ _ ?_
  intro p σ τ he
  change A.fiberPerm ι x E σ p = A.fiberPerm ι x E τ p at he
  apply A.fiberPerm_injective
  apply Equiv.ext
  intro q
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨i, rfl⟩ := (hf p).2 q
  rw [fiberPerm_pull, fiberPerm_pull, he]

variable {ι x E}

theorem SplitBy.fiberField_le_adjoin
    (hs : A.SplitBy T) (p : T.FiberOver ι x E) :
    A.fiberField ι x E ≤ IntermediateField.adjoin K (Set.range p.val) := by
  rw [fiberField_le_iff]
  intro q a
  obtain ⟨f, hf⟩ := hs
  obtain ⟨i, rfl⟩ := (hf p).2 q
  exact IntermediateField.subset_adjoin K _ ⟨f i a, rfl⟩

theorem Regular.fiberField_eq
    (h : A.Regular) (p : A.FiberOver ι x E) :
    A.fiberField ι x E = IntermediateField.adjoin K (Set.range p.val) := by
  refine (h.1.fiberField_le_adjoin p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_fiberField p a

variable (ι x E)

theorem SplitBy.fiberField_le
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    A.fiberField ι x E ≤ T.fiberField ι x E := by
  have hp : Nonempty (T.FiberOver ι x E) := by
    rw [← Fintype.card_pos_iff, T.card_fiberOver ι x E hx]
    exact Nat.pos_of_ne_zero hT.2
  obtain ⟨p⟩ := hp
  rw [hT.fiberField_eq p]
  exact hs.fiberField_le_adjoin p

theorem SplitBy.finrank_fiberField_dvd [CharZero K]
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ T.deg :=
  (IntermediateField.finrank_dvd_of_le_right (hs.fiberField_le ι x E hT hx)).trans
    (hT.finrank_fiberField_dvd ι x E hx)

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Growth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral norms and power sums

This file proves spectral growth and the trace test, as well as the Gauss criterion
and a bound for puncture leading coefficients. For growth, the trace of x^m is a
polynomial of degree at most n*m. Its coefficients are bounded by the value bounds
on a disk. Evaluating farther away gives power sum bounds. Taking all m is important:
we can ignore losses linear in m to get sharp bounds on the individual values.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open DiskEstimates
open Polynomial hiding taylor

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}

namespace Growth

variable {x : A}

theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h

variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}

theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)

theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]

variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs

theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m

theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h

end Growth

theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)

variable {Ω : Type} [NontriviallyNormedField Ω]

theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)

section Leading

open LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}

omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa

theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]

theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb

end Leading

/-! ## Gauss points of disks -/

section

variable {E : Type} [NormedField E]

namespace ReadsDisk

variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}

omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]

omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]

omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m

theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM

omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]

end ReadsDisk

omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

/-- In a smaller closed disk inside an ordinary open disk, also for nonregular x. -/
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]

theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_N_Orthogonal
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Orthogonal bases

Ultrametric Gram–Schmidt in finite dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module

variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

private theorem extend_one {P : Submodule K V} (ht : P ≠ ⊤) (hc : IsClosed (P : Set V))
    (c : ℝ) (hc₁ : 1 ≤ c) (hd : c = 1 → DiscreteValues P) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ P, ∀ a : K,
      max ‖a • y‖ ‖z‖ ≤ c * ‖a • y + z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ P := by
    by_contra! h
    exact ht (top_unique fun x _ => h x)
  let d := Metric.infDist x (P : Set V)
  have hne : (P : Set V).Nonempty := ⟨_, P.zero_mem⟩
  have hpos : 0 < d := (Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq]; exact hx)
  obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, dist x w ≤ c * d := by
    rcases hc₁.eq_or_lt with rfl | h
    · obtain ⟨r, hr, hr'⟩ := hd rfl d hpos
      obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp hr
      refine ⟨w, hwP, ?_⟩
      rw [one_mul]
      by_contra! h
      obtain ⟨u, huP, hu⟩ := (Metric.infDist_lt_iff hne).mp h
      have hw' : dist u w < r :=
        (IsUltrametricDist.dist_triangle_max u x w).trans_lt
          (max_lt (by rw [dist_comm]; exact hu.trans hw) hw)
      have hs : dist u w ≤ d := by
        rw [dist_eq_norm] at hw' ⊢
        exact hr' ⟨_, P.sub_mem huP hwP⟩ hw'
      exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
        (max_lt hu (hs.trans_lt h)))
    · obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < c * d from lt_mul_of_one_lt_left hpos h)
      exact ⟨_, hwP, hw.le⟩
  refine ⟨x - w, sub_ne_zero.mpr (by rintro rfl; contradiction), ?_⟩
  intro z hz a
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hb : ‖a • (x - w)‖ ≤ c * ‖a • (x - w) + z‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, norm_zero]; exact mul_nonneg hc₀ (norm_nonneg _)
    rw [norm_smul, ← dist_eq_norm, show a • (x - w) + z = a • (x - (w - a⁻¹ • z)) by
         rw [← sub_add, smul_add, smul_inv_smul₀ ha],
        norm_smul, mul_left_comm c, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem (show _ ∈ (P : Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
      (norm_nonneg _)
  refine max_le hb ?_
  have h := IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w) + z)
  rw [neg_add_cancel_left, norm_neg] at h
  exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))


variable {ι : Type*} [Fintype ι]

variable {e : ι → V} {c : ℝ}

omit [IsUltrametricDist V] in
theorem IsFrame.linearIndependent (h : IsFrame K e c) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  simpa [ha, h.1] using h.2 a i

theorem IsFrame.discrete (h : IsFrame K e 1) (hd : DiscreteValues K) :
    DiscreteValues (Submodule.span K (Set.range e)) := by
  intro d hp
  have he i : 0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
  choose r hr hr' using fun i => hd _ (div_pos hp (he i))
  obtain ⟨y, hy, hy'⟩ : ∃ y > d, ∀ i, y ≤ r i * ‖e i‖ := by
    cases isEmpty_or_nonempty ι
    · exact ⟨d + 1, lt_add_one d, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => r i * ‖e i‖
      exact ⟨_, (div_lt_iff₀ (he i)).mp (hr i), hi⟩
  refine ⟨_, hy, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  change ‖∑ i, a i • e i‖ < y → ‖∑ i, a i • e i‖ ≤ d
  intro hx'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  have hbound := h.2 a i
  rw [norm_smul, one_mul] at hbound
  rw [norm_smul, ← le_div_iff₀ (he i)]
  apply hr'
  apply lt_of_mul_lt_mul_right _ (he i).le
  exact hbound.trans_lt (hx'.trans_le (hy' i))

theorem exists_frame [CompleteSpace K] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ finrank K V)
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) :
    ∃ e : Fin n → V, IsFrame K e c := by
  induction n generalizing c with
  | zero => exact ⟨0, isEmptyElim, fun _ => isEmptyElim⟩
  | succ n ih =>
    have hroot := Real.one_le_sqrt.mpr hc
    have hmul := Real.mul_self_sqrt (zero_le_one.trans hc)
    have hd' : √c = 1 → DiscreteValues K :=
      fun h => hd (by rw [← hmul, h, one_mul])
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn) hroot hd'
    let P := Submodule.span K (Set.range e)
    have ht : P ≠ ⊤ := by
      have : finrank K P = n := (finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
      intro h
      rw [h, finrank_top] at this
      omega
    have hdP : √c = 1 → DiscreteValues P := by
      intro h
      rw [h] at he
      exact he.discrete (hd' h)
    obtain ⟨y, hy, hy'⟩ := extend_one ht P.closed_of_finiteDimensional _ hroot hdP
    refine ⟨Fin.cons y e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using he.1 i
    · intro a i
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let b := fun j : Fin n => a j.succ
      have hz : (∑ j, b j • e j) ∈ P :=
        (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp (hy' _ hz (a 0))
      rw [← hmul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
      | succ j =>
        rw [Fin.cons_succ]
        exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

variable (K V)

theorem exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc : 1 ≤ c)
    (hd : c = 1 → DiscreteValues K) :
    ∃ e : Basis (Fin (finrank K V)) K V, IsFrame K e c := by
  obtain ⟨e, he⟩ := exists_frame (K := K) (V := V) le_rfl hc hd
  have htop := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
  refine ⟨Basis.mk he.linearIndependent htop.ge, ?_⟩
  rwa [Basis.coe_mk]

variable {K V} {b : Basis ι K V}

omit [IsUltrametricDist V] in
theorem IsFrame.repr_bound (h : IsFrame K b c) (v : V) (i : ι) :
    ‖b.repr v i‖ * ‖b i‖ ≤ c * ‖v‖ := by
  have hv := h.2 (b.repr v) i
  rwa [norm_smul, b.sum_repr] at hv

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_N_Trace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace gap and base change

A real-valued alternative to the different: least (infimal) norm
of an element with trace one. In finite separable extensions of
complete ultrametric fields it bounds every diagonal projector
after splitting, with equality in orthogonal coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module
open scoped Classical

section Dual

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

theorem repr_eq_trace (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = Algebra.trace K L (b.traceDual i * x) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual] at h
  rw [mul_comm]
  exact h

variable {C : Type*} [Field C] [Algebra K C] [IsAlgClosed C]

theorem traceDual_diagonal (b : Basis ι K L) (τ σ : L →ₐ[K] C) :
    ∑ i, τ (b i) * σ (b.traceDual i) = if σ = τ then 1 else 0 := by
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
    (fun g => (∑ i, τ (b i) * g (b.traceDual i)) - if g = τ then 1 else 0) ?_ σ
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i, τ (b.repr x i • b i) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← map_mul, ← trace_eq_sum_embeddings]
      rw [repr_eq_trace, map_smul, Algebra.smul_def, mul_comm (τ _)]
    _ = _ := by rw [← map_sum, b.sum_repr]; simp

theorem sum_mul_traceDual (b : Basis ι K L) :
    ∑ i, b i * b.traceDual i = 1 := by
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply (show Function.Injective τ from τ.injective)
  simp only [map_sum, map_mul, map_one, traceDual_diagonal, ite_true, if_true]

end Dual

section Gap

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]

private theorem traceGap_bddBelow : BddBelow (norm '' {x | Algebra.trace K L x = 1}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩

theorem traceGap_le {x : L} (hx : Algebra.trace K L x = 1) :
    traceGap K L ≤ ‖x‖ :=
  csInf_le (traceGap_bddBelow K L) ⟨x, hx, rfl⟩

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem le_traceGap {r : ℝ} (h : ∀ x : L, Algebra.trace K L x = 1 → r ≤ ‖x‖) :
    r ≤ traceGap K L := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  refine le_csInf ⟨‖x‖, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem traceGap_nonneg : 0 ≤ traceGap K L :=
  le_traceGap _ _ fun _ _ => norm_nonneg _

end Gap

section Norm

variable (K L : Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]

theorem traceGap_mul_norm_trace_le (x : L) :
    traceGap K L * ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  by_cases e : Algebra.trace K L x = 0
  · simp [e]
  rw [← le_div_iff₀ (norm_pos_iff.mpr e), div_eq_inv_mul, ← norm_inv, ← norm_smul]
  exact traceGap_le _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e])

theorem traceGap_mul_norm_finrank_le_one :
    traceGap K L * ‖(finrank K L : K)‖ ≤ 1 := by
  have h := traceGap_mul_norm_trace_le K L (algebraMap K L 1)
  rwa [Algebra.trace_algebraMap, map_one, norm_one, nsmul_one] at h

variable {K L}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b : Basis ι K L}

theorem IsFrame.mul_traceDual_le {c : ℝ} (h : IsFrame K b c) (hc : 0 < c) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ ≤ c * traceGap K L := by
  rw [← div_le_iff₀' hc]
  apply le_traceGap
  intro x hx
  rw [div_le_iff₀' hc, ← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
  have hy := h.repr_bound (x / b.traceDual i) i
  rwa [repr_eq_trace, mul_div_cancel₀ _ (b.traceDual.ne_zero i), hx, norm_one, one_mul,
    norm_div, ← mul_div_assoc] at hy

variable (K L)

private theorem le_of_slack {a b : ℝ} (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  have he : a ≤ 1 * b := by
    apply ge_of_tendsto (f := fun c => c * b) (x := nhdsWithin (1 : ℝ) (Set.Ioi 1))
    · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin h
  simpa using he

theorem one_le_traceGap [CompleteSpace K] [IsUltrametricDist L] : 1 ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨e, he⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have hc₀ := zero_lt_one.trans hc
  rw [← norm_one (α := L), ← sum_mul_traceDual e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc₀.le (traceGap_nonneg _ _))
  intro i _
  rw [norm_mul]
  exact he.mul_traceDual_le hc₀ i

end Norm

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_UltraLift
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative infinitesimal lifting on an ultrametric field

If a formal power-series deformation of identity on the base has contractive
coefficients, its lift to a finite separable extension has controlled coefficients,
with an estimate in terms of the trace gap. This will be applied at a Gauss point.

Proof idea: apply separability to **approximate** derivations, using an almost
orthogonal basis and its trace dual. Vanishing of relative differentials of
the field extension is the special case with zero error. Then bound the
coefficients by induction.

We also construct the bounded Taylor expansion on the complete Gauss field
(`IsGauss.exists_taylor`).
-/

section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module PowerSeries

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_repr_mul_traceDual (b : Basis ι K L) (x : L) (j : ι) :
    ∑ i, (b.repr (x * b i) j) • b.traceDual i = x * b.traceDual j := by
  convert b.traceDual.sum_repr (x * b.traceDual j) using 1
  all_goals try with_reducible_and_instances rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_trace, repr_eq_trace, b.traceDual_traceDual]
  congr 2
  ring

private theorem defect_eq (b : Basis ι K L) (D : L →+ L) (x : L) :
    D x =
      ∑ i, ((D x * b i + x * D (b i) - D (x * b i)) +
        ∑ j, (D ((b.repr (x * b i) j) • b j) - (b.repr (x * b i) j) • D (b j)))
        * b.traceDual i := by
  simp_rw [Finset.sum_sub_distrib, ← map_sum, b.sum_repr,
    ← add_sub_assoc, sub_add_cancel]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_traceDual, mul_one]
  rw [eq_sub_iff_add_eq, add_right_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [smul_mul_assoc, ← mul_smul_comm _ (D (b j)), ← Finset.mul_sum,
    sum_repr_mul_traceDual]
  ring

end

variable [CompleteSpace K] [IsUltrametricDist L]

open Filter Topology

/-- Quantitative unramifiedness: additive D satisfying the product rule approximately,
and small on scalars, is small; loss in the estimate bounded by the gap in the trace. -/
theorem derivation_bound (D : L →+ L) {M : ℝ} (hM : 0 ≤ M)
    (d : ∀ x y, ‖D x * y + x * D y - D (x * y)‖ ≤ M * (‖x‖ * ‖y‖))
    (hd : ∀ a, ‖D (algebraMap K L a)‖ ≤ M * ‖a‖)
    (x : L) :
    ‖D x‖ ≤ M * ‖x‖ * traceGap K L := by
  have s (a : K) (y : L) : ‖D (a • y) - a • D y‖ ≤ M * (‖a‖ * ‖y‖) := by
    simp only [Algebra.smul_def]
    set z := algebraMap K L a
    rw [show _ - z * D y =
        D z * y - (D z * y + z * D y - D (z * y)) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    · simpa only [norm_neg, z, norm_algebraMap'] using d z y

  rw [← one_mul (M * _), ← one_mul (traceGap _ _)]
  refine ge_of_tendsto (show Tendsto (fun c => c * (M * ‖x‖) * (c * traceGap K L))
    (𝓝[>] (1 : ℝ)) (𝓝 _) from
    (continuousWithinAt_id.mul continuousWithinAt_const).mul
      (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨b,hb⟩ := exists_basis K L hc.le (fun e => (hc.ne' e).elim)
  have := traceGap_nonneg K L
  rw [defect_eq b D x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.mul_traceDual_le hc0 i) (by positivity))
  rw [← mul_assoc _ ‖b i‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [mul_assoc, mul_assoc]
    exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => (s ..).trans ?_)
    rw [mul_left_comm c M, mul_assoc, mul_assoc, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.repr_bound _ j) hM


/-- Coefficient bounds for lifting a Hasse-Schmidt derivation. -/
theorem coeff_bound_of_base (f : L →+* L⟦X⟧)
    (hf : ∀ x, constantCoeff (f x) = x)
    (hd : ∀ (n : ℕ) a, ‖coeff n (f (algebraMap K L a))‖ ≤ ‖a‖)
    (n : ℕ) (x : L) :
    ‖coeff n (f x)‖ ≤ ‖x‖ * traceGap K L ^ (2 * n - 1) := by
  have hG := one_le_traceGap K L
  set G := traceGap K L
  have hGp : 0 ≤ G := zero_le_one.trans hG
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, ← mul_assoc, mul_comm ‖x‖]
    let D := (coeff (R := L) n).toAddMonoidHom.comp f.toAddMonoidHom
    refine derivation_bound D (by positivity) ?_
      (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
    intro a b
    change ‖coeff n (f a) * b + a * coeff n (f b) - coeff n (f (a*b))‖ ≤ _
    rw [norm_sub_rev, map_mul]
    have h : coeff n (f a * f b) - (coeff n (f a) * b + a * coeff n (f b)) =
        coeff n ((f a - C a) * (f b - C b)) := by
      simp [mul_sub, sub_mul, coeff_C, hn]
      ring
    rw [h, coeff_mul]
    have hn0 : 0 ≤ G ^ (2*n-2) * (‖a‖ * ‖b‖) := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
    rintro ⟨i,j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    change i + j = n at hij
    by_cases hi : i = 0
    · simpa [hi,hf] using hn0
    by_cases hj : j = 0
    · simpa [hj,hf] using hn0
    simp only [map_sub, coeff_C, hi, hj, ite_false, if_false, sub_zero]
    rw [norm_mul]
    refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add,
      show 2*i-1+(2*j-1) = 2*n-2 by omega, mul_comm]

/-- Weaker but convenient: cost in terms of a multiple g of the degree. -/
theorem lift_norm (t : K →+* K⟦X⟧)
    (ht : ∀ x, constantCoeff (t x) = x)
    (hd : ∀ (n : ℕ) x, ‖coeff n (t x)‖ ≤ ‖x‖)
    {g : ℕ} (hg : finrank K L ∣ g) :
    ∃ f : L →+* L⟦X⟧, (∀ x, constantCoeff (f x) = x) ∧
      (∀ a, f (algebraMap K L a) = map (algebraMap K L) (t a)) ∧
      (∀ (n : ℕ) x, ‖coeff n (f x)‖ * (‖(g : L)‖ ^ 2)^n ≤ ‖x‖) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨f,he,hf⟩ := Curves.Taylor.exists_lift
    ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, ht]; rfl)
  refine ⟨f,hf,he, fun n x => ?_⟩
  have hb := coeff_bound_of_base (K := K) f hf
    (by simpa only [he, RingHom.comp_apply, coeff_map, norm_algebraMap']) n x
  have hG := traceGap_nonneg K L
  have hg' : traceGap K L * ‖(g : L)‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := hg
    rw [Nat.cast_mul, norm_mul, ← mul_assoc]
    have hm : traceGap K L * ‖(finrank K L : L)‖ ≤ 1 := by
      simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
        traceGap_mul_norm_finrank_le_one K L
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      (IsUltrametricDist.norm_natCast_le_one ..)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_traceGap K L) (Nat.sub_le _ _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')

end OAI.NumberTheory.Transcendence.Ultrametric

namespace OAI.NumberTheory.Transcendence.IsGauss

/-! ## Taylor on a completed Gauss field -/

open PowerSeries
open scoped Polynomial

variable {k K : Type*} [Field k] [NormedField K] [IsUltrametricDist K]
  {ι : k →+* K} {z : K}

private theorem taylor_bound (hz : IsGauss ι z) (p : k[X]) (n : ℕ) :
    ‖(Polynomial.taylor z (p.map ι)).coeff n‖ ≤ ‖p.eval₂ ι z‖ := by
  rw [Polynomial.taylor_coeff]
  refine Gauss.norm_eval_le (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
  rw [RingHom.id_apply, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.norm_coeff_le ..)

/-- Estimate a quotient, assuming denominator coefficients bounded by constant modulus. -/
private theorem quot_bound (x y : K⟦X⟧) (hy : constantCoeff y ≠ 0)
    (h : ∀ i, ‖coeff i y‖ ≤ ‖constantCoeff y‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, ‖coeff i (x * y)‖ ≤ M * ‖constantCoeff y‖) (i : ℕ) :
    ‖coeff i x‖ ≤ M := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy), ← norm_mul, ← coeff_mul_C]
    have he : x * C (constantCoeff y) = x * y + x * (C (constantCoeff y) - y) := by ring
    rw [he, map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
    rw [coeff_mul]
    have hb : 0 ≤ M * ‖constantCoeff y‖ := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
    rintro ⟨a,b⟩ hab
    have hn : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h0 : b = 0
    · simpa [h0] using hb
    rw [norm_mul]
    refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
    simpa [coeff_C,h0] using h b

open scoped nonZeroDivisors

private theorem exists_rat (hz : IsGauss ι z) :
    ∃ f : RatFunc k →+* K⟦X⟧,
      (∀ p : k[X], f (algebraMap _ _ p) = (Polynomial.taylor z (p.map ι) : K[X])) ∧
      (∀ a, constantCoeff (f a) = hz.evalRat a) ∧
      (∀ a i, ‖coeff i (f a)‖ ≤ ‖hz.evalRat a‖) := by
  let g := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
  have hg (p : k[X]) : constantCoeff (g p) = p.eval₂ ι z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (Polynomial.taylor z (p.map ι) : K⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  have hu (p : k[X]⁰) : IsUnit (g p) := by
    rw [isUnit_iff_constantCoeff, hg]
    exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
  let f : RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap _ _ p) = g p := IsLocalization.lift_eq _ _
  have he : constantCoeff.comp f = hz.evalRat := by
    apply IsLocalization.ringHom_ext k[X]⁰
    exact RingHom.ext fun p => by simp [hf,hg]
  refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
  have hb (p : k[X]) (i : ℕ) : ‖coeff i (g p)‖ ≤ ‖constantCoeff (g p)‖ := by
    rw [hg]
    change ‖coeff i (Polynomial.taylor z (p.map ι) : K⟦X⟧)‖ ≤ _
    rw [Polynomial.coeff_coe]
    exact taylor_bound hz p i
  obtain ⟨⟨p,q⟩,h⟩ := IsLocalization.surj k[X]⁰ a
  refine quot_bound (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
  rw [← he, RingHom.comp_apply _ f, ← norm_mul, ← map_mul, ← hf q, ← map_mul, h, hf]
  exact hb p i

variable [CompleteSpace K]

open PowerSeries.WithPiTopology

omit [IsUltrametricDist K] in
private theorem extendBounded {σ : k →+* K} (hd : DenseRange σ)
    (f : k →+* K⟦X⟧) (hb : ∀ a i, ‖coeff i (f a)‖ ≤ ‖σ a‖) :
    ∃ g : K →+* K⟦X⟧, Continuous g ∧ ∀ a, g (σ a) = f a := by
  let := NormedField.induced k K σ σ.injective
  have hu := (AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
  have hc : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_iff_coeff_tendsto]
    intro i
    rw [map_zero]
    apply squeeze_zero_norm (fun a => hb a i)
    change Filter.Tendsto (fun a => ‖a‖) _ _
    simpa using (continuous_norm.tendsto (0 : k))
  exact ⟨IsDenseInducing.extendRingHom hu hd hc,
    (uniformContinuous_uniformly_extend hu hd hc).continuous,
    (hu.isDenseInducing hd).extend_eq hc.continuous⟩

/-- Taylor expansion at the Gauss variable in the complete Gauss field,
with all coefficients contractive. -/
theorem exists_taylor (hz : IsGauss ι z) (hd : DenseRange hz.evalRat) :
    ∃ g : K →+* K⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      (∀ n a, ‖coeff n (g a)‖ ≤ ‖a‖) ∧
      (∀ c, g (ι c) = C (ι c)) ∧ g z = C z + X := by
  obtain ⟨f,hp,hf,hb⟩ := exists_rat hz
  obtain ⟨g,hc,hg⟩ := extendBounded hd f hb
  have hp' (p : k[X]) :
      g (p.eval₂ ι z) = (Polynomial.taylor z (p.map ι) : K[X]) := by
    rw [← hz.evalRat_polynomial, hg, hp]
  refine ⟨g,fun a => hd.induction_on a ?_ ?_, fun n a => hd.induction_on a ?_ ?_,
    fun c => by simpa using hp' (Polynomial.C c),
    by simpa [add_comm] using hp' Polynomial.X⟩
  · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
  · intro a
    rw [hg, hf]
  · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
  · intro a
    rw [hg]
    exact hb a n

end OAI.NumberTheory.Transcendence.IsGauss
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Gauss_Overfield
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of Gauss fields

Some API to get existence of completions and completed algebraic
closures, particularly for the Gauss setup. The constructions via
uniform-space completion and spectral norm parallel Mathlib's
`PadicComplex`.

* `Gauss.exists_completion`, `exists_closure`, `exists_algClosed`,
  `exists_completedGauss`, `exists_isGauss`.
* `Gauss.exists_iso_extension` (dense extension of norm-preserving maps).
* `Gauss.exists_abs_extension` along arbitrary field extensions
  (in characteristic zero).
* `IsGauss`: substitution; closed subfield; values; extension of
  constants to closure; degree over the power-substituted subfield
  (`finrank_pow`).
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Gauss

open Topology UniformSpace

variable {k : Type u} [Field k]

/-- Existence of a completed field. -/
theorem exists_completion (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K), (∀ a, ‖ι a‖ = v a) ∧ DenseRange ι := by
  let := v.toNormedField
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
  let : NontriviallyNormedField (Completion k) :=
    { non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨a, by rwa [Completion.norm_coe]⟩ }
  exact ⟨Completion k, inferInstance, IsUltrametricDist.of_normedAlgebra k,
    inferInstance, algebraMap _ _, Completion.norm_coe, Completion.denseRange_coe⟩

/-- Existence of a completed algebraic closure. -/
theorem exists_closure (K : Type u) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let A := AlgebraicClosure K
  let := spectralNorm.normedField K A
  let := spectralNorm.normedAlgebra K A
  have := IsUltrametricDist.of_normedAlgebra K (L := A)
  have hnt : ∃ a : A, 1 < ‖a‖ := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K A a, by rwa [norm_algebraMap']⟩
  obtain ⟨Ω, n, ult, cp, j, hj, hd⟩ := exists_completion
    (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
  change ∀ a, ‖j a‖ = ‖a‖ at hj
  let := normedAlgebra (j.comp (algebraMap K A))
    (fun a ↦ (hj _).trans (norm_algebraMap' A a))
  let := j.toAlgebra
  have := (RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
  refine ⟨Ω, n, ult, cp, IsAlgClosed.of_denseRange (K := A) hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨a, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
    ({ j with commutes' := fun _ ↦ rfl } : A →ₐ[K] Ω)

theorem exists_algClosed_of_nontrivial [CharZero k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨K, _, _, _, j, hj, _⟩ := exists_completion v hv hnt
  have := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨Ω, n, ult, cp, ac, alg, _⟩ := exists_closure K
  exact ⟨Ω, n, ult, cp, ac, (algebraMap K Ω).comp j,
    fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem gaussAbs_nontrivial (hnt : ∃ a, 1 < v a) : ∃ f, 1 < gaussAbs v hv f := by
  obtain ⟨a, ha⟩ := hnt
  exact ⟨RatFunc.C a, by rwa [gaussAbs_C]⟩

include hv in
/-- Existence of a completed Gauss field. -/
theorem exists_completedGauss (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K) (x : K) (hx : IsGauss ι x),
      (∀ a, ‖ι a‖ = v a) ∧ DenseRange hx.evalRat := by
  obtain ⟨K, n, ult, cp, j, hj, hd⟩ := exists_completion
    (gaussAbs v hv) (nonarch_gaussAbs v hv) (gaussAbs_nontrivial v hv hnt)
  refine ⟨K, n, ult, cp, _, _, IsGauss.of_evalRat v hv j hj,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), ?_⟩
  rwa [IsGauss.evalRat_eq]

open Polynomial in
include hv in
/-- Existence of an absolute value with a prescribed norm at X. -/
theorem exists_rat_abs {r : ℝ} (hr : 0 < r) :
    ∃ w : AbsoluteValue (RatFunc k) ℝ, IsNonarchimedean w ∧
      (∀ a, w (RatFunc.C a) = v a) ∧ w RatFunc.X = r := by
  let := gaussNorm_isAbsoluteValue hv hr
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
  have hg : IsNonarchimedean g := isNonarchimedean_gaussNorm v hv hr.le
  refine ⟨fracAbs g hg (RatFunc k), nonarch_fracAbs g hg (RatFunc k), fun a ↦ ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, fracAbs_algebraMap]
    exact gaussNorm_C v r a
  · rw [← RatFunc.algebraMap_X, fracAbs_algebraMap]
    change gaussNorm v r X = r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial]
    simp

include hv in
/-- Existence of an algebraically closed overfield. -/
theorem exists_algClosed [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨w, hw, he, hx⟩ := exists_rat_abs v hv zero_lt_two
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed_of_nontrivial w hw
    ⟨RatFunc.X, one_lt_two.trans_eq hx.symm⟩
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, fun a ↦ (hj _).trans (he a)⟩

end OAI.NumberTheory.Transcendence.Gauss

namespace OAI.NumberTheory.Transcendence.Gauss

/-! Extension of nonarchimedean absolute values along arbitrary field
extensions. The arbitrary transcendence degree step is by Zorn. -/

variable {L : Type*} [Field L]

private theorem isGraph_range {K : Type*} [Field K] (j : K →+* L)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    IsGraph (Set.range fun x ↦ (j x, v x)) := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  rintro _ _ _ _ ⟨x, h⟩ ⟨y, h'⟩
  cases h; cases h'
  exact ⟨fun e ↦ congrArg v (j.injective e), v.nonneg x, by simp,
    ⟨-x, by simp⟩, ⟨x⁻¹, by simp⟩, ⟨x * y, by simp⟩, _, hv x y, x + y, by simp⟩

private theorem IsGraph.maximal {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ t, s ⊆ t ∧ Maximal IsGraph t := by
  refine zorn_subset_nonempty {t | IsGraph t} ?_ s h
  rintro C hC hch ⟨u, hu⟩
  change ∀ ⦃t⦄, t ∈ C → IsGraph t at hC
  refine ⟨⋃₀ C, ⟨⟨u, hu, (hC hu).zero⟩, ⟨u, hu, (hC hu).one⟩, ?_⟩,
    fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
  rintro x y a b ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
  obtain ⟨t, ht, hrt, hr't⟩ := hch.directedOn r hr r' hr'
  obtain ⟨he, hn, hz, hn', hi, hm, c, hc, hp⟩ := (hC ht).step (hrt hx) (hr't hy)
  exact ⟨he, hn, hz, ⟨t, ht, hn'⟩, ⟨t, ht, hi⟩, ⟨t, ht, hm⟩, c, hc, t, ht, hp⟩

private theorem IsGraph.range {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ (K : Subfield L) (v : AbsoluteValue K ℝ),
      IsNonarchimedean v ∧ s = Set.range (fun x : K ↦ ((x : L), v x)) := by
  let K : Subfield L := {
    carrier := {x | ∃ a, (x, a) ∈ s}
    zero_mem' := ⟨_, h.zero⟩
    one_mem' := ⟨_, h.one⟩
    mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, (h.step hx hy).mul⟩
    neg_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).neg⟩
    inv_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).inv⟩
    add_mem' := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨c, _, hc⟩ := (h.step hx hy).add
      exact ⟨c, hc⟩ }
  choose f hf using show ∀ x : K, ∃ a, ((x : L), a) ∈ s from fun x ↦ x.2
  have st (x y : K) := h.step (hf x) (hf y)
  have he (x : K) {a : ℝ} (ha : ((x : L), a) ∈ s) : f x = a :=
    (h.step (hf x) ha).unique rfl
  have hn (x : K) := (st x x).nonneg
  have hadd : IsNonarchimedean f := by
    intro x y
    obtain ⟨c, hc, hp⟩ := (st x y).add
    rwa [he (x + y) hp]
  let v : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' x y := he _ (st x y).mul
    nonneg' := hn
    eq_zero' x := by simpa using (st x x).zero
    add_le' x y := (hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y)) }
  refine ⟨K, v, hadd, Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
  rintro ⟨x, a⟩ ha
  exact ⟨⟨x, a, ha⟩, Prod.ext rfl (he _ ha)⟩

open Polynomial in
private theorem IsGraph.isAlgebraic (K : Subfield L) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hmax : Maximal IsGraph (Set.range fun x : K ↦ ((x : L), v x))) :
    Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra hx
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let j : RatFunc K →+* L := IsFractionRing.lift hinj
  have he (p : K[X]) : j (algebraMap _ _ p) = aeval x p :=
    IsFractionRing.lift_algebraMap hinj p
  have hs : Set.range (fun y : K ↦ ((y : L), v y)) ⊆
      Set.range (fun f ↦ (j f, gaussAbs v hv f)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨RatFunc.C y, ?_⟩
    dsimp only
    rw [gaussAbs_C, ← RatFunc.algebraMap_C, he, aeval_C]
    rfl
  obtain ⟨y, hy⟩ := hmax.2 (isGraph_range j _ (nonarch_gaussAbs v hv)) hs
    (Set.mem_range_self RatFunc.X)
  have hyx : (y : L) = j RatFunc.X := congrArg Prod.fst hy
  rw [← RatFunc.algebraMap_X, he, aeval_X] at hyx
  exact hx (hyx ▸ isAlgebraic_algebraMap y)

/-- Extend a nonarchimedean absolute value along an arbitrary field
extension (in characteristic zero). -/
theorem exists_abs_extension {R : Type*} [CommRing R] (i : R →+* L)
    (hi : Function.Injective i) (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    [CharZero L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (i a) = v a := by
  have : IsDomain R := hi.isDomain i
  let F := FractionRing R
  obtain ⟨s, hs, hmax⟩ := (isGraph_range (IsFractionRing.lift hi) _ (nonarch_fracAbs v hv F)).maximal
  obtain ⟨K, u, hu, rfl⟩ := hmax.1.range
  have := IsGraph.isAlgebraic K u hu hmax
  obtain ⟨Ω, _, _, _, _, j, hj⟩ := exists_algClosed u hu
  let := j.toAlgebra
  let J : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨pullAbs J.toRingHom, nonarch_pullAbs, fun a ↦ ?_⟩
  change ‖J (i a)‖ = v a
  obtain ⟨x, hx⟩ := hs (Set.mem_range_self (algebraMap R F a))
  dsimp only at hx
  rw [IsFractionRing.lift_algebraMap, fracAbs_algebraMap] at hx
  obtain ⟨hxa, huv⟩ := Prod.mk.inj hx
  rw [← show algebraMap K L x = i a from hxa, J.commutes]
  exact (hj x).trans huv

end OAI.NumberTheory.Transcendence.Gauss
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Gauss_Laurent
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded Laurent series and the Gauss norm

* `LaurentBounded`: a formal Laurent series (in particular, finite
  pole order) has coefficients of bounded size.
* `laurentNorm`: Gauss norm (sup). Multiplicative in the
  nonarchimedean case. We prove the lower bound by using the polynomial
  Gauss norm at radii increasing to 1.
* `IsLaurentGauss`: an embedding of the whole Laurent series field
  realizing this norm on all bounded series.
  `Gauss.exists_laurent`: existence, for ground field of characteristic
  zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open scoped LaurentSeries Polynomial PowerSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra
open HahnSeries

variable {k : Type u} [Field k]

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv

end Gauss

variable {Ω : Type*} [NormedField Ω]

theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩

theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]

theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp

theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)

namespace IsLaurentGauss

variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h

theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]

theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]

theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]

theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a

theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]

theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

end IsLaurentGauss

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_UltraDisk
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy estimates on ultrametric disks

For ordinary disks of radius R:

1. Prove a priori Taylor bounds by lifting the Taylor series of the completed
   Gauss field to the fiber field. Spectral estimates let us use the resulting
   bounds at the center as well as the Gauss fiber. This gives the bound
   `coeff * (R * ‖g‖²)^i ≤ sup`.
2. At this smaller radius the series have bounded coefficients. Hence we can
   use them to evaluate over the Laurent series Gauss point, and identify
   spectral norm with the supremum of weighted coefficients (for radii in
   the value group).
3. For regular sections of degree n, use spectral growth to absorb the tail,
   so just the first n+1 coefficients at each sheet suffice.
4. Match sheets over this disk by Taylor evaluation.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries

namespace UltraDisk

section

attribute [local instance] etale_poly
open scoped Polynomial

variable {F : Type} [Field F]

attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_C0
attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_zero
/-- Formal chain rule at a generic point. -/
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]

end

variable {g : ℕ} (hg : A.SplittingBudget g)

section Field

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)

include ht hb hk hy

theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp

include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x

end Field

variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)

open DiskEstimates

include hg hd

include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring

include hR

open scoped LaurentSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra

theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)

theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i

theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))

end UltraDisk

theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }

end OAI.NumberTheory.Transcendence.Curves.Cover
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_SpectralProof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates: complex disk and assembly

For the complex disk we use analytic continuation in the open disk of radius R.
A regular section with poles of order at most n at infinity has
degree-n growth by the spectral inequalities. On the quarter-disk,
the tail beyond n thus contributes at most 1/3 of the norm there.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Metric Filter PowerSeries
open scoped Topology

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd

private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dite_eq_left w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dite_eq_left hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dite_eq_left hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩

private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')

private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i

private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  · -- tail
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      all_goals try with_reducible_and_instances rfl
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

omit hR hd

theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds

end OAI.NumberTheory.Transcendence.Curves.Cover
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_WindowProof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Losses in window inequalities

All the comparisons in `Window` have loss of bounded mean when
the splitting degree budget g stays bounded;
as g varies the mean bound grows logarithmically
(and the archimedean losses remain bounded).
We can take loss zero at places separated from bad geometry
and of residue characteristic prime to g.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

open Arith Real

variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}

lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp

namespace Enough

variable (h : Enough L g c v E)
include h

theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg

theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))

theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))

theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))

theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))

open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]

variable {A : Cover L}

theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))

variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg

omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb

open PowerSeries

omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl

theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))

omit hs

theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg

end Enough

/-! ## Budget construction -/

lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)

theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())

theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))

end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open WindowProof Real

theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Proofs_CurvePeriodFoundations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Curve Period Foundations -/

section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Proofs_PolynomialApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial Approximation -/

section

theorem OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847_oai :
    OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.LoopCapture.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled_q847)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled_q847)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled_q847_oai
