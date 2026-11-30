-- Prove2me | solution 1 for GRHLean.AuxPair.descentsVanish_of_reflectionSum
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T02:49:33.030128+00:00
-- url     : https://prove2.me/submissions/f926b495-81e8-46f6-820f-62e4a362fc7d

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Order.SetNotation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Germ
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_ad.hex_03.Def_GRHLeanT315
import Definitions.hex_7f.hex_0f.Def_GRHLeanT330
import Definitions.hex_28.hex_79.Def_GRHLeanT332

section
-- module Solutions.GRHLean.Lib.Weil.Lift.Staircase
attribute [-instance] _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Data.omega_eq_one_of_not_isChosen _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mat_closurePart _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.normalisedTorus_zero _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Only one
direction is proved, namely that harmonic highest vectors, such as products of leading minors, have
matrix coefficients that extend holomorphically with an explicit weight. No decomposition theorem is
proved. Source: M. Kashiwara, M. Vergne, On the Segal–Shale–Weil representations and harmonic
polynomials, Invent. Math. 44 (1978) 1–48, III 6.3, 7.2; Davidson 1987, Prop. 2.2, Thm 2.9.

Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Holomorphic Fock vectors and kernels; automorphic functions of a level, basic API.
Dictionary between residue-matrix functions, moduli and named Weil data; finite Fourier expansion. A
rapidly decreasing function of a level times a theta kernel keeps both properties. Products of
minors are joint harmonic highest vectors for (U(p,q), U(n)), Kashiwara–Vergne. -/

open _root_.GRHLean.Ideal _root_.Ideal _root_.Int _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Modulus _root_.NumberField _root_.GRHLean.FockDualPair _root_.GRHLean.Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ}
  [Fintype n'] (s' : n' → _) {o : n → ℤ} {u : NumberField.InfinitePlace E → n → ℤ} {V : Space E n s}
  {γ e : InfinitePlace E → ℤ} {a : 𝓞 E} {F : G E s → ℂ} {ι : Type _} {_ : Fintype ι} {f c : ι → _}
  (o' : n → ℤ) (u' : NumberField.InfinitePlace E → n → ℤ) (F' : G E s → ℂ) (V' : Space E n s)
  (a' : 𝓞 E)

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  {w : ι → FinPlace E} (f : (∀ _, Matrix n' n _) → ℂ) [Fintype n] [Fintype n'] {x : n' × n → 𝔸f E}
  {y : n' × n → 𝔸f E} {𝔪 : Modulus E}

omit [IsCMField E] in
/-- If the entries of y and x differ by elements of absolute value less than 1 at each place w
i, then `residueDatum` w f takes the same value at y and at x. -/
lemma residueDatum_congr (h : ∀ i p, Valued.v ((y - x) p (w i)) < 1) : residueDatum w f y =
  residueDatum w f x := by
  dsimp [residueDatum, Matrix.map, vecToMat, residueOrZero]
  simp [← mem_LocInt, ← fun i p ↦ (add_mem_cancel_left (h i p).le : _ ↔ x p _ ∈ LocInt _)]
  congr! 7; exact residue_eq_iff_valuation_sub_lt_one.2 (h ..)

lemma liftFn_eq_residueDatum (hS : places 𝔪 = Set.range w) f :
  𝔪.liftFn ((f fun i ↦ .map · (modulusResidue _ (hS.ge ⟨i, rfl⟩))) ∘ @vecToMat n n' _) =
  residueDatum w f := by ext; simp_all [residueDatum, Modulus.liftFn, idem_mul_mem_Ô,
  @forall_comm ι, Matrix.map, vecToMat, reduceAt, ← residueOrZero_coe, RingHom.codRestrict]; congr

lemma exists_modulus_places_eq (hw : ∀ i j, star (w i) ≠ w j) : ∃ 𝔪, places 𝔪 = Set.range w ∧
  univ.inf (w · |>.1) ≤ 𝔪.ideal := have h (u : FinPlace E) := u.2.inf_le'.trans
                                     (u.2.prod_le.symm.trans (prod_places_le_iff (u := w)))
  ⟨⟨_, mt (isPrime_bot.inf_le'.1 ·.le) (by simp [(w _).3]), by grind⟩, Set.ext h, le_rfl⟩

end

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : (∀ _, Matrix n' n _) → ℂ) [Fintype n] [Fintype n'] {x y : n' × n → 𝔸f E} {𝔪 : Modulus E}
      [WeilData E] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')

omit [WeilData E] in
lemma isSchwartzBruhat_residueDatum (hw : ∀ i j, star (w i) ≠ w j) :
  IsSchwartzBruhat (Set.range w) (residueDatum w f) := (exists_modulus_places_eq hw).rec fun _ ⟨h,
  _⟩ ↦ h ▸ liftFn_eq_residueDatum h f ▸ isSchwartzBruhat_liftFn ..

attribute [local simp] Equiv.symm_apply_eq Fin.exists_iff sum_ite Injective ite_and pairSign

end GRHLean
end

section
-- module Solutions.GRHLean.New.SiegelWeil.AuxPairVanishing
attribute [-instance] _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_torsionBy _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.IsPullbackVia _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.toBesselH_mem _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Non-lifts sharing one Hecke root have zero theta periods (see
New.Rows.MemberOrthogonality).

This file: Vanishing descent for one level datum passes to all data, via reflection sums. -/

open _root_.Classical _root_.GRHLean.Finset _root_.Finset Fint _root_.GRHLean.Gf _root_.IsLocalRing _root_.GRHLean.Kf MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Space _root_.Valued

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n}

lemma AuxPair.exists_atPlace_eq {m} [Fintype m] g : g ∈ (supportedOn m O.places).map (.pi fun i ↦
  atPlace (O.placeAt i)) := Subgroup.pi_mem_of_mulSingle_mem g fun i ↦
  ⟨atSplit (O.apart.2 i i) (g i), by simp; grind [atPlace_atSplit_of_ne],
  Function.eq_update_iff.2 (by simp_all [atPlace_atSplit_of_ne, O.apart.1.ne, O.apart.2])⟩

attribute [local simp] prod_eq_zero_iff vecMulVec_apply MulChar.star_apply' AuxPair.resDetDatum
  AuxPair.auxLevelChar add_mul residueDatum inclMatrix mul_assoc starRingEnd_apply matToVec v_inv

lemma AuxPair.exists_annihilator_or_congr_inclMatrix {ι : r ↪ n} {w : FinPlace E} (x :
  Matrix n r (LocField w)) (h : HasLeftInv x) : ∃ l :
  Matrix n n _, l.map (LocInt w).subtype * x = 0 ∧ ((∀ c, residue _ ∘ l c ∘ ι = 0) → ∃ a : GL r
  (LocField w), ∀ i j, v ((x * a.1) i j - inclMatrix (LocInt w) ι i j) < 1) := by
  obtain ⟨b, -, h⟩ := (isValuationPair_valuationSubring (LocInt w)).exists_isPrimitiveMatrix_mul h
  obtain ⟨P, ⟨L, e⟩, rfl⟩ := by simpa [← mul_inv_eq_iff_eq_mul_of_invertible] using
    h.exists_map_subtype_eq
  use P * L - 1, (congr($Matrix.map_mul * _).trans (Matrix.mul_assoc ..)).symm.trans (by simp
    [e]), fun H ↦ (isUnit_of_mapMatrix _ (.of_mul_eq_one_right _ (ext
    (by simpa [mul_apply, funext_iff] using H <| ι ·)))).elim fun T e ↦ ⟨b * .map (algebraMap ..) T,
    by simpa [↓Matrix.mul_assoc, e, mul_apply] using!
    (residue_eq_iff_valuation_sub_lt_one.1 <| congrFun₂ (funext H) · ·)⟩

seal CStarMatrix in
/-- Let k ∈ K₀ have reductions τ_j with ι×ι block s_j and ι-columns (at M), ι-rows (at Q) zero
outside that block. On y of the pair's level and character, π(k)y is ∏_j ψ_j⁻¹(det s_j)
times `AuxPair.chosenGLRep` of (s_j)_{j∈M} applied to y. -/
lemma AuxPair.smul_chosenGLRep_eq {V} [AddCommGroup V] [Module ℂ V] {π :
  Representation ℂ _ V} y {k τ} (s : ∀ _, GL r _) (e : reduceFamily O.placeAt k = τ) (H : ∀ j,
  cond j.isLeft (τ j).1 (τ j).1ᵀ * inclMatrix _ O.incl = inclMatrix _ O.incl * cond
  j.isLeft (s j).1 (s j).1ᵀ) : (∏ j, (O.ψ _)⁻¹ (s j).1.det) • (O.chosenGLRep π (s <| .inl ·) y).1 =
  π k y := set_option backward.isDefEq.respectTransparency false in (smul_smul ..).trans (by
  let S := firstBlockHom _ O.incl (s <| .inl ·)
  have := by simpa [entrywise] using (H <| .inr ·)
  have T j : S (.inr j) = 1 := rfl
  simpa [*, MulChar.inv_apply_eq_inv', submatrix, MulChar.apply_eq_zero_iff] using! congr(π
    (liftResidue S) $(levelSpace_levelOf_apply y.2 ((liftResidue S)⁻¹ * k) ⟨S⁻¹ * τ,
    Sum.rec (by simpa [↓mem_stabilizer_col_iff, S, firstBlockHom, -inclMatrix,
    inv_mul_eq_iff_eq_mul_of_invertible] using (H <| .inl ·)) (by simp +contextual
    [mem_rangeParabolic_iff, *, eq_comm])⟩ (by simp [reduceFamily_liftResidue, e]))).symm)

lemma AuxPair.isAutomorphic_star_algFormCoeff u (y : O.FormV) :
  (stdSpace ..).IsAutomorphic (star (algFormCoeff 1 u y.1)) := (isAutomorphic_algFormCoeff y.1).conj

attribute [-simp] Sum.elim_inl Sum.elim_inr map_sub submatrix_id_mul

/-- Suppose ψ ≠ 1 at each place of Q, the reflection sums of all nonzero rows at M kill y, and
the conjugate u-coordinate of y has zero descent to W for all data P ⊗ Υ. Then its descents
vanish for all data vacuum off M, Q and conjugates. -/
lemma AuxPair.descentsVanish_of_reflectionSum_oai [WeilData E]
    {y} u (hQ : ∀ i, O.ψ (O.twistPlace i) ≠ 1)
    (hM : ∀ i (v : ∀ _, _), v i ≠ 0 → O.formAction.asAlgebraHom (piTensorElem fun i ↦
  reflectionSum (O.ψ _) (v i)) y = 0) (h0 : ∀ P, lift (pairThetaKer _ _ O.a 1).swap (integrated _
  (polyVector _ P) O.auxDatum.1) (star (algFormCoeff 1 u y.1)) = 0) : DescentsVanish O.W (stdSpace E
  n) O.a O.places.conjClosureᶜ (star (algFormCoeff 1 u y.1)) := fun f hf ↦ funext fun g ↦ by
  obtain ⟨hy, hS⟩ := isAutomorphic_star_algFormCoeff u y,
    (by clear * -; grind [O.apart.2] : O.places.IsConjDisjoint)
  let K := (pairThetaKer O.W (stdSpace _ n) O.a 1).swap
  refine (K.exists_clm_lift hy.mem_rapidFunctions).elim fun L hL ↦
    hL .. ▸ ext_integrated _ hf fun P q h ↦ ?_
  erw [_root_.smul_apply, map_smul, map_smul, (?_ : finVec q = _), ← projOn_vacElem,
    ← name_schrodingerAct_boxIndicator hS (y := q), ← hL, mul_eq_zero]
  swap; ext : 3 <;> simp +contextual [finVec, idem_apply, h]
  let D := ((K.liftBilin ∘ₗ (integrated _ P ∘L .apply ℂ _ (vacElem _)).1 ∘ₗ name _ O.places).compr₂
    (.proj g)).compl₂ (.codRestrict _ ((starLinearEquiv ℂ).1 ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
    (isAutomorphic_star_algFormCoeff u · |>.mem_rapidFunctions))
  refine .inr (IsSchwartzBruhat.mem_of_cosets (S := O.places) (D.flip y).ker fun _ _ ↦
    ⟨⊤, by simp, fun t z _ _ ↦ ?_⟩)
  let C z := D (cosetIndicator O.places t z)
  have lv (A B : ∀ j, Matrix n r (LocInt (O.placeAt j))) (s : ∀ j, GL r (ResField (O.placeAt j))) z
    q (X : ∀ j, let τ := (1 + A j * (B j)ᵀ).map (residue _); (s j).1 =
      (1 + (B j)ᵀ * A j).map (residue _) ∧ τ.submatrix O.incl O.incl = (s j).1 ∧
      ∀ b ∉ Set.range O.incl, ∀ a, cond j.isLeft τ τᵀ b (O.incl a) = 0) (H : ∀ j a b, t⁻¹.1 _ * (q
    (a, b) _ - ((1 + A j * (B j)ᵀ).map Subtype.val * (vecToMat z).map (evalAt (O.placeAt j))) a b) ∈
    LocInt _) : C q ((∏ j, (O.ψ _)⁻¹ (s j).1.det) • O.formAction (s <| .inl ·) y) = C z y := by
    obtain ⟨k, hk, e⟩ := exists_atPlace_eq fun j ↦
      .map (LocInt _).subtype (.mk'' _ ((det_one_add_mul_comm
      ..).substr ((isUnit_of_mapMatrix (residue _) ⟨_, (X j).1⟩).map detMonoidHom)))
    lift k to Kf E n using (mem_Kf_iff_of_supportedOn hk).2 fun _ ⟨j, h⟩ ↦ h ▸ ⟨_, congr($e.symm j)⟩
    refine .trans ?_ (mul_one g ▸ K.lift_equivariant hy _ k ..).symm
    erw [pairWeil_integrated_fin _ _ _ _ 1 k.1, pairWeil_name_of_mem hS (one_mem _) k.2]
    refine congr(lift _ (integrated _ _ (name _ _ $(funext fun x ↦ if_congr ?_ rfl rfl) $(by
      simp [↓pairWeil_eq_smul_of_projOn_eq ⊤]))) (star $((congrArg _
      (smul_chosenGLRep_eq y _ (funext (reduceAt_eq_of_atPlace congr($e ·))) fun j ↦
      (mul_inclMatrix ..).trans <| ((eq_inclMatrix_mul_iff _).2 (X j).2.2).trans ((X j).2.1 ▸ by
      cases j <;> rfl))).trans (funext (algFormCoeff_algFormRep u k)))) _)
    simpa [↓mulVec_smul, ↓mulVec_sub, ↓mulVec_add, ← smul_add] using ((mulVec_mem_integralBox
      (g := (G.onHom (s' := 1) ((g.1, 1), k)).2⁻¹) (by simp [mem_Kf_iff.1])).trans
      (add_mem_cancel_right (y := t⁻¹.1 • (x - q)) (x := t⁻¹.1 • (q - matToVec (k.1.1.1 * vecToMat
      z))) fun a ↦ idem_mul_mem_Ô.2 (Set.forall_mem_range.2 fun j ↦ congr(_ * (_ -
      $(Matrix.map_mul.trans congr(($e j).1 * _)) _ _) ∈ _).mpr (H ..)))).symm
  let d j a : LocInt (O.placeAt j) :=
    ite (j.isRight ∧ ∀ b, a ≠ O.incl b) ⟨_, (v_uniformizer _).trans_le (by tauto)⟩ 1
  choose! l hl a ha using fun j ↦ exists_annihilator_or_congr_inclMatrix (ι :=
    O.incl.trans .inl) ((diagonal (d j · |>.1) * (vecToMat z).map (evalAt (O.placeAt j))).fromRows
    (scalar r (t.1 _))) ⟨fromCols 0 (scalar r (t⁻¹.1 _)), by simp⟩
  set_option backward.isDefEq.respectTransparency false in
    let m c j := residue _ ∘ l j c ∘ .inl ∘ O.incl
    by_cases! N : ∀ j c, m c j = 0
    · obtain ⟨⟨A, hA', rfl⟩, _⟩ := exists_atPlace_eq a,
        isSchwartzBruhat_residueDatum O.resDetDatum O.apart.2
      let Ψ x := residueDatum _ O.resDetDatum ((G.onHom (s' := 1) ((g.1, A), 1)).2⁻¹.1.1 *ᵥ x)
      have H q (hq : Ψ q ≠ 0) : Ψ q * C q y = C (matToVec (inclMatrix _ O.incl * A⁻¹.1.1)) y := by
        obtain ⟨hx, m, p⟩ := by simpa [Ψ, -Sum.forall] using hq
        let Z i : Matrix n r (LocInt _) := (⟨_, hx i · ·⟩)
        refine .trans (by simp [*, Ψ, ← Pi.one_def]) (lv (Z · - inclMatrix _ O.incl) (fun _ ↦
          inclMatrix _ O.incl)
          (Sum.rec 1 (.mk'' _ <| MulChar.apply_ne_zero_iff.1 <| p ·)) _ q ?_ fun j a b ↦ ?_)
        · rintro (j | j) <;> simp +contextual [entrywise, ↓m, @eq_comm n, show _ = (vecToMat q *
            A.1.1).map (residueOrZero ∘ evalAt _) _ _ from (residueOrZero_coe (Z ..)).symm]
        rw [vecToMat_matToVec, Matrix.map_mul, map_inclMatrix, ← Matrix.mul_assoc, mul_inclMatrix,
          submatrix_map, show submatrix _ _ _ = Z j by simp [entrywise]]
        erw [← Matrix.map_mul (f := evalAt _)]; simp [vecToMat]
      have h i a := by simpa [atPlace, ← Matrix.map_mul] using ha i (N i) (.inl a)
      have I i a b : (vecToMat z * A.1.1) a b _ ∈ LocInt _ := if c : d i a = 1 then by
        simpa [c] using! v.map_add_le (h i a b).le (inclMatrix (LocInt _) O.incl a b).2 else by
        simpa [d, (ite_ne_right_iff.1 c).1] using! v_uniformizer_inv_mul_le_one_iff.2 (h i a b)
      have J i a b (c : d i a = 1) := (residueOrZero_coe ⟨_, I ..⟩).trans
        (residue_eq_iff_valuation_sub_lt_one.2 (by simpa [c] using h i a b))
      have hz : Ψ z ≠ 0 := by simp [Ψ, ← ext_iff, *, d, submatrix, ← diagonal.eq_1]
      obtain ⟨F, hF, h⟩ := IsSchwartzBruhat.eq_sum_cosetIndicator (S := O.places) (Ψ :=
        Ψ) t fun x _ z h ↦ residueDatum_congr _ fun i p ↦ by simpa [↓← mulVec_sub, mul_apply,
        ← evalAt_apply] using (v.map_sum_lt one_ne_zero fun c ↦ by simpa [field] using!
        (mul_lt_of_le_one_of_lt (idem_mul_mem_Ô.1 (h _) _ ⟨i, rfl⟩) (ha i (N i) (.inr c) _)))
      have e := congrFun (h0 P) (g * A)
      erw [lift_mul_right, hL, pairWeil_integrated_fin (k := A), auxDatum, Subtype.coe_mk,
        liftFn_eq_residueDatum places_levelModulus, places_levelModulus, pairWeil_name_on hS hA'
        (by simp), map_smul, map_smul, ← hL, (congr(D.flip y $(.trans (by simp [Ψ]) h)) : lift
        .. = _), map_sum, sum_eq_card_nsmul fun q ↦ (map_smul ..).trans ∘ H q ∘ hF q, ← H z hz] at e
      exact (by simpa [hz] using e :).resolve_left (hz <| h ▸ · ▸ by simp)
    have H c s (h : ∀ j, ∃ x, (s j).1 = 1 + vecMulVec x (m c j)) := (skolem.1
      (residue_surjective.comp_left.exists.1 <| h ·)).elim fun x hx ↦ lv (fun _ ↦ inclMatrix _
      O.incl) (fun j ↦ vecMulVec (l j c ∘ .inl * d j) (x j)) s z z (by simp +contextual [entrywise,
      hx, m, d, ← residueOrZero_coe ⟨(uniformizer _).1, _⟩, @eq_comm n]) fun j a b ↦ by
      simp [mul_vecMulVec, mul_apply, ← mul_sum, vecToMat, apply_ite, by
        simpa [mul_apply, add_eq_zero_iff_eq_neg, diagonal, vecToMat] using congrFun₂ (hl j) c b]
      simpa [mul_comm (t.1 _)⁻¹] using ((_ *ᵥ x j) a * l j c (.inr b)).2
    obtain ⟨i | i, c, hv⟩ := N
    · exact (smul_eq_zero_iff_right (card_ne_zero.2 ⟨1, by simp⟩)).1 ((sum_eq_card_nsmul fun s h ↦
        .trans (by simp; tauto) (H c (Sum.rec s 1) (Sum.rec (mem_filter.1 h).2
        (by simp)))).symm.trans
        (by simpa [reflectionSum, asAlgebraHom_eq_sum, ↓prod_ite_zero, sum_ite] using
        congr(C z $(hM i (m c <| .inl ·) hv)) :))
    obtain ⟨⟨t, ht⟩, b, hb⟩ := (O.ψ (O.placeAt (.inr i))).ne_one_iff.1 (hQ i), Function.ne_iff.1 hv
    have e : (1 + vecMulVec (Pi.single b ((t.1 - 1) / m c _ b)) (m c (.inr i))).det = t := by
      simp [vecMulVec_eq Unit, det_one_add_mul_comm, mul_div_cancel₀ _ hb]
    refine eq_zero_of_mul_eq_self_left ht (.trans ?_ (H c (Pi.mulSingle _ (.mk'' _ (e ▸ t.isUnit)))
      fun j ↦ (eq_or_ne j (.inr i)).elim (· ▸ ⟨_, by simp; rfl⟩) (by simp [·])))
    simp +contextual [prod_eq_single i, e, ← Pi.one_def, C]

end GRHLean
end

theorem solution : type_of% @GRHLean.AuxPair.descentsVanish_of_reflectionSum_oai := @GRHLean.AuxPair.descentsVanish_of_reflectionSum_oai
