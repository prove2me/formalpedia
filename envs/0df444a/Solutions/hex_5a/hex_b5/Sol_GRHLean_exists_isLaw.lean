-- Prove2me | solution 1 for GRHLean.exists_isLaw
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T05:38:57.232241+00:00
-- url     : https://prove2.me/submissions/8a5be87f-2f1c-49e3-9ec8-92e38c9a9008

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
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
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Monad
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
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
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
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
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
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
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_4c.hex_cf.Def_GRHLeanT302
import Theorems.hex_48.hex_b3.Thm_GRHLean_IsTameGeneratorFor_exists_apply_eq_nsmul
import Theorems.hex_ae.hex_40.Thm_GRHLean_SplitPlaces_card_trivialised_of_isHigmanProjective
import Theorems.hex_37.hex_09.Thm_GRHLean_eq_zero_of_mem_evenClasses
import Theorems.hex_cf.hex_6d.Thm_GRHLean_exists_primitive_relation
import Theorems.hex_88.hex_88.Thm_GRHLean_selmerZ1_card_mul_pow_le
import Theorems.hex_30.hex_35.Thm_GRHLean_selmerZ1_exists_split_primes_relations

section
-- module Solutions.GRHLean.Lib.Adelic.Cartan.ProjectiveModules
attribute [-instance] _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Finiteness of the cokernel of the Cartan map, and Higman's criterion. It is stated
here for rational multiplicative functions on finite modules killed by a prime on which one element,
central modulo the level, fixes no nonzero vector, and projective is read as Higman's property. The
proof uses functions on two parallel affine hyperplanes, with no Brauer characters or Artin
induction. Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the
route by induction from cyclic subgroups in the local Euler characteristic formula, Milne,
Arithmetic Duality Theorems, I 2.10-2.12.

This file: Multiplicative function trivial on projective modules is trivial; Higman criterion,
dévissage. -/

namespace DiscreteModule

open _root_.MulAction _root_.Equiv _root_.QuotientGroup _root_.GRHLean.Finset _root_.Finset _root_.Equiv.Finset _root_.Finite _root_.Submonoid _root_.Function _root_.commutatorElement _root_.GRHLean.Subgroup _root_.Subgroup
  _root_.Module.End _root_.Fintype Fint
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (l n : ℕ) [F : Fact l.Prime]
  (U : OpenNormalSubgroup G) (Q : Subgroup G) [i : Finite (G ⧸ Q)] (z : G) (m j : ℕ) (A :
  DiscreteModule R G)

attribute [local simp] mul_smul QuotientGroup.eq compHom_smul_def TrivialOn

variable {l n U Q i z m j A} (φ : ∀ A : DiscreteModule R G,
  FiniteKilledFixedInj l U.1.1 z 1 A → ℚ≥0)

/-- If A is finite, killed by n and fixed by Q, and the index of Q is prime to n, then A has
Higman's property `DiscreteModule.IsHigmanProjective` for Q. -/
lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime (c : A.FiniteKilledFixedInj n Q z m) (h :
  n.Coprime Q.index) : A.IsHigmanProjective Q := have ⟨_, b, e⟩ := h.isCoprime
  ⟨b • .id _, (by simpa [add_smul, c.2, mul_comm b, index] using congr($e • ·))⟩

end DiscreteModule

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GreenbergWiles.SelmerBasic
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsSchwartzBruhat.comp_add _root_.GRHLean.IsSchwartzBruhat.comp_mulVec _root_.GRHLean.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLevelLevelOf _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSchwartzBruhatCosetIndicator _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.isSchwartzBruhat_boxIndicator _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsPullbackVia _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.idem_univ _root_.GRHLean.Space.projOn_integrated _root_.GRHLean.Space.projOn_vacElem _root_.GRHLean.Space.projOn_ϱ _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.cmConj_algebraMap _root_.GRHLean.cmConj_cmConj _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.conjGal_conjGal _root_.GRHLean.conjGal_mem_inertiaGroup_iff _root_.GRHLean.conjPlace_conjPlace _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.detOn_apply _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.entryMask _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isBiInvariant_basicDoubleCoset _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.residueOrZero_eq_zero _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Selmer cocycle groups, their finiteness, S-units, split primes, tame generators,
places. -/

noncomputable section


variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] (m N : ℕ) [NeZero m] [MulAction G X] (I :
  Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K} {B :
  ClosurePlace} (U : OpenNormalSubgroup G)
open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-- A continuous 1-cocycle that vanishes on the inertia group and at a Frobenius element of a
place B above the prime v vanishes on the decomposition group of B. -/
lemma DiscreteModule.Z1.eq_zero_on_decompGroup {φ} (h : IsPlaceOver B v) (f : IsFrob B v.q φ) :
  (∀ g ∈ inertiaGroup G B, x.1 g = 0) → x.1 φ = 0 → ∀ g ∈ decompGroup G B, x.1 g = 0 :=
  h.decompGroup_le f (U := cocycleKer M.ρ x.2.2) (x.2.1.1 {0} (by simp))

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.Conjugation
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.FrobGal.galAct _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.IsSchwartzBruhat.comp_add _root_.GRHLean.IsSchwartzBruhat.comp_mulVec _root_.GRHLean.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHLean.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instNeZeroNatE _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instOverGpSubtypeGMemSubgroupΓ' _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instAlgebraWittFqWittCFlat _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHLean.Lift.instLinearOrderIdealOb _root_.GRHLean.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.actAmax _root_.GRHLean.actBPlus _root_.GRHLean.actBcris _root_.GRHLean.actBdR _root_.GRHLean.actBdRPlus _root_.GRHLean.actOFlat _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.fintypeLinearHom _root_.GRHLean.flat_padicInt_of_algebra_padic _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraAinfWittCFlat _root_.GRHLean.instAlgebraBcrisBdR _root_.GRHLean.instAlgebraBcrisOfBPlus _root_.GRHLean.instAlgebraBdROfBdRPlus _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicAlgClBdRPlus _root_.GRHLean.instAlgebraPadicBPlus _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPadicIntWittVector_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraWittVector_solutions _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instAwayBPlusCastAinfMuBcris _root_.GRHLean.instCharPResidueFieldOFlat _root_.GRHLean.instCharZeroAmax _root_.GRHLean.instCharZeroBdR _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeSortGroupOverGpType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFaithfulSMulAinfBPlus _root_.GRHLean.instFaithfulSMulAinfWittCFlat _root_.GRHLean.instFaithfulSMulBcrisBdR _root_.GRHLean.instFaithfulSMulBdRPlusOfBPlus _root_.GRHLean.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHLean.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHLean.instIsAlgClosedCFlat _root_.GRHLean.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsDiscreteValuationRingBdRPlus _root_.GRHLean.instIsDomainAmax _root_.GRHLean.instIsDomainBPlus _root_.GRHLean.instIsDomainBcris _root_.GRHLean.instIsDomainBdRPlus _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLevelLevelOf _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerBcrisBdR _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHLean.instIsScalarTowerPadicIntPadicBPlus _root_.GRHLean.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSchwartzBruhatCosetIndicator _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionPlaceAboveS _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionCFlat _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHLean.instSMulCommClassPadicIntWittVector_solutions _root_.GRHLean.instSMulDistribClassAinfWittCFlat _root_.GRHLean.instSMulDistribClassFrobGalAinfAmax _root_.GRHLean.instSMulDistribClassFrobGalAinfBPlus _root_.GRHLean.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHLean.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHLean.instSMulDistribClassGpBcrisBdR _root_.GRHLean.instSMulDistribClassGpBdR _root_.GRHLean.instSMulDistribClassGpBdRPlus _root_.GRHLean.instSMulDistribClassGpOfFrobGal _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isLocalizationAway_p_bPlus _root_.GRHLean.isProper_pi _root_.GRHLean.isSchwartzBruhat_boxIndicator _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Complex conjugation on Galois group, places, Frobenius, inertia; anticyclotomic
characters locally. -/


variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

variable {g}

omit [NumberField.IsCMField E] in
lemma cycChar_eq_one_of_mem_inertiaAbove : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ →
  cycChar Ω ℓ g = 1 := by grind [inertiaAbove, cycChar_of_mem_inertiaGroup,
  IsPlaceOver.valuation_natCast_eq_one_iff, placesDividing]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.ProcyclicImage
attribute [-instance] _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDirectedOrderCoeffRing _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Compact subgroups of l-adic units (1 mod 4) are procyclic. -/

open _root_.PadicInt _root_.Filter _root_.GRHLean.Subgroup _root_.Subgroup _root_.ZMod _root_.Nat _root_.Filter.Nat _root_.Units

/-- A continuous κ from a compact group to ℤ_ℓ^×, with values ≡ 1 mod 4 if ℓ = 2, has procyclic
image: for some γ, every open subgroup containing γ and ker κ is the whole group. -/
lemma exists_procyclic_generator {ℓ Γ} [Fact (Prime ℓ)] [Group Γ] [TopologicalSpace Γ] [CompactSpace
  Γ] [ContinuousMul Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ) (h₂ : ∀ g, 4 ∣ (κ g).1 - 1) :
  ∃ γ, ∀ S ≥ κ.ker, S.IsOpen → γ ∈ S → ∀ g, g ∈ S := by
  obtain ⟨μ, C, c, E⟩ : ∃ μ, (∀ k, IsCyclic ((Units.map (toZModPow (k + 2)).1).comp μ).range) ∧
      Continuous μ ∧ μ.ker ≤ κ.ker := by
    obtain h | rfl := (em' _).imp (isCyclic_units_of_prime_pow ℓ Fact.out) id
    use κ, inferInstance
    use κ ^ 2, fun k ↦ isCyclic_of_le (H' := zpowers (unitOfCoprime 5 (by bound))) (by
      simpa [LE.le] using fun _ ↦ sq_mem_of_index_two (Nat.mul_left_cancel card_pos ((card_mul_index
        _).trans (by norm_num [↓card_zpowers, ← orderOf_units, orderOf_five, ↓totient_prime_pow,
        pow_succ]))) _), hκ.pow 2, fun g h ↦ val_eq_one.1 (by
      grind [@pow_p_dvd_int_iff 2 _ 2 (-2), sq_eq_one_iff.1 congr($h.1)])
  choose γ _ h using (Set.exists_subtype_range_iff.1 <| C · |>.exists_monoid_generator)
  exact (isCompact_univ (by simp : atTop.map γ ≤ _)).imp fun δ d S s o a g ↦ comap_map_eq_self
    (E.trans s) ▸ (c.isClosedMap _ (S.isClosed_of_isOpen o)).mem_of_frequently_of_tendsto (.mono
    (d.2.frequently (o.mem_nhds a)) fun k ↦ (⟨_, pow_mem · _, rfl⟩))
    (isOpenEmbedding_val.tendsto_nhds_iff.2 (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k ↦
    (norm_le_pow_iff_mem_span_pow _ (k + 2)).2 (by simpa [← ker_toZModPow] using! congr($(h k ⟨_, g,
    rfl⟩).1.1))) (by simp [↓← norm_p_pow, -norm_p, tendsto_add_atTop_iff_nat]))))

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GaloisCohomology.TameCocycles
attribute [-instance] _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
result; see Lib.ClassField.LocalDuality.CrystallineDuality).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Tame cocycles are determined by a tame generator and Frobenius; local length bound. -/


open _root_.Equiv.Perm _root_.GRHLean.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.MulAction _root_.GRHLean.LinearMap _root_.LinearMap
variable {ℓ E O n} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] {ρ : Gal(Ω/E) →*
  Matrix n n O} {L} {A : ClosurePlace} {B} [AddCommGroup B] [Module O B] {M} (hB : ∀ b : B,
  ℓ ^ M • b = 0) {P : FinPlace E} (hA : IsPlaceOver A P) {c : _ → n → B} (hc : ∀ g h, c (g * h) =
  c g + ρ g • c h) {m} (hm : ∀ i ∈ inertiaGroup _ A, ρ (i ^ m) = 1) (ho : ∀ᶠ g in nhds 1, g ∈
  inertiaGroup _ A → ρ g = 1) (γ : inertiaGroup Gal(Ω/E) A) (hq : A.valuation (m * ℓ ^ M : ℕ) = 1)

attribute [local simp] Equiv.ext_iff Units.smul_def coe_pow

include hc in
lemma cocycle_apply_inv g :
  c g⁻¹ = -(ρ g⁻¹ • c g) := by simpa [eq_neg_iff_add_eq_zero, ← hc] using hc 1 1

end GRHLean
end

section
-- module Solutions.GRHLean.New.Selmer.Corepresentable
attribute [-instance] _root_.GRHLean.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.FrobGal.galAct _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instNeZeroNatE _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instOverGpSubtypeGMemSubgroupΓ' _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instAlgebraWittFqWittCFlat _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHLean.Lift.instLinearOrderIdealOb _root_.GRHLean.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.actAmax _root_.GRHLean.actBPlus _root_.GRHLean.actBcris _root_.GRHLean.actBdR _root_.GRHLean.actBdRPlus _root_.GRHLean.actOFlat _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.fintypeLinearHom _root_.GRHLean.flat_padicInt_of_algebra_padic _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraAinfWittCFlat _root_.GRHLean.instAlgebraBcrisBdR _root_.GRHLean.instAlgebraBcrisOfBPlus _root_.GRHLean.instAlgebraBdROfBdRPlus _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicAlgClBdRPlus _root_.GRHLean.instAlgebraPadicBPlus _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPadicIntWittVector_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraWittVector_solutions _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instAwayBPlusCastAinfMuBcris _root_.GRHLean.instCharPResidueFieldOFlat _root_.GRHLean.instCharZeroAmax _root_.GRHLean.instCharZeroBdR _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeSortGroupOverGpType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFaithfulSMulAinfBPlus _root_.GRHLean.instFaithfulSMulAinfWittCFlat _root_.GRHLean.instFaithfulSMulBcrisBdR _root_.GRHLean.instFaithfulSMulBdRPlusOfBPlus _root_.GRHLean.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHLean.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHLean.instIsAlgClosedCFlat _root_.GRHLean.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsDiscreteValuationRingBdRPlus _root_.GRHLean.instIsDomainAmax _root_.GRHLean.instIsDomainBPlus _root_.GRHLean.instIsDomainBcris _root_.GRHLean.instIsDomainBdRPlus _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerBcrisBdR _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHLean.instIsScalarTowerPadicIntPadicBPlus _root_.GRHLean.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulSemiringActionCFlat _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivialInfinitePlaceOfStablyUnram _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHLean.instSMulCommClassPadicIntWittVector_solutions _root_.GRHLean.instSMulDistribClassAinfWittCFlat _root_.GRHLean.instSMulDistribClassFrobGalAinfAmax _root_.GRHLean.instSMulDistribClassFrobGalAinfBPlus _root_.GRHLean.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHLean.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHLean.instSMulDistribClassGpBcrisBdR _root_.GRHLean.instSMulDistribClassGpBdR _root_.GRHLean.instSMulDistribClassGpBdRPlus _root_.GRHLean.instSMulDistribClassGpOfFrobGal _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isLocalizationAway_p_bPlus _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.BPlus.isUnit_p _root_.GRHLean.BPlus.iterate_frobEnd_algebraMap _root_.GRHLean.BdR.smul_algebraMap_qpBar _root_.GRHLean.BdRPlus.isUnit_iff _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CoeffRing.normLength_natCast_mul _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHLean.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHLean.Lift.Chart.seriesEquiv_symm_z _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.coord₀_one _root_.GRHLean.Lift.KummerChart.frobE_ne_zero _root_.GRHLean.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHLean.Lift.card_flatFq _root_.GRHLean.Lift.iterate_frobEnd_teichmuller _root_.GRHLean.Lift.phiInvToBdR_eq_zero_iff _root_.GRHLean.Lift.tau_ne_zero _root_.GRHLean.Lift.thetaPhiInv_smul _root_.GRHLean.Lift.thetaPhiInv_succ _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_mem_hodgeFil_zero _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.card_algHom_eq_finrank _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coefEnd_tmul _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.ellVal_ell _root_.GRHLean.ellVal_pow _root_.GRHLean.entryMask _root_.GRHLean.epsPow_one _root_.GRHLean.evalZero_comp _root_.GRHLean.frobEnd_algebraMap _root_.GRHLean.frobEnd_tau _root_.GRHLean.frobEnd_teichmuller _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.not_p_dvd_xi _root_.GRHLean.p_mul_X _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.smul_frobEnd _root_.GRHLean.sphereDensity _root_.GRHLean.star_normNegOne_mul_self _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.thetaAmax_algebraMap _root_.GRHLean.thetaBPlus_ainf _root_.GRHLean.thetaBPlus_algebraMap_Amax _root_.GRHLean.thetaBdR_ainf _root_.GRHLean.thetaBdR_algebraMap_BPlus _root_.GRHLean.thetaBdR_algebraMap_qpBar _root_.GRHLean.thetaBdR_smul _root_.GRHLean.theta_iterate_frobEnd_mu _root_.GRHLean.theta_smul _root_.GRHLean.theta_tau_ne_zero _root_.GRHLean.theta_teichmuller _root_.GRHLean.theta_xi _root_.GRHLean.twoPowDiagConj _root_.GRHLean.untilt_epsTilt
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols,
Herbrand quotient. Source: J.-P. Serre, Galois Cohomology (1997); Neukirch–Schmidt–Wingberg,
Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI; Atiyah–Wall, Cohomology of groups, in
Cassels–Fröhlich (1967), IV §8. Form here: Explicit continuous cocycles only; Shapiro's lemma only
as injectivity; corestriction is summation on functions on a coset space; Tate's lemma on the
Herbrand quotient is an index formula for a group of prime order.

Set-up for this proof: Ribet's method with congruent blocks and tied auxiliary primes. Ribet's
method in any rank, with congruent blocks and tied primes, gives a Hecke element, polynomial in the
tie parameters, that kills a determinant vanishing on lifts modulo the ties. On lifts it has no term
below the product of all parameters, whose coefficient has valuation bounded without the even
classes. Literature: Fitting-ideal forms of Ribet's method are known for distinct blocks in any rank
and congruent characters in rank 2. Related work: Dasgupta–Kakde–Silliman–Wang, The residually
indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois
representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal,
2001.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

This file: New primes with anticyclotomic characters, auxiliary sets, families of interpolated
L-values. Anticyclotomic character of order ℓ^N ramified at one new prime with prescribed Frobenius.
Even classes, new places with tame generators, triangular system of primes. Balanced
representations, pencils of tied primes, ties, twists at a point. Selmer groups are finitely
presented: cocycles unramified off S read at finitely many points. -/

open _root_.Fintype _root_.IsDiscreteValuationRing _root_.Module _root_.Multiplicative _root_.NonarchimedeanGroup _root_.GRHLean.QZ _root_.QuotientGroup _root_.GRHLean.Set _root_.Set
  _root_.GRHLean.Subgroup _root_.Subgroup _root_.Submodule _root_.Matrix.Module

variable (E) [Field E] [UnramCMField E] {E'} [Field E'] [UnramCMField E'] (S I' :
  Finset (FinPlace E')) {q ℓ : ℕ}

variable {E : Type} [Field E] [UnramCMField E]

variable {E₁ : Type} [Field E₁] [UnramCMField E₁] {ℓ' : ℕ} [ThePrime ℓ] {E Λ J : Type} [Field E]
  [UnramCMField E] [CommRing Λ] {e'} (ν) (w' : J → FinPlace E) (τ φ :
  J → Gal(Ω/E)) (a' : Gal(Ω/E)) (S Q : Finset (FinPlace E))

lemma four_dvd_cycChar_sub_one (a : Gal(Ω/E₁)) : 2 ^ 2 ∣ (cycChar Ω ℓ a).1 - 1 := by
  obtain rfl | n := ‹ThePrime ℓ›.out.eq_two_or_odd'; exacts [(pow_dvd_cycChar_sub_iff 2).2
    (cycCharMod_eq_of_dvd (by lia) (cycCharMod_eq_of_isPrimitiveRoot
    (StablyUnram.exists_primitive_root.choose_spec.map_of_injective (algebraMap E₁ _).injective) (by
    simp))), ((PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simpa))).pow 2).dvd]

attribute [local simp] Quotient.forall funext_iff mul_assoc

end GRHLean
end

section
-- module Solutions.GRHLean.New.Selmer.ReciprocityLaw
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSchwartzBruhat.comp_add _root_.GRHLean.IsSchwartzBruhat.comp_mulVec _root_.GRHLean.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousSMulGForall𝔸 _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSchwartzBruhatCosetIndicator _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.isSchwartzBruhat_boxIndicator _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsPullbackVia _root_.GRHLean.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.coord₀_one _root_.GRHLean.Lift.phiInvToBdR_eq_zero_iff _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.Space.idem_univ _root_.GRHLean.Space.projOn_integrated _root_.GRHLean.Space.projOn_vacElem _root_.GRHLean.Space.projOn_ϱ _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.detOn_apply _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.entryMask _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.evalZero_comp _root_.GRHLean.expU_zero _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Triangular Taylor–Wiles primes controlling the even classes (see
New.Selmer.TrianglePrimes).

This file: A value of an even class vanishes if all its cyclic images vanish. Odd Kummer-type maps
with reciprocity law against even classes, primitive, with prescribed zeros. -/

open _root_.Classical _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.NumberField _root_.GRHLean.selmerZ1 _root_.GRHLean.Subgroup _root_.Subgroup _root_.NumberField.IsCMField
variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [UnramCMField E] (r : ℕ) (w : FinPlace E)

lemma primeBelowPlus_star : primeBelowPlus (star w) = primeBelowPlus w := by
  ext x; exact congr($(Subtype.ext (mem_maximalRealSubfield_iff_star_eq.1 x.1.2)) ∈ w.1)

/-- Let E be stably unramified with ≥ 4 infinite places, r ≥ 1. Given Frobenii x_i fixing μ_{ℓ^r},
at degree-one places off ℓ over distinct primes of E⁺, and at most as many y_i, some function z with
`IsLaw` kills all y_i and takes a unit value on an element fixing μ_{ℓ^r}. -/
lemma exists_isLaw_oai {r} e (hr : 0 < r) (hf : 4 ≤ Fintype.card (InfinitePlace E)) {I k}
  [Fintype I] (hI : k ≤ Fintype.card I) {x : I → FrobeniusDatum E} (hx : ∀ i, IsSplitPlace r (x i))
    (i : Injective (primeBelowPlus <| x · |>.w)) (y : Fin k → _) : ∃ z T, IsLaw r e (.range
  (x · |>.frob)) T z ∧ (∀ i, z (y i) = 0) ∧ ∃ g, IsUnit (z g) ∧ cycCharMod Ω (ℓ ^ r) g = 1 := by
  let K := maximalRealSubfield E
  let res : Gal(Ω/E) →* _ := AlgEquiv.restrictScalarsHom (maximalRealSubfield E)
  let c₀ : Gal(Ω/maximalRealSubfield E) := {cmConj with commutes' x :=
    (mem_maximalRealSubfield_iff_star_eq.1 x.2 ▸ cmConj_algebraMap x.1 :)}
  obtain ⟨⟨⟨⟨ce, ij⟩, _⟩, -, ix⟩, cs : IsComplexConj c₀, -, op⟩ := (@is_quadratic E _ _ _).2 ▸
    isClosedEmbedding_galois_restrict res, isComplexConj_cmConj,
    isOpenEmbedding_galois_restrict res (by tauto)
  have N c (h : IsComplexConj c) :
    c ∉ res.range | ⟨s, e⟩ => (e ▸ h).false_of_isTotallyComplex (c := s)
  choose p o using fun σ ↦ show ite (σ ∈ res.range) σ (σ * c₀) ∈ res.range by
    split <;> simp [mul_mem_iff_of_index_two, *]
  obtain ⟨cp, _, p1⟩ := ce.continuous_iff.2 ((continuous_congr o).2 (continuous_id.if
    (op.frontier_eq ▸ by simp) (by fun_prop))), normal_of_index_eq_two ix,
    (ij <| (o _).trans <| ite_eq_left ⟨·, rfl⟩)
  have μ g h : p (g * h) = p g * p h ∨ p (g * h) = p g * conjGal (p h) := by
    simp only [← ij.eq_iff, map_mul, mul_mem_iff_of_index_two, *,
      show res (conjGal (p h)) = c₀ * res _ * c₀ from rfl]; grind [cs.mul_self]
  have u W g : g ∈ inertiaAbove W → p g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := fun ⟨v, a, A, hA,
    h⟩ ↦ by
    obtain ⟨⟨w, hw, rfl⟩, e⟩ := hA.exists_above (L := E), o g; split at e; exact ⟨w, a, A, hw,
      (e ▸ h :)⟩
    cases StablyUnram.exists_isUnit_sub_star.elim fun y u ↦ w.1.notMem_of_isUnit u ((hw _).1 (by
      simpa [← (by simpa [res, c₀] using congr($e (algebraMap E Ω y)) :)] using
        h.2 _ (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (star y)⟩)))
  let κ := MonoidHom.mk' (cycChar Ω ℓ ∘ p) (by cases μ · · <;> simp [*])
  have hu g h : κ g = 1 :=
    cycChar_eq_one_of_mem_inertiaAbove (by simpa using! u (placesDividing _ ℓ)ᶜ g h)
  let ρ := (Units.map (PadicInt.toZModPow r).1).comp κ
  let V := OpenNormalSubgroup.mk ⟨res.range ⊓ (cycCharMod Ω (ℓ ^ r)).ker,
    op.inter isOpen_ker_cycCharMod.1⟩
  have U s (h : cycCharMod Ω (ℓ ^ r) s = 1) : res s⁻¹ ∈ V := ⟨⟨_, rfl⟩, by simpa⟩
  have v : V ≤ ρ.ker | _, ⟨⟨s, rfl⟩, h⟩ => by simpa [ρ, κ, *, cycCharMod_prime_pow_eq] using! h
  have D (x : FrobeniusDatum E) : IsFrob x.valRing (primeBelowPlus x.w).q (res x.frob⁻¹) :=
    ((x.prime_q.pow_eq_iff.1 ((primeBelowPlus x.w).1.absNorm_pow_inertiaDeg _)).1 ▸ x.isFrob :)
  obtain ⟨⟨S, hS⟩, hm, l, w⟩ := (placesDividing _ ℓ ∪ .range (primeBelowPlus <| x
    · |>.w)).toFinite.exists_finset, dvd_pow_self ℓ hr.ne', @NeZero.one_le ℓ _, isOpen_mono v V.1.2
  choose P hP η Φ using fun u : FinPlace _ ↦ show ∃ A, IsPlaceOver A u ∧ (u ∈ S → u ∉ placesDividing
    _ ℓ → ∃ i, IsFrob A u.q (res (x i).frob⁻¹)) from if h : ∃ i, primeBelowPlus (x i).w =
    u then h.rec fun i e ↦ e ▸ ⟨_, (x i).isPlaceOver.isPlaceOver_below, by tauto⟩ else ⟨_,
    u.isPlaceOver_placeOver, by simp +contextual [*]⟩
  let M := DiscreteModule.of (charRep (ZMod (ℓ ^ r)) (ρ ^ e)⁻¹)
    (((Continuous.of_isOpen_ker _ w).pow e).inv.fst'.smul continuous_snd)
  generalize m : M = A
  have t {g} (h : ρ g = 1) : A.ρ g = 1 := m ▸ by ext; simp [M, charRep, h]
  have t' {g} (h : κ g = 1) := @t g (by simp [ρ, h])
  have L (B := A) (r : ∀ {g}, A.ρ g = 1 → B.ρ g = 1) u (h : u ∈ S) : (d0 (B.restrictTo (decompGroup
    _ (P u))).ρ).range ≤ .pi {g | ↑ℓ ∈ u.1 → κ g = 1} ⊥ := fun _ ⟨m, J⟩ ↦ J ▸ fun g a ↦
    sub_eq_zero.2 congr($(r (if b : _ then t' (a b) else t ((hP _).decompGroup_le (Φ u h b) w
    (by simp [ρ, hu · ⟨u, b, _, hP u, ·⟩]) (v (U _ (hx _).2)) g.2))) m)
  have hu' g (h : g ∈ inertiaAbove Sᶜ) := t' (hu g (h.imp (by simp +contextual [hS])))
  have C c (h : IsComplexConj c) := t' (by simp [IsComplexConj.cycChar_eq_neg_one, *] :
    cycChar Ω ℓ (res (p c)) = 1)
  have c := exists_split_primes_relations hu' hP _ (L A id) @C A V (congr($(t <|
    @v · ·) ·)) (fun _ ↦ (·.2)) (N _ · ·.1)
  extract_lets Y at c
  choose q ι _ Q _ s γ π T hT hST hπ _ d H using c
  let Z := (smulAddHom _ (Y (.range s.v)) ℓ).ker
  -- the count of the `ℓ`-torsion cocycles; for it the module `A = M` is kept abstract
  have B : .card Z * ℓ ^ (k + 1) ≤ ℓ ^ Fintype.card ι := by
    let W := A.submodule (ℓ • LinearMap.id).ker fun g a h ↦ by simpa using congr(A.ρ g $h)
    obtain ⟨_, hM⟩ : Finite W ∧ .card W = ℓ := by subst m; use inferInstance,
      (IsAddCyclic.card_nsmulAddMonoidHom_ker ..).trans (by simp [M, Nat.gcd_eq_right hm])
    have r {g} (h : A.ρ g = 1) : W.ρ g = 1 := by ext; simp [W, h]
    let ψ := ((DistribMulAction.toAddAut _ W).comp W.ρ.asGroupHom).prod (cycCharMod Ω ℓ)
    have u : V ≤ ψ.ker
      | _, h => Prod.ext (by ext; exact congr($(r (t (v h))) _)) (cycCharMod_eq_one_of_dvd hm h.2)
    let O := OpenNormalSubgroup.mk ⟨_, isOpen_mono u V.1.2⟩
    have G {D : Subgroup _} [IsClosed (SetLike.coe D)] := exists_procyclic_generator (κ.domRestrict
      D) ((continuous_cycChar ℓ).comp cp |>.comp continuous_subtype_val)
      (four_dvd_cycChar_sub_one <| p ·)
    obtain ⟨γ, hγ⟩ := @G _ O.isClosed
    choose v n _ B R φ Q X _ using fun g : O × _ ↦ chebotarev (V.1.2.preimage (continuous_const_mul
      g.1.1)) ⟨g.1⁻¹, by simp⟩ (((finite_natCast_mem q).union (Set.finite_range s.v)).insert g.2)
    let t := (cond · (γ, ofNonempty) (dite _ (⟨c₀, ·⟩) fun _ ↦ 1, v (γ, ofNonempty)))
    simp [-Prod.forall] at n
    let s' : SplitPlaces ℓ q _ O _ := ⟨fun _ h ↦ congr($h.2), hm.trans s.dvd_level, _, s.4.sumElim
      (Bool.injective_iff.2 (n (t _)).1) (by simp [n]), by simp [s.level_notMem, n],
      Sum.rec s.valRing (B ∘ t),
      Sum.rec s.isPlaceOver (R ∘' t), Sum.rec s.φ (φ ∘ t), Sum.rec (s.isFrob · |>.imp id (u ·))
      fun _ ↦ ⟨X _, (mul_mem_cancel_left (by simp)).1 (u (Q _))⟩, by congr!, (s.inertiaGroup_le
      · · |>.trans u), fun F _ h ↦ s.principal_sup_idelesUnitOff F (@h · · <| inclusion u ·)⟩
    have c : W.FiniteKilledFixedInj ℓ O 1 0 := ⟨‹_›, by simp [← hM], fun _ h ↦ (congr($h.1 ·)),
      fun _ _ ↦ by simp⟩
    have B := (card_mul_pow_le (r <| hu' · ·) hP _ (L W r) (r <| C _ ·) s'
      (s'.card_trivialised_of_isHigmanProjective c (c.isHigmanProjective_of_coprime (.of_dvd_right
      (index_ker ψ ▸ card_subgroup_dvd_card _) (by simp [← sq, l, ← Nat.card_congr
      (MulAutMultiplicative W).1, Nat.totient_prime Fact.out, (hM ▸ (isCyclic_of_prime_card (α :=
      Multiplicative W) hM).card_mulAut :)]))) fun y m f ↦ by
      let F := MulAction.stabilizer Gal(Ω/K) y.toMul
      have H : V ≤ F := d y (hm.choose_spec ▸ mul_nsmul y .. ▸ nsmul_mem (m.imp id (· <|
        inclusion u ·)) _) (f <| .inl ·)
      have e j := (mul_mem_cancel_right (f (.inr j))).1 (H (Q _))
      simpa using! hγ (F.subgroupOf _) (fun g (a : cycChar Ω ℓ (p g) = 1) ↦ by
        have b := o g ▸ U (p g)⁻¹ (by simp [a, cycCharMod_prime_pow_eq])
        split at b; exacts [H b, (F.mul_mem_cancel_right (by
          simpa [t, (mul_mem_cancel_left g.2).1 (u b)] using e false)).1 (H b)]) (isOpen_mono H
        V.1.2).preimage_val (e true)).1 hT).trans' (mul_le_mul_left (@Nat.card_le_card_of_injective
      Z _ ((finite_unramified_cocycles W).subset fun _ ↦ (·.1)) (fun x ↦ ⟨fun g ↦ ⟨_,
      congr($(x.2).1 g)⟩, x.1.2.imp (.imp (.imp (·.subtype_mk _) (Subtype.ext <| · · ·)) fun b ↦
      (Subtype.ext <| b · <| ·.imp (by simp +contextual [s']))) (.imp (Subtype.ext <| · · · · ·)
      (Subtype.ext <| · · ·))⟩) (by simp [Injective, funext_iff])) _)
    grw [S.prod_le_prod' (g := fun v ↦ ite (↑ℓ ∉ v.1) 1 (.card W)) fun v _ ↦ ?_, hM,
      card_infinitePlace_eq_card_infinitePlace, ← hf, ← S.card_filter_add_card_filter_not (↑ℓ ∉
      ·.1), ← hI.trans (card_le_card_of_injOn _ ?_ i.injOn)] at B
    simpa [prod_ite, pow_add, pow_succ, ← mul_assoc, add_right_comm _ _ 4, NeZero.pos] using B
    simp [hS, (hx _).1]
    split; simp [Pi.bot_def, *, inf_eq_left.2]
    exact G.elim fun γ hγ ↦ Nat.card_le_card_of_injective _ (.of_ker
      ((LinearMap.proj γ).domRestrict _) fun ⟨_, x⟩ ↦ Subtype.ext ∘ funext ∘
      hγ (cocycleKer (W.restrictTo _).ρ x.2.2) (x.1 · ∘ const _) (x.2.1.1 {0} (by simp)))
  subst m
  choose n a n2 j β using exists_primitive_relation (.mk' (·.1 ∘ γ) (by bound)) (π ∘ res ∘ y⁻¹) hr B
    ((finite_unramified_cocycles M).subset inf_le_left)
  obtain ⟨α, ad, law⟩ := H (.mulRight <| n ·) (a ⟨·, ·⟩)
  exact ⟨(n <| π <| res ·⁻¹), T, ⟨(hπ.comp n).comp_continuous (by fun_prop), fun g a b h h' ↦ by
    simpa [M, charRep, ρ, ↓map_inv, κ, *, cycCharMod_prime_pow_eq, pow_succ', add_comm] using!
      ad (res g) _ (U b h') _ (U a h) 1, fun b h ↦ by
    simpa [by simpa using (ad 1 1 · 1 · 1), *, cs.cycCharMod_eq_neg_one, ← map_inv
      conjGal, -map_inv, inv_eq_iff_mul_eq_one.2 cs.mul_self] using! (ad c₀ 1 V.one_mem _ (U b
      h) 1), fun w i h j z O c Z φ _ ⟨y, b⟩ ↦ eq_zero_of_mem_evenClasses Z fun f ⟨l, fs⟩ ↦ by
    obtain ⟨⟨⟨h1, h2, -⟩, h3, h4⟩, F⟩ := Z.imp mem_selmerModule_iff.1 id,
      (w · |>.isPlaceOver.isPlaceOver_below (K := K))
    choose δ hδ using exists_isTameGeneratorFor Gal(Ω/K) (ℓ ^ r) ∘' F
    let X : Z1 M.ρ := ⟨_, l.comp cp, (by cases μ · · <;>
      simp [M, charRep, ρ, κ, *, -h1, cycCharMod_prime_pow_eq])⟩
    have x4 g a : (X + X).1 g = 0 := h2 _ ((u (placesDividing _ ℓ ∪ .range (primeBelowPlus <|
      w · |>.w))ᶜ g a).imp fun _ ↦ .imp (mt (by
      clear * -; simp [placesDividing]; grind only [primeBelowPlus_star])) id) |> (by simp [X, ·])
    choose m hm using (hδ j).exists_apply_eq_nsmul (F j) (by simp [(w j).w.2.pow_mem_iff_mem, *,
               (h j).1.1]) (τ := res _) (w j).isPlaceOver.tameGenerator.2 X.1 (X.2.1.1 · ⟨⟩)
      (by simp [X.2.2, t' <| hu · ⟨_, by simp [placesDividing, (h j).1.1], _, F j, ·⟩])
    have := (law _ _ _ δ i (⟨(h _).2, F _, hδ ·, D _, U _ (h _).1.2⟩) _ ⟨⟨(X + X).2, (x4 · <|
      ·.imp (by simp +contextual [hS]))⟩, fun u a ⟨g, d⟩ b ↦ if c : _ then by
      simpa [X, t' (b c), h4 (p (g * g)) ⟨_, (hP u).valuation_natCast_lt_one_iff.2 c,
        ((o _).trans (ite_eq_left (mul_self_mem_of_index_two ix g)) ▸ mul_mem d d :),
          κ.ker.mul_mem (b c)
        (b c)⟩] using (X.2.2 g g).symm else DiscreteModule.Z1.eq_zero_on_decompGroup _ (hP u) (Φ u a
      c) (x4 · ⟨u, (·.elim c fun ⟨j, e⟩ ↦ (h j).2 (e ▸ hST a :)), _, hP u, ·⟩) (by simp [X, *,
      cocycle_apply_inv h1, -map_inv]) g d, fun g h ↦ by
      simpa [C g h, h.mul_self ▸ X.2.2 g g] using X.2.2 1 1⟩).symm.trans
      (Fintype.sum_eq_single j (by simp [z · ·, -map_inv]))
    simp [X, p1] at this hm; simp [↓map_nsmul, b, hm]
    linear_combination -m * y * this⟩, n2, (s.isFrob j).2.elim fun ⟨g, e⟩ a ↦
    ⟨g⁻¹, by simpa [e, β] using congr(IsUnit ($(α j) 1)), by simpa [← e] using! a⟩⟩

end GRHLean
end

theorem solution.{u_1} : type_of% @GRHLean.exists_isLaw_oai.{u_1} := @GRHLean.exists_isLaw_oai.{u_1}
