-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:33:05.496157+00:00
-- url     : https://prove2.me/submissions/d7837a7e-c328-4e63-88f5-0fb699680c73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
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
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_b9.hex_42.Def_HeckeArtinLFunctions
import Definitions.hex_ab.hex_eb.Def_OAIQ846ER034
import Theorems.hex_47.hex_d2.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_classFieldTheory_q846
import Theorems.hex_af.hex_a9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_dedekindZeta_criticalLine_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DedekindZeta
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meromorphic continuation of the Dedekind zeta function -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Topology NumberField

noncomputable section

/-- Zeros as values (away from the pole). -/
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]

lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)

theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt

theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt

end IsContinuation

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance instProperSpaceSubtypeMemIntermediateFieldOfFiniteDimensional_solutions [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F

end IntermediateField

section Padic

variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

end Padic

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

/-! ### Algebras on valuation rings -/

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K

variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)

variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K

instance instCharPResPadic : CharP (res ℚ_[p]) p := charP_res p _
instance instCharPResQpbar : CharP (res (Qpbar p)) p := charP_res p _
instance instCharPResPadicComplex : CharP (res ℂ_[p]) p := charP_res p _
instance instCharPResSubtypeMemIntermediateFieldPadic (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _

end Padic

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois action

The Krull-topological group `GQp p` acts continuously and isometrically on `Qpbar p`,
`ℂ_[p]` and their integer rings. We also define inertia, (geometric) Frobenius representatives,
the unramified part of `Qpbar p`, and the cyclotomic character.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped action instances; see also the header of
`Local.Basic`. For residue fields, combining the action by an element of a subgroup with
`ResidueField.residue_smul` may lead to an instance diamond that commutes definitionally,
but not at instances transparency; you may want to coerce to the ambient group first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-! ### Isometric actions, completions -/

section Completion
open UniformSpace Completion

theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)

end Completion

/-! ### Galois action -/

section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

scoped instance instContinuousSMulAlgEquiv_solutions : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))

theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x

end

variable {p}

@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x

/-! ### Actions on integers and residue -/

section Integers

variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]

scoped instance instContinuousSMulSubtypeMemValuationSubringIntegers [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)

theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh

end Integers

/-! ### Inertia and Frobenius -/

theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl

variable {g h : GQp p} {q r : ℕ}

theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩

@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]

theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp

namespace IsGeoFrob

theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x

theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm

theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]

theorem conj (hg : IsGeoFrob g q) (h : GQp p) :
    IsGeoFrob (h * g * h⁻¹) q :=
  isGeoFrob_iff_res.mpr fun x => by
    rw [mul_smul, mul_smul, ← smul_pow', hg.res_eq, smul_inv_smul]

theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]

theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)

end IsGeoFrob

/-! ### Completed intermediate fields -/

/-! ### G-stable intermediate fields -/

/-! ### Unramified extension -/

open IntermediateField

/-! ### Cyclotomic character -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

section
variable (ι : qbar →+* Qpbar p)

theorem comp_resQ (g : GQp p) :
    ι.comp (resQ ι g).toRingHom = g.toRingHom.comp ι :=
  RingHom.ext (resQ_apply ι g)

theorem resQ_post (g h : GQp p) :
    resQ (g.toRingHom.comp ι) h = resQ ι (g⁻¹ * h * g) := by
  rw [← comp_resQ, resQ_pre, map_mul, map_mul, map_inv]

theorem exists_gq_comp (ι' : qbar →+* Qpbar p) :
    ∃ σ : GQ, ι.comp σ.toRingHom = ι' :=
  letI := ι.toAlgebra
  ⟨ι'.toRatAlgHom.restrictNormal' qbar,
    RingHom.ext (ι'.toRatAlgHom.restrictNormal_commutes qbar)⟩

/-! ### Global cyclotomic character -/

end

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem isClosed_localGal : IsClosed (localGal K ι : Set (GQp p)) :=
  (isClosed_GK K).preimage (continuous_resQ ι)

instance instCompactSpaceSubtypeGQpMemSubgroupLocalGal : CompactSpace (localGal K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localGal K ι).isCompact

theorem localGal_antitone : Antitone (localGal · ι) :=
  fun _ _ h _ hg => GK_antitone h hg

theorem localInertia_antitone : Antitone (localInertia · ι) :=
  fun _ _ h => inf_le_inf le_rfl (localGal_antitone ι h)

section Finite
variable [NumberField K]

theorem isOpen_localGal : IsOpen (localGal K ι : Set (GQp p)) :=
  (isOpen_GK K).preimage (continuous_resQ ι)

instance instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField : FiniteDimensional ℚ_[p] (localField K ι) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_localField]; exact isOpen_localGal K ι)

omit [NumberField K] in
theorem index_localGal :
    (localGal K ι).index = Module.finrank ℚ_[p] (localField K ι) := by
  rw [← fixingSubgroup_localField, finrank_eq_fixingSubgroup_index]

instance instFiniteIndexGQpLocalGal : (localGal K ι).FiniteIndex :=
  ⟨by rw [index_localGal]; exact Module.finrank_pos.ne'⟩

end Finite

/-! ### Residue cardinality and degree -/

section Finite
variable [NumberField K]

theorem resCard_eq_pow_finrank :
    resCard K ι = p ^ Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resCard, localResCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]

theorem resDeg_eq_finrank :
    resDeg K ι = Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resDeg, resCard_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem resDeg_pos : 0 < resDeg K ι := by
  rw [resDeg_eq_finrank]
  exact Module.finrank_pos

end Finite

theorem card_res_congr {F L : Type*} [NormedField F] [NormedField L]
    [IsUltrametricDist F] [IsUltrametricDist L]
    (e : F ≃+* L) (he : Isometry e) :
    Nat.card (res F) = Nat.card (res L) := by
  let f := mapRes e.toRingHom he
  refine Nat.card_congr (Equiv.ofBijective f ⟨f.injective, fun x => ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have h : ‖e.symm x‖ ≤ 1 := by
    rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
    exact x.prop
  exact ⟨IsLocalRing.residue _ ⟨e.symm x, h⟩,
    congrArg (IsLocalRing.residue _) (show mapInt e.toRingHom he _ = x from
      Subtype.ext (e.apply_symm_apply x))⟩

/-! ### Frobenius -/

/-! ### Place relation -/

theorem samePlace_iff [NumberField K] (ι' : qbar →+* Qpbar p) :
    SamePlace K ι ι' ↔ ∀ x, ‖emb K ι x‖ = ‖emb K ι' x‖ :=
  ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩

variable {K L ι} {ι' ι'' : qbar →+* Qpbar p}

theorem SamePlace.trans (h : SamePlace K ι ι') (h' : SamePlace K ι' ι'') :
    SamePlace K ι ι'' := fun x hx => (h x hx).trans (h' x hx)

instance instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace : Trans (SamePlace K (p := p)) (SamePlace K) (SamePlace K) :=
  ⟨SamePlace.trans⟩

theorem SamePlace.of_le (h : SamePlace K ι ι') (hle : L ≤ K) :
    SamePlace L ι ι' := fun x hx => h x (hle hx)

/-! ### Topological Chebotarev interface -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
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

open Filter

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize _root_.WithZero.log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

variable {p}

variable (v : PPlace K p)

lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ

lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

variable {v}

lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)

variable (v)

variable {v}

lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv

@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x

lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace FinPlace

variable (v : FinPlace K)

lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Residue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue field of a completion -/

section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  Nat.card_congr v.residueEquiv.toEquiv.symm

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Place
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The place of a p-adic embedding

Relates the completion, degree and residue field. Two embeddings have
the same place iff they are related by pre- and post-composition with Galois.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]

section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)

theorem pPlace_eq_iff : pPlace K ι = pPlace K ι' ↔ SamePlace K ι ι' := by
  simp only [pPlace, PPlace.ofEmb, PPlace.ofHom_eq_iff, PPlace.abv_ofHom, samePlace_iff]

theorem finPlace_eq_iff : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι' := by
  rw [← pPlace_eq_iff, Subtype.ext_iff]
  rfl

variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _

variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)

theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom

@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x

theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]

theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res

theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl

theorem localField_eq_bot_iff : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1 := by
  rw [← finrank_localField, IntermediateField.finrank_eq_one_iff]

theorem samePlace_iff_orbit_emb :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∀ x, g (emb K ι x) = emb K ι' x :=
  (pPlace_eq_iff ..).symm.trans (PPlace.ofHom_eq_iff_exists_aut ..)

end

variable {K} {ι ι' : qbar →+* Qpbar p}

theorem SamePlace.exists_post_eq (h : SamePlace K ι ι') :
    ∃ g : GQp p, ∀ x : qbar, (x : ℂ) ∈ K → g (ι x) = ι' x := by
  suffices (Set.univ ∩ ⋂ x : qPart K, {g : GQp p | g (ι x) = ι' x}).Nonempty by
    obtain ⟨g, _, hg⟩ := this
    exact ⟨g, fun x hx => Set.mem_iInter.mp hg ⟨x, hx⟩⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x; exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro s
    let S := (fun x : qPart K => ((x : qbar) : ℂ)) '' (s : Set (qPart K))
    have hS : S.Finite := s.finite_toSet.image _
    let L := adjoin ℚ S
    have le : L ≤ K := adjoin_le_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact x.prop
    have : Finite S := hS
    have : FiniteDimensional ℚ L := finiteDimensional_adjoin <| by
      rintro _ ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (x : qbar).prop).isIntegral
    have : NumberField L := NumberField.of_module_finite ℚ _
    obtain ⟨g, hg⟩ := (samePlace_iff_orbit_emb L ..).mp (h.of_le le)
    exact ⟨g, trivial, Set.mem_iInter₂.mpr fun x hx =>
      hg ⟨_, subset_adjoin ℚ S ⟨x, hx, rfl⟩⟩⟩

theorem samePlace_pre (ι : qbar →+* Qpbar p) (σ : GK K) :
    SamePlace K ι (ι.comp (σ : GQ).toRingHom) := by
  intro x hx
  change ‖ι x‖ = ‖ι ((σ : GQ) x)‖
  rw [(mem_GK K).mp σ.prop x hx]

theorem samePlace_post (K) (ι : qbar →+* Qpbar p) (g : GQp p) :
    SamePlace K ι (g.toRingHom.comp ι) :=
  fun x _ => (norm_gqp_apply g (ι x)).symm

theorem samePlace_iff_orbit :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    obtain ⟨σ, hσ⟩ := exists_gq_comp (g.toRingHom.comp ι) ι'
    refine ⟨g, ⟨σ, (mem_GK K).mpr fun x hx => ι.injective (g.injective ?_)⟩, hσ⟩
    exact (DFunLike.congr_fun hσ x).trans (hg x hx).symm
  · rintro ⟨g, σ, rfl⟩
    exact (samePlace_pre ι σ).trans (samePlace_post K _ g)

variable (K) (ι : qbar →+* Qpbar p)

theorem mem_range_resQ (σ : GQ) :
    σ ∈ (resQ ι).range ↔ ∀ x : qbar, ‖ι (σ x)‖ = ‖ι x‖ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [resQ_apply, norm_gqp_apply]
  · intro h
    have : SamePlace ⊤ ι (ι.comp σ.toRingHom) := fun x _ => (h x).symm
    obtain ⟨g, hg⟩ := this.exists_post_eq
    exact ⟨g, AlgEquiv.ext fun x => ι.injective ((resQ_apply ..).trans (hg x mem_top))⟩

theorem mem_range_resK (σ : GK K) :
    σ ∈ (resK K ι).range ↔ ∀ x : qbar, ‖ι ((σ : GQ) x)‖ = ‖ι x‖ := by
  rw [← mem_range_resQ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (mem_localGal K ι).mpr (hg.symm ▸ σ.prop)⟩, Subtype.ext hg⟩

/-! ### Invariance of local fields and groups under change of embedding -/

theorem localField_pre (σ : GK K) :
    localField K (ι.comp (σ : GQ).toRingHom) = localField K ι := by
  apply eq_of_forall_ge_iff
  intro F
  simp only [localField_le]
  apply forall₂_congr
  intro x hx
  change ι ((σ : GQ) x) ∈ F ↔ _
  rw [(mem_GK K).mp σ.prop x hx]

theorem localField_post (g : GQp p) :
    localField K (g.toRingHom.comp ι) = (localField K ι).map g.toAlgHom := by
  refine eq_of_forall_ge_iff fun F => ?_
  rw [map_le_iff_le_comap, localField_le, localField_le]
  rfl

theorem localGal_pre (σ : GK K) :
    localGal K (ι.comp (σ : GQ).toRingHom) = localGal K ι := by
  rw [← fixingSubgroup_localField, localField_pre, fixingSubgroup_localField]

theorem mem_localGal_post (g h : GQp p) :
    h ∈ localGal K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localGal K ι := by
  simp only [mem_localGal, resQ_post]

theorem resCard_pre (σ : GK K) :
    resCard K (ι.comp (σ : GQ).toRingHom) = resCard K ι := by
  simp only [resCard, localField_pre]

theorem resCard_post (g : GQp p) : resCard K (g.toRingHom.comp ι) = resCard K ι := by
  simp only [resCard, localField_post]
  let e := (localField K ι).equivMap g.toAlgHom
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).symm

theorem isGeoFrobAt_pre (σ : GK K) (g : GQp p) :
    IsGeoFrobAt K (ι.comp (σ : GQ).toRingHom) g ↔ IsGeoFrobAt K ι g := by
  simp only [IsGeoFrobAt, localGal_pre, resCard_pre]

theorem isGeoFrobAt_post (g h : GQp p) :
    IsGeoFrobAt K (g.toRingHom.comp ι) h ↔ IsGeoFrobAt K ι (g⁻¹ * h * g) := by
  simp only [IsGeoFrobAt, mem_localGal_post, resCard_post]
  refine and_congr Iff.rfl ⟨fun hh => ?_, fun hh => ?_⟩
  · simpa only [inv_inv] using hh.conj g⁻¹
  · simpa [← mul_assoc] using hh.conj g

theorem isGeoFrobK_pre (σ τ : GK K) :
    IsGeoFrobK K (ι.comp (σ : GQ).toRingHom) τ ↔
    IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  simp only [IsGeoFrobK, isGeoFrobAt_pre, resQ_pre]
  refine exists_congr fun g => and_congr Iff.rfl ?_
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  rfl

theorem isGeoFrobK_post (g : GQp p) (σ : GK K) :
    IsGeoFrobK K (g.toRingHom.comp ι) σ ↔ IsGeoFrobK K ι σ := by
  simp only [IsGeoFrobK, isGeoFrobAt_post, resQ_post]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨g * h * g⁻¹, by simpa [← mul_assoc]⟩

variable {K ι}

theorem SamePlace.isGeoFrobK (h : SamePlace K ι ι') :
    ∃ σ : GK K, ∀ τ, IsGeoFrobK K ι' τ ↔ IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  obtain ⟨_, σ, rfl⟩ := samePlace_iff_orbit.mp h
  exact ⟨σ, fun τ => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)⟩

/-! ### Density of algebraic numbers -/

theorem denseRange_qbar_cp (f : qbar →+* ℂ_[p]) : DenseRange f := by
  let S := f.fieldRange
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact S.le_topologicalClosure ⟨r, map_ratCast f r⟩
  let F : IntermediateField ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  have hc : IsClosed (F : Set ℂ_[p]) := S.isClosed_topologicalClosure
  let := (f.codRestrict F (fun x => S.le_topologicalClosure ⟨x, rfl⟩)).toAlgebra
  have : CompleteSpace F := hc.completeSpace_coe
  have : IsAlgClosed F := IsAlgClosed.of_denseRange (K := qbar) (L := F) <| by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.prop
  intro x
  change x ∈ F
  refine UniformSpace.Completion.denseRange_coe.induction_on x hc fun y => ?_
  let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  change g y ∈ F
  have h : g y ∈ algebraicClosure F ℂ_[p] :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic y).algHom g).tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ_[p]), mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact hz ▸ z.prop

variable (K ι)

theorem denseRange_qbar : DenseRange ι := by
  intro x
  rw [UniformSpace.Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact denseRange_qbar_cp ((algebraMap (Qpbar p) ℂ_[p]).comp ι) _

theorem resQ_injective : Function.Injective (resQ ι) := by
  intro g h e
  refine AlgEquiv.ext fun x => (denseRange_qbar ι).induction_on x
    (isClosed_eq (continuous_const_smul g) (continuous_const_smul h)) ?_
  show ∀ x : qbar, g (ι x) = h (ι x)
  intro x; rw [← resQ_apply, ← resQ_apply, e]

theorem resK_injective : Function.Injective (resK K ι) :=
  fun _ _ h => Subtype.ext (resQ_injective ι (congrArg Subtype.val h))

theorem isClosedEmbedding_resK : Topology.IsClosedEmbedding (resK K ι) :=
  (continuous_resK K ι).isClosedEmbedding (resK_injective K ι)

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Pointed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩

theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed

instance instCompactSpaceSubtypeGQMemSubgroupGKDecompAt : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Below
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

variable {K}

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Hom.coprod_apply _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.Irr.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.acts_null _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_descend _root_.OAI.NumberTheory.Transcendence.Artin.character_dual_dual _root_.OAI.NumberTheory.Transcendence.Artin.character_quotient _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.coindEquiv_apply _root_.OAI.NumberTheory.Transcendence.Artin.constituents_null _root_.OAI.NumberTheory.Transcendence.Artin.constituents_prod _root_.OAI.NumberTheory.Transcendence.Artin.descend_apply _root_.OAI.NumberTheory.Transcendence.Artin.descend_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_subrep _root_.OAI.NumberTheory.Transcendence.Artin.eval_generator_apply _root_.OAI.NumberTheory.Transcendence.Artin.eval_homToCoind_symm _root_.OAI.NumberTheory.Transcendence.Artin.eval_inv_packet _root_.OAI.NumberTheory.Transcendence.Artin.eval_one_generator _root_.OAI.NumberTheory.Transcendence.Artin.eval_rho _root_.OAI.NumberTheory.Transcendence.Artin.fst_apply _root_.OAI.NumberTheory.Transcendence.Artin.homComp_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_generator _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_packet _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homToCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.incl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inr_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_comp _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mem_constituents _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.mult_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.mult_prod _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.quotient_apply _root_.OAI.NumberTheory.Transcendence.Artin.quotient_comp _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.snd_apply _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Elementary Artin representation lemmas

Here we include dimensions, irreducibles, equivariant maps,
the unit representation, and invariants. No compactness or
semisimplicity assumptions here.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

theorem irred_of_dim_one (h : A.dim = 1) : A.Irred := by
  refine A.irred_iff.mpr ⟨by omega, fun W => ?_⟩
  by_cases e : Module.finrank k W.toSubmodule = 0
  · exact .inl (Submodule.finrank_eq_zero.mp e)
  · refine .inr (Submodule.eq_top_of_finrank_eq ?_)
    have := W.toSubmodule.finrank_le
    unfold dim at h
    omega

theorem mult_pos_iff (i : Irr k G) :
    0 < A.mult i ↔ ∃ f : i.rep.Hom A, Function.Injective f :=
  i.irred.pair_pos_iff

section
variable {A} [IsAlgClosed k]

theorem Irred.scalar (h : A.Irred) (f : A.Hom A) : ∃ c : k, f = c • 1 := by
  obtain ⟨c,hc⟩ :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  exact ⟨c,hc.symm⟩

theorem Irred.dim_of_comm [IsMulCommutative G] (h : A.Irred) : A.dim = 1 :=
  IsIrreducible.finrank_eq_one_of_isMulCommutative A.ρ

end


instance irred_triv : (triv k G).Irred :=
  irred_of_dim_one _ dim_triv

theorem pair_triv :
    (triv k G).pair A = Module.finrank k A.ρ.invariants :=
  A.homTriv.finrank_eq

section Zero

theorem character_of_dim_zero (h : A.dim = 0) : A.character = 0 := by
  have := A.dim_eq_zero_iff.mp h
  funext g
  rw [character_apply, show A.ρ g = 0 by exact Subsingleton.elim .., map_zero]
  rfl

@[simp] theorem character_null : (null k G).character = 0 :=
  character_of_dim_zero _ dim_null

theorem dim_eq_of_character_eq [CharZero k] (h : A.character = B.character) :
    A.dim = B.dim := by
  simpa using congrFun h 1

@[simp] theorem character_eq_zero_iff [CharZero k] :
    A.character = 0 ↔ A.dim = 0 :=
  ⟨fun h => by simpa using congrFun h 1,
   A.character_of_dim_zero⟩

theorem iso_of_dim_zero (ha : A.dim = 0) (hb : B.dim = 0) : Nonempty (A.Iso B) := by
  have := A.dim_eq_zero_iff.mp ha
  have := B.dim_eq_zero_iff.mp hb
  exact ⟨IntertwiningMap.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩⟩

end Zero

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Quotient
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction and quotients of Artin representations

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {H : Type} [Group H] [TopologicalSpace H]

section
variable (f : H →* G) (hf : Continuous f)

theorem irred_comp (hs : Function.Surjective f) :
    (A.comp f hf).Irred ↔ A.Irred :=
  (A.subrepComp f hf hs).isSimpleOrder_iff.symm

end


variable [IsTopologicalGroup G] [CompactSpace G]

theorem uniform_order : ∃ n : ℕ, 0 < n ∧ ∀ g, A.ρ g ^ n = 1 := by
  let N := A.kernel.toSubgroup
  refine ⟨Nat.card (G ⧸ N), Nat.card_pos, fun g => ?_⟩
  rw [← map_pow]
  change _ ∈ N
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_card_eq_one']


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Pairing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character pairing of Artin representations

We extend normalized summation to the infinite compact-group setting;
the extension only needs to be meaningful on characters of these
representations. The pairing has its finite-group formula in terms of
the averaging functional; in particular it is bilinear in characters.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [CharZero k]

variable [IsTopologicalGroup G]

variable [CompactSpace G]


open Filter

theorem pair_tensor :
    (A.tensor B).pair C = A.pair (B.dual.tensor C) := by
  apply Nat.cast_injective (R := k)
  rw [pair_eq_average, pair_eq_average]
  congr 1
  funext g
  rw [character_tensor, character_tensor, Pi.mul_apply, Pi.mul_apply, character_dual]
  ac_rfl


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Hom
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin equivariant Hom API

A few constructions not already directly supplied by
`Representation.IntertwiningMap`, and wrappers for convenience.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

section
variable {A B C}

theorem ker_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    B.ρ.ker ≤ A.ρ.ker := by
  intro g hg
  change B.ρ g = 1 at hg
  exact LinearMap.ext fun v => hf (by rw [f.map_rho, hg]; rfl)

theorem ker_iso (e : A.Iso B) : A.ρ.ker = B.ρ.ker :=
  le_antisymm
    (ker_le_of_injective e.symm.toIntertwiningMap (EquivLike.injective e.symm))
    (ker_le_of_injective e.toIntertwiningMap (EquivLike.injective e))

end

variable [IsTopologicalGroup G]


theorem inl_injective : Function.Injective (A.inl B) :=
  Function.LeftInverse.injective (g := A.fst B) (fun _ => rfl)
theorem inr_injective : Function.Injective (A.inr B) :=
  Function.LeftInverse.injective (g := A.snd B) (fun _ => rfl)

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Semisimple
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semisimplicity of Artin representations

Over compact groups in characteristic zero. We work with
subrepresentations, complements, and resulting splittings.
We also give some useful proof principles: finding a
constituent, peeling off a summand, and induction on
representations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

variable [CompactSpace G] [CharZero k]


/-- A property stable under isomorphism and direct sum, true
for zero and for irreducibles, is true for all. -/
@[elab_as_elim] theorem induction_on {motive : Artin k G → Prop} (A : Artin k G)
    (zero : motive (null k G))
    (irred : ∀ A : Artin k G, A.Irred → motive A)
    (prod : ∀ A B, motive A → motive B → motive (A.prod B))
    (iso : ∀ (A B : Artin k G), A.Iso B → motive A → motive B) :
    motive A := by
  induction A using peel with
  | zero A h =>
    obtain ⟨e⟩ := iso_of_dim_zero _ A dim_null h
    exact iso _ _ e zero
  | step A B C hB e h =>
    exact iso _ _ e (prod _ _ (irred B hB) h)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Character
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.coindEquiv_apply _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.eval_generator_apply _root_.OAI.NumberTheory.Transcendence.Artin.eval_homToCoind_symm _root_.OAI.NumberTheory.Transcendence.Artin.eval_inv_packet _root_.OAI.NumberTheory.Transcendence.Artin.eval_one_generator _root_.OAI.NumberTheory.Transcendence.Artin.eval_rho _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_generator _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_packet _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homToCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters classify Artin representations

Character equality iff isomorphism. Constituents and their
multiplicities. Linear independence. In `Irr` we retain
the character itself and arbitrarily choose its model `rep`.

For general characteristic-zero k, `mult` is an isotypic
multiplicity weighted by endomorphism-algebra dimension;
over algebraically closed k it is ordinary multiplicity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)


variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

theorem character_eq_iff : A.character = B.character ↔ ∀ i, A.mult i = B.mult i := by
  rw [← iso_iff, iso_iff_mult_eq, funext_iff]


namespace Irr

variable (i j : Irr k G)

theorem mult_rep_pos : 0 < i.rep.mult j ↔ j = i :=
  (j.irred.pair_pos_iff_iso i.irred).trans (iso_rep_iff ..)

theorem mult_rep_self_pos : 0 < i.rep.mult i :=
  (i.mult_rep_pos _).mpr rfl

variable (k G) in
theorem linearIndependent :
    LinearIndependent k (Irr.character (k := k) (G := G)) := by
  rw [linearIndependent_iff']

  intro s f h i hi
  have e := congrArg i.rep.pairing h
  simp only [map_sum, map_smul, pairing_character, smul_eq_mul, map_zero] at e
  rw [Finset.sum_eq_single_of_mem i hi] at e
  · exact (mul_eq_zero.mp e).resolve_right (Nat.cast_ne_zero.mpr i.mult_rep_self_pos.ne')
  · intro j _ hn
    have d : i.rep.pair j.rep = 0 :=
      Nat.eq_zero_of_not_pos (mt (j.mult_rep_pos i).mp (Ne.symm hn))
    rw [d, Nat.cast_zero, mul_zero]

instance instFinite [Finite G] : Finite (Irr k G) :=
  (linearIndependent k G).finite

end Irr

@[simp] theorem Irr.constituents_rep (i : Irr k G) :
    i.rep.constituents = {i} := by
  ext; simp [Irr.mult_rep_pos]


variable {A B} in
theorem constituents_congr (h : A.character = B.character) :
    A.constituents = B.constituents := by
  ext; rw [mem_constituents, mem_constituents, mult_congr h]

variable [IsAlgClosed k]

open scoped Classical in
variable {A B} in
theorem Irred.pair_eq (ha : A.Irred) (hb : B.Irred) :
    A.pair B = if A.character = B.character then 1 else 0 := by
  split
  next h => rw [pair_congr_left _ h, hb.pair_self]
  next h => exact Nat.eq_zero_of_not_pos (mt (ha.pair_pos_iff_character hb).mp h)

theorem Irr.mult_rep [DecidableEq (Irr k G)] (i j : Irr k G) :
    i.rep.mult j = if j = i then 1 else 0 := by
  rw [mult, j.irred.pair_eq i.irred]
  simp


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Sum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Hom.coprod_apply _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.Irr.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_descend _root_.OAI.NumberTheory.Transcendence.Artin.character_dual_dual _root_.OAI.NumberTheory.Transcendence.Artin.character_quotient _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.coindEquiv_apply _root_.OAI.NumberTheory.Transcendence.Artin.constituents_prod _root_.OAI.NumberTheory.Transcendence.Artin.descend_apply _root_.OAI.NumberTheory.Transcendence.Artin.descend_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_subrep _root_.OAI.NumberTheory.Transcendence.Artin.eval_generator_apply _root_.OAI.NumberTheory.Transcendence.Artin.eval_homToCoind_symm _root_.OAI.NumberTheory.Transcendence.Artin.eval_inv_packet _root_.OAI.NumberTheory.Transcendence.Artin.eval_one_generator _root_.OAI.NumberTheory.Transcendence.Artin.eval_rho _root_.OAI.NumberTheory.Transcendence.Artin.fst_apply _root_.OAI.NumberTheory.Transcendence.Artin.homComp_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_generator _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_packet _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homToCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.incl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inl_apply _root_.OAI.NumberTheory.Transcendence.Artin.inr_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_comp _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mem_constituents _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.mult_ofRep _root_.OAI.NumberTheory.Transcendence.Artin.mult_prod _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_prod_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.quotient_apply _root_.OAI.NumberTheory.Transcendence.Artin.quotient_comp _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.snd_apply _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums of Artin representations

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

/-- Block-trace with a resolution of the identity. -/
lemma trace_sum_of_resolution {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : Module.End k V) {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)]
    (incl : ∀ i, W i →ₗ[k] V) (proj : ∀ i, V →ₗ[k] W i)
    (h : ∀ v, ∑ i, incl i (proj i v) = v) :
    LinearMap.trace k V f = ∑ i, LinearMap.trace k (W i) (proj i ∘ₗ f ∘ₗ incl i) := by
  have e : f = ∑ i, incl i ∘ₗ proj i ∘ₗ f :=
    (LinearMap.ext fun v => by rw [LinearMap.sum_apply]; exact h (f v)).symm
  conv => lhs; rw [e, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc])

open scoped DirectSum Topology
open Filter

variable [IsTopologicalGroup G] {ι : Type}


@[simp] theorem character_directSum [Fintype ι] (R : ι → Artin k G) :
    (directSum R).character = ∑ i, (R i).character := by
  classical
  funext g
  rw [Finset.sum_apply]
  let V := fun i => (R i).V
  change LinearMap.trace k (⨁ i, V i) (DirectSum.lmap (fun i => (R i).ρ g)) = _
  rw [trace_sum_of_resolution _ (DirectSum.lof k ι V) (DirectSum.component k ι V)
    (fun v => DirectSum.sum_univ_of v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [character_apply]
  refine congrArg (LinearMap.trace k (V i)) (LinearMap.ext fun v => ?_)
  simp

@[simp] theorem character_copies (n : ℕ) :
    (A.copies n).character = n • A.character := by
  rw [copies, character_directSum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

@[simp] theorem character_sumOver (s : Finset ι) (R : ι → Artin k G) :
    (sumOver s R).character = ∑ i ∈ s, (R i).character := by
  rw [sumOver, character_directSum, ← Finset.sum_coe_sort s]


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Additive
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.coindEquiv_apply _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.eval_generator_apply _root_.OAI.NumberTheory.Transcendence.Artin.eval_homToCoind_symm _root_.OAI.NumberTheory.Transcendence.Artin.eval_inv_packet _root_.OAI.NumberTheory.Transcendence.Artin.eval_one_generator _root_.OAI.NumberTheory.Transcendence.Artin.eval_rho _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_generator _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_packet _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homToCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive invariants on Artin representations

This API is designed also for domains like odd representations.
`Stable` describes a class cut out by allowed constituents.
`IsAdditiveOn` (resp. `IsMultiplicativeOn`) describes an invariant
of such representations in a commutative monoid, taking direct sums
to sums (resp. products). We also give versions on all representations.
This file includes finite sum formulas; the next includes decomposition
and span principles.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

variable {M : Type*} [CommMonoid M]


variable {P : Artin k G → Prop} {f : Artin k G → M}


variable {A B C}

theorem stable_true : Stable (fun _ : Artin k G => True) :=
  ⟨trivial, by simp, by simp⟩

@[to_additive (dont_translate := k G)]
theorem IsMultiplicative.all (h : IsMultiplicative f) :
    IsMultiplicativeOn (fun _ => True) f :=
  h.on stable_true

namespace Stable

variable (h : Stable P)
include h

theorem prod_iff : P (A.prod B) ↔ P A ∧ P B :=
  ⟨fun hp => ⟨h.sub hp _ (inl_injective A B), h.sub hp _ (inr_injective A B)⟩,
   fun hp => h.prod hp.1 hp.2⟩

theorem iso (e : A.Iso B) : P A → P B :=
  fun ha => h.sub ha e.symm.toIntertwiningMap (EquivLike.injective e.symm)

theorem of_dim_zero (e : A.dim = 0) : P A :=
  (iso_of_dim_zero _ _ dim_null e).elim (fun p => h.iso p h.base)

variable [CompactSpace G] [CharZero k] {ι : Type}


theorem congr (e : A.character = B.character) : P A ↔ P B :=
  ⟨h.iso (isoOfCharacter e), h.iso (isoOfCharacter e.symm)⟩

theorem sum_iff (s : Finset ι) (R : ι → Artin k G)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    P A ↔ ∀ i ∈ s, P (R i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp at e
    exact iff_of_true (h.of_dim_zero e) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← character_sumOver, ← character_prod] at e
    rw [h.congr e, h.prod_iff, ih (character_sumOver ..), Finset.forall_mem_insert]

theorem directSum_iff [Finite ι] (R : ι → Artin k G) :
    P (directSum R) ↔ ∀ i, P (R i) := by
  let := Fintype.ofFinite ι
  simpa using h.sum_iff _ R (character_directSum R)

end Stable


@[to_additive (dont_translate := k G)]
theorem IsMultiplicativeOn.of_dim_zero (h : IsMultiplicativeOn P f)
    (e : A.dim = 0) : f A = 1 := by
  have d : (null k G).character = A.character := by
    rw [character_null, A.character_of_dim_zero e]
  rw [← h.congr h.stable.base d, h.base]

variable [CompactSpace G] [CharZero k] {ι : Type}

namespace IsMultiplicativeOn

variable (h : IsMultiplicativeOn P f)
include h

@[to_additive (dont_translate := k G)]
theorem of_sum (s : Finset ι) (R : ι → Artin k G) (ha : P A)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    f A = ∏ i ∈ s, f (R i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp at e
    rw [h.of_dim_zero e, Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← character_sumOver, ← character_prod] at e
    have hp := h.stable.prod_iff.mp ((h.stable.congr e).mp ha)
    rw [h.congr ha e, h.prod hp.1 hp.2, ih hp.2 (character_sumOver s R), Finset.prod_insert hi]


@[to_additive (dont_translate := k G)]
theorem directSum [Fintype ι] (R : ι → Artin k G) (hR : ∀ i, P (R i)) :
    f (Artin.directSum R) = ∏ i, f (R i) :=
  h.of_sum _ R ((h.stable.directSum_iff R).mpr hR) (character_directSum R)

@[to_additive (dont_translate := k G)]
theorem of_nsmul (B : Artin k G) (n : ℕ) (ha : P A)
    (e : A.character = n • B.character) :
    f A = f B ^ n := by
  have t := h.of_sum Finset.univ (fun _ : Fin n => B) ha (by
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at t

@[to_additive (dont_translate := k G)]
theorem of_sum_nsmul (s : Finset ι) (R : ι → Artin k G) (n : ι → ℕ) (ha : P A)
    (e : A.character = ∑ i ∈ s, n i • (R i).character) :
    f A = ∏ i ∈ s, f (R i) ^ n i := by
  let T := fun i => (R i).copies (n i)
  have e' : A.character = ∑ i ∈ s, (T i).character := by
    simp only [T, character_copies, e]
  rw [h.of_sum s T ha e']
  exact Finset.prod_congr rfl fun i hi =>
    h.of_nsmul _ _ ((h.stable.sum_iff s T e').mp ha i hi) (character_copies ..)

end IsMultiplicativeOn


namespace IsMultiplicative

variable (h : IsMultiplicative f)
include h

@[to_additive (dont_translate := k G)]
theorem of_sum (s : Finset ι) (R : ι → Artin k G)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    f A = ∏ i ∈ s, f (R i) :=
  h.all.of_sum s R trivial e

@[to_additive (dont_translate := k G)]
theorem directSum [Fintype ι] (R : ι → Artin k G) :
    f (Artin.directSum R) = ∏ i, f (R i) :=
  h.all.directSum R fun _ => trivial

@[to_additive (dont_translate := k G)]
theorem sumOver (s : Finset ι) (R : ι → Artin k G) :
    f (Artin.sumOver s R) = ∏ i ∈ s, f (R i) :=
  h.of_sum s R (character_sumOver ..)

@[to_additive (dont_translate := k G)]
theorem of_nsmul (B : Artin k G) (n : ℕ)
    (e : A.character = n • B.character) :
    f A = f B ^ n :=
  h.all.of_nsmul B n trivial e

@[to_additive (dont_translate := k G)]
theorem copies (A : Artin k G) (n : ℕ) :
    f (A.copies n) = f A ^ n :=
  h.of_nsmul A n (character_copies ..)

@[to_additive (dont_translate := k G)]
theorem of_sum_nsmul (s : Finset ι) (R : ι → Artin k G) (n : ι → ℕ)
    (e : A.character = ∑ i ∈ s, n i • (R i).character) :
    f A = ∏ i ∈ s, f (R i) ^ n i :=
  h.all.of_sum_nsmul s R n trivial e

end IsMultiplicative


variable (A B C)

omit [CompactSpace G] in
theorem isAdditive_dim : IsAdditive (dim : Artin k G → ℕ) :=
  ⟨dim_null, dim_eq_of_character_eq _ _, fun _ _ => dim_prod _ _⟩

theorem isAdditive_pair : IsAdditive A.pair :=
  ⟨pair_null_right A, pair_congr_right A, fun _ _ => pair_prod_right A _ _⟩

theorem isAdditive_mult (i : Irr k G) : IsAdditive (fun A => A.mult i) :=
  i.rep.isAdditive_pair

@[simp] theorem dim_directSum [Fintype ι] (R : ι → Artin k G) :
    dim (directSum R) = ∑ j, dim (R j) :=
  isAdditive_dim.directSum R

@[simp] theorem pair_directSum [Fintype ι] (R : ι → Artin k G) :
    A.pair (directSum R) = ∑ j, A.pair (R j) :=
  A.isAdditive_pair.directSum R

@[simp] theorem mult_directSum [Fintype ι] (R : ι → Artin k G) (i : Irr k G) :
    mult (directSum R) i = ∑ j, mult (R j) i :=
  (isAdditive_mult i).directSum R

@[simp] theorem dim_sumOver (s : Finset ι) (R : ι → Artin k G) :
    dim (sumOver s R) = ∑ j ∈ s, dim (R j) :=
  isAdditive_dim.sumOver s R

@[simp] theorem pair_sumOver (s : Finset ι) (R : ι → Artin k G) :
    A.pair (sumOver s R) = ∑ j ∈ s, A.pair (R j) :=
  A.isAdditive_pair.sumOver s R

@[simp] theorem mult_sumOver (s : Finset ι) (R : ι → Artin k G) (i : Irr k G) :
    mult (sumOver s R) i = ∑ j ∈ s, mult (R j) i :=
  (isAdditive_mult i).sumOver s R

@[simp] theorem dim_copies (n : ℕ) :
    dim (copies B n) = n * dim B :=
  isAdditive_dim.copies B n

@[simp] theorem pair_copies (n : ℕ) :
    A.pair (copies B n) = n * A.pair B :=
  A.isAdditive_pair.copies B n

@[simp] theorem mult_copies (n : ℕ) (i : Irr k G) :
    mult (copies B n) i = n * mult B i :=
  (isAdditive_mult i).copies B n

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.coindEquiv_apply _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.eval_generator_apply _root_.OAI.NumberTheory.Transcendence.Artin.eval_homToCoind_symm _root_.OAI.NumberTheory.Transcendence.Artin.eval_inv_packet _root_.OAI.NumberTheory.Transcendence.Artin.eval_one_generator _root_.OAI.NumberTheory.Transcendence.Artin.eval_rho _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_generator _root_.OAI.NumberTheory.Transcendence.Artin.homFromCoind_symm_packet _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homToCoind_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposition by irreducible constituents

Over algebraically closed characteristic-zero coefficients.
An actual isomorphism is available by applying `isoOfCharacter` to
any of the character formulas and using `directSum`,
`sumOver`, `copies` and their character lemmas.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k] [IsAlgClosed k]

/-- Character decomposition, for any finite set covering the constituents. -/
theorem character_decomp (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    A.character = ∑ i ∈ s, A.mult i • i.character := by
  classical
  let D := sumOver s (fun i => i.rep.copies (A.mult i))
  suffices A.character = D.character by simpa [D] using this
  rw [character_eq_iff]
  intro i
  simp only [D, mult_sumOver, mult_copies, Irr.mult_rep, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split
  · rfl
  next hn =>
    exact Nat.eq_zero_of_not_pos fun hp => hn (h ((A.mem_constituents _).mpr hp))


variable {M : Type*} [CommMonoid M] {f : Artin k G → M} {P : Artin k G → Prop}


@[to_additive (dont_translate := k G) (attr := simp) extendAdditive_rep]
theorem extendMultiplicative_rep (x : Irr k G → M) (i : Irr k G) :
    extendMultiplicative x i.rep = x i := by
  rw [extendMultiplicative_eq i.rep x {i} (by simp)]
  simp

namespace IsMultiplicativeOn

variable {A} (hf : IsMultiplicativeOn P f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (ha : P A) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.of_sum_nsmul s Irr.rep _ ha
    (by simpa only [Irr.character_rep] using (character_decomp A s h))

@[to_additive (dont_translate := k G)]
theorem decomp_finprod (ha : P A) :
    f A = ∏ᶠ i : Irr k G, f i.rep ^ A.mult i :=
  (hf.decomp ha A.constituents le_rfl).trans (extendMultiplicative_eq A _ _ le_rfl).symm

@[to_additive (dont_translate := k G)]
theorem decomp_subtype (ha : P A) (p : Irr k G → Prop)
    (h : ∀ i ∈ A.constituents, ¬ p i → f i.rep = 1) :
    f A = ∏ᶠ i : {i // p i}, f i.val.rep ^ A.mult i.val := by
  rw [hf.decomp_finprod ha]

  refine Eq.symm ((finprod_set_coe_eq_finprod_mem
    (f := fun i : Irr k G => f i.rep ^ A.mult i) {i | p i}).trans ?_)
  rw [finprod_mem_def]
  apply finprod_congr
  intro i
  by_cases hi : i ∈ {i | p i}
  · rw [Set.mulIndicator_of_mem hi]
  rw [Set.mulIndicator_of_notMem hi]
  by_cases he : A.mult i = 0
  · rw [he,pow_zero]
  rw [h i ((A.mem_constituents _).mpr (Nat.pos_of_ne_zero he)) hi, one_pow]

end IsMultiplicativeOn


namespace IsMultiplicative

variable (hf : IsMultiplicative f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (A : Artin k G) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.all.decomp trivial s h

@[to_additive (dont_translate := k G)]
theorem decomp_finprod (A : Artin k G) :
    f A = ∏ᶠ i : Irr k G, f i.rep ^ A.mult i :=
  hf.all.decomp_finprod trivial

@[to_additive (dont_translate := k G)]
theorem ext {g : Artin k G → M} (hg : IsMultiplicative g)
    (h : ∀ i : Irr k G, f i.rep = g i.rep) : f = g := by
  funext A
  rw [hf.decomp_finprod, hg.decomp_finprod]
  simp only [h]

end IsMultiplicative


/-- Recognize an exact sum by lower bounds on distinct constituents. -/
theorem character_eq_sum_nsmul_of_le {ι : Type} [Fintype ι] (R : ι → Artin k G)
    (hr : ∀ i, (R i).Irred) (hi : Function.Injective (fun i => (R i).character))
    (n : ι → ℕ) (hm : ∀ i, n i ≤ (R i).pair A)
    (hd : A.dim ≤ ∑ i, n i * (R i).dim) :
    A.character = ∑ i, n i • (R i).character := by
  classical
  let B := directSum (fun i => (R i).copies (n i))
  suffices B.character = A.character by simpa [B] using this.symm
  rw [← iso_iff]
  apply iso_of_mult_le _ _ _ (by simpa [B] using hd)
  intro j
  simp only [B, pair_directSum, pair_copies, mult, j.irred.pair_eq (hr _)]
  by_cases he : ∃ i, j.rep.character = (R i).character
  · obtain ⟨i,h⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left h, mul_one, pair_congr_left A h]
      exact hm i
    · intro l _ hn
      rw [ite_eq_right (fun e => hn (hi (e.symm.trans h))), mul_zero]
  · push Not at he
    simp only [he, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    exact Nat.zero_le _


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Coind
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction of Artin representations; Frobenius reciprocity

We use the usual coinduction model. Besides the usual right adjunction,
in our open finite-index situation with injective group map
we also give the left adjunction, using the natural extension-by-zero
inside the function model. In particular our inductions include
from open subgroups.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

section Right

theorem pair_coind_right : B.pair (A.coind f ho) = (B.comp f hc).pair A :=
  (A.homToCoind B f ho hc).finrank_eq

end Right


section Generator

include hi in
theorem dim_coind : (A.coind f ho).dim = f.range.index * A.dim := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  rw [dim, (A.coindEquiv f ho hi).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card]
  rfl

end Generator


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_CoindCharacter
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.Irr.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.acts_null _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homPerm_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction of Artin characters

Coset sum formula (also with arbitrary representatives).
Projection formula, transitivity, etc.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

include hi in
theorem character_coind_of_reps {ι : Type} [Fintype ι] (r : ι → H)
    (hr : Function.Bijective (fun i => (r i : H ⧸ f.range))) (h : H) :
    (A.coind f ho).character h =
      ∑ i, Function.extend f A.character 0 ((r i)⁻¹ * h * r i) := by
  rw [character_apply,
    trace_sum_of_resolution _ (fun i => A.packet f ho hi (r i))
      (fun i => A.eval f ho (r i)⁻¹) (A.sum_packet_of_reps f ho hi r hr)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : A.eval f ho (r i)⁻¹ ∘ₗ (A.coind f ho).ρ h ∘ₗ A.packet f ho hi (r i) =
      Function.extend f A.ρ 0 ((r i)⁻¹ * h * r i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eval_rho, eval_packet, eval_generator]
  rw [eq]
  generalize (r i)⁻¹ * h * r i = t
  by_cases e : t ∈ f.range
  · obtain ⟨g,rfl⟩ := e
    rw [hi.extend_apply, hi.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]
    simp


include hi in
theorem character_coind [Fintype (H ⧸ f.range)] (h : H) :
    (A.coind f ho).character h =
      ∑ t : H ⧸ f.range, Function.extend f A.character 0 (t.out⁻¹ * h * t.out) :=
  character_coind_of_reps _ _ _ hi _ (bijective_out f) h

include hi in
theorem character_coind_eq :
    (A.coind f ho).character = induce f ho A.character := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  exact funext (character_coind _ _ _ hi)


section Compact

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

/-- Left reciprocity on characters does not need injectivity. -/
theorem pair_coind : (A.coind f ho).pair B = A.pair (B.comp f hc) := by
  rw [pair_comm, pair_coind_right _ _ _ _ hc, pair_comm]

include hc

theorem character_coind_congr {A A' : Artin k G}
    (e : A.character = A'.character) :
    (A.coind f ho).character = (A'.coind f ho).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hc, pair_coind_right _ _ _ _ hc]
  exact pair_congr_right _ e

omit [CompactSpace G] in
theorem character_prod_coind (A' : Artin k G) :
    ((A.prod A').coind f ho).character =
      (A.coind f ho).character + (A'.coind f ho).character := by
  rw [← character_prod, character_eq_iff]
  intro i
  simp only [mult, pair_prod_right, pair_coind_right _ _ _ _ hc]

theorem isAdditive_character_coind :
    IsAdditive (fun A : Artin k G => (A.coind f ho).character) where
  base := by
    rw [← character_null, character_eq_iff]
    simp [mult, pair_coind_right _ _ _ _ hc]
  congr := character_coind_congr f ho hc
  prod _ _ := character_prod_coind _ f ho hc _


theorem character_tensor_coind :
    ((A.tensor (B.comp f hc)).coind f ho).character =
      ((A.coind f ho).tensor B).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_comm, pair_comm i.rep,
    pair_coind _ _ _ _ hc, pair_tensor, pair_tensor, pair_coind _ _ _ _ hc]
  exact pair_congr_right _ (by ext; simp)

variable {I : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_trans (g : H →* I) (hgo : IsOpenMap g) (hgc : Continuous g) :
    ((A.coind f ho).coind g hgo).character =
      (A.coind (g.comp f) (hgo.comp ho)).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hgc, pair_coind_right _ _ _ _ hc,
    pair_coind_right _ _ _ _ (show Continuous (g.comp f) from hgc.comp hc)]
  rfl

omit hc


theorem character_coind_id :
    (A.coind (MonoidHom.id G) IsOpenMap.id).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ (show Continuous (MonoidHom.id G) from continuous_id)]
  rfl


include hc in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_comp_of_surjective (h : Function.Surjective f) :
    ((B.comp f hc).coind f ho).character = B.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ hc, pair_comp _ _ _ _ h]
  rfl


end Compact

/-- If a normal subgroup already acts trivially, so too after induction. -/
theorem le_ker_coind (N : Subgroup H) [hn : N.Normal]
    (h : N ≤ A.ρ.ker.map f) :
    N ≤ (A.coind f ho).ρ.ker := by
  intro n hx
  change (A.coind f ho).ρ _ = 1
  refine LinearMap.ext fun x => A.eval_ext f ho fun t => ?_
  obtain ⟨g,hg,e⟩ := h (hn.conj_mem n hx t)
  change A.ρ g = 1 at hg
  rw [eval_rho, show t*n = f g * t by rw [e,inv_mul_cancel_right], eval_mul,hg]
  rfl


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Open
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction from open subgroups

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
  (ho : IsOpen (H : Set G)) (W : Artin k H)

@[simp] theorem dim_fromOpen :
    (W.fromOpen ho).dim = H.index * W.dim := by
  simpa using W.dim_coind H.subtype ho.isOpenMap_subtype_val H.subtype_injective

@[simp] theorem dim_perm : (perm k ho).dim = H.index := by simp [perm]

theorem pair_perm :
    (perm k ho).pair A = Module.finrank k (A.restrict H).ρ.invariants :=
  (A.homPerm ho).finrank_eq

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem invariants_restrict_of_le_ker (h : H ≤ A.ρ.ker) :
    (A.restrict H).ρ.invariants = ⊤ := by
  apply top_unique
  intro x _ g
  exact DFunLike.congr_fun (show A.ρ g = 1 from h g.prop) x

theorem pair_perm_of_le_ker (h : H ≤ A.ρ.ker) :
    (perm k ho).pair A = A.dim := by
  rw [pair_perm, invariants_restrict_of_le_ker A h, finrank_top]
  rfl


open scoped Classical in
theorem character_fromOpen_of_reps {ι : Type} [Fintype ι] (r : ι → G)
    (hr : Function.Bijective (fun i => (r i : G ⧸ H))) (g : G) :
    (W.fromOpen ho).character g =
      ∑ i, if h : (r i)⁻¹ * g * r i ∈ H then W.character ⟨_,h⟩ else 0 := by
  have he : Function.Bijective (fun i => (r i : G ⧸ H.subtype.range)) := by
    rwa [Subgroup.range_subtype]
  erw [fromOpen, W.character_coind_of_reps _ _ H.subtype_injective r he]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h =>
    exact H.subtype_injective.extend_apply W.character 0 ⟨_,h⟩
  next h =>
    have : (r i)⁻¹ * g * r i ∉ H.subtype.range := by simpa using h
    exact Function.extend_apply' _ _ _ this

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem fixes_coset_iff (t : G ⧸ H) (g : G) :
    g • t = t ↔ t.out⁻¹ * g * t.out ∈ H := by
  have e : t = g • t ↔
      (t.out : G ⧸ H) = g • (t.out : G ⧸ H) := by
    rw [show (t.out : G ⧸ H) = t from t.out_eq]
  rw [eq_comm, e, mul_assoc]
  exact QuotientGroup.eq


open scoped Classical in
theorem character_fromOpen [Fintype (G ⧸ H)] (g : G) :
    (W.fromOpen ho).character g =
      ∑ t : G ⧸ H, if h : t.out⁻¹ * g * t.out ∈ H then W.character ⟨_,h⟩ else 0 := by
  exact character_fromOpen_of_reps _ _ _ (by
    rw [show (fun t : G ⧸ H => (t.out : G ⧸ H)) = id from funext Quotient.out_eq]
    exact Function.bijective_id) g

theorem character_perm (g : G) :
    (perm k ho).character g = Nat.card {t : G ⧸ H // g • t = t} := by
  classical
  have := H.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ H)
  rw [perm, character_fromOpen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [← fixes_coset_iff]


theorem le_ker_fromOpen (N : Subgroup G) [N.Normal] (hn : N ≤ H)
    (hw : N.subgroupOf H ≤ W.ρ.ker) :
    N ≤ (W.fromOpen ho).ρ.ker :=
  W.le_ker_coind _ _ N (fun x hx => ⟨⟨x,hn hx⟩,hw hx,rfl⟩)

theorem le_ker_perm (N : Subgroup G) [N.Normal] (hn : N ≤ H) :
    N ≤ (perm k ho).ρ.ker :=
  le_ker_fromOpen ho _ N hn (fun _ _ => rfl)

/-- Constituents of the permutation representation of an open normal subgroup. -/
theorem mem_constituents_perm [CharZero k] [H.Normal] (i : Irr k G) :
    i ∈ (perm k ho).constituents ↔ H ≤ i.rep.ρ.ker := by
  rw [mem_constituents]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := ((perm k ho).mult_pos_iff _).mp h
    exact (le_ker_perm ho H le_rfl).trans (ker_le_of_injective f hf)
  · intro h
    rw [mult,pair_comm,pair_perm_of_le_ker _ _ h]
    exact i.irred.dim_pos


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Scalars
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.acts_null _root_.OAI.NumberTheory.Transcendence.Artin.acts_one _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_null _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin representations and extension of scalars

Between algebraically closed characteristic-zero fields, bijection on
irreducibles. In fact we don't need algebraic closedness on the target.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] (L : Type) [Field L] [Algebra k L]

theorem character_perm_baseChange [CompactSpace G]
    {H : Subgroup G} (ho : IsOpen (H : Set G)) :
    ((perm k ho).baseChange L).character = (perm L ho).character := by
  ext
  rw [character_baseChange,character_perm,character_perm,map_natCast]

variable [CompactSpace G] [CharZero L]

@[simp] theorem invariants_baseChange :
    Module.finrank L (A.baseChange L).ρ.invariants = Module.finrank k A.ρ.invariants := by
  rw [← pair_triv, ← pair_triv, ← pair_baseChange _ A L]
  exact pair_congr_left _ (by ext; simp)


omit [CompactSpace G] [CharZero L] in
variable (k G) in
theorem isAdditive_baseChange :
    IsAdditive (fun A : Artin k G => (A.baseChange L).character) where
  base := by ext; simp
  congr e := (character_baseChange_eq ..).mpr e
  prod _ _ := by ext; simp

omit [CompactSpace G] [CharZero L] in
variable (k) {L} in
@[to_additive (dont_translate := k L G)]
theorem IsMultiplicative.compBaseChange {M : Type*} [CommMonoid M]
    {p : Artin L G → M} (h : IsMultiplicative p) :
    IsMultiplicative (fun A : Artin k G => p (A.baseChange L)) where
  base := by
    rw [← h.base]
    exact h.congr ((isAdditive_baseChange k G L).base.trans character_null.symm)
  congr e := h.congr ((character_baseChange_eq ..).mpr e)
  prod A B := by
    rw [← h.prod]
    apply h.congr
    rw [character_prod]
    exact (isAdditive_baseChange k G L).prod A B

variable [IsAlgClosed k]

variable [CharZero k]

/-- No new constituents in a scalar extension. -/
theorem constituents_baseChange [DecidableEq (Irr L G)] :
    (A.baseChange L).constituents = A.constituents.image (Irr.baseChange L) := by
  ext j
  rw [Finset.mem_image]
  constructor
  · intro h
    rw [mem_constituents] at h
    by_contra! hn
    have add := (isAdditive_mult j).compBaseChange k
    refine h.ne' ((add.decomp A A.constituents le_rfl).trans ?_)
    apply Finset.sum_eq_zero
    intro i hi
    have e : (i.rep.baseChange L).mult j = 0 := by
      refine Nat.eq_zero_of_not_pos fun hp => hn i hi ?_
      exact Irr.ext (((i.irred.baseChange L).mult_pos_iff j).mp hp).symm
    rw [e,smul_zero]
  · rintro ⟨i,hi,rfl⟩
    simpa using hi

/-- Surjectivity follows by considering permuted cosets of a kernel. -/
theorem Irr.baseChange_surjective :
    Function.Surjective (Irr.baseChange L : Irr k G → Irr L G) := by
  classical
  intro j
  have h := (mem_constituents_perm j.rep.isOpen_ker j).mpr le_rfl

  rw [← constituents_congr (character_perm_baseChange (k := k) L j.rep.isOpen_ker),
    constituents_baseChange, Finset.mem_image] at h
  exact ⟨_,h.choose_spec.2⟩


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Char
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

variable (χ : Char G)

variable [IsTopologicalGroup G]

lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr

lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]

lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero

end Char

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_ScalarAction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions and kernels

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

namespace Acts

variable {A B} {g : G} {c d : k}

lemma apply (h : A.Acts g c) (x : A.V) : A.ρ g x = c • x := by rw [h]; rfl

lemma character (h : A.Acts g c) : A.character g = c * A.dim := by
  rw [character_apply, h, map_smul, LinearMap.trace_one]; rfl

lemma mul_character (h : A.Acts g c) (t : G) : A.character (g*t) = c * A.character t := by
  rw [character_apply, map_mul, h, smul_mul_assoc, one_mul, map_smul]; rfl

end Acts

theorem acts_iff {g : G} {c : k} :
    A.Acts g c ↔ ∀ x, A.ρ g x = c • x :=
  ⟨fun h => h.apply, fun h => LinearMap.ext h⟩

variable {A B} in
theorem ker_congr [IsTopologicalGroup G] [CompactSpace G] [CharZero k]
    (h : A.character = B.character) : A.ρ.ker = B.ρ.ker :=
  ker_iso (isoOfCharacter h)


theorem acts_of_dim_one (h : A.dim = 1) (g : G) : A.Acts g (A.character g) := by
  have := A.dim_pos_iff.mp (by omega)
  have e : Module.finrank k (Module.End k A.V) = 1 :=
    (Module.finrank_linearMap k k A.V A.V).trans (by change A.dim * A.dim = 1; rw [h, mul_one])
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp e (A.ρ g)
  have ha : A.Acts g c := hc.symm
  rw [ha.character, h, Nat.cast_one, mul_one]; exact ha


namespace Irred

variable {A}


variable [IsAlgClosed k]


theorem exists_acts (h : A.Irred) {g : G} (hg : ∀ t, Commute (A.ρ g) (A.ρ t)) :
    ∃ c : k, A.Acts g c := by
  let f : A.Hom A := ⟨A.ρ g, fun t => hg t⟩
  obtain ⟨c,hc⟩ := h.scalar f
  exact ⟨c, congrArg IntertwiningMap.toLinearMap hc⟩

theorem exists_acts_center (h : A.Irred) {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ c : k, A.Acts g c :=
  h.exists_acts (fun t => Commute.map ((Subgroup.mem_center_iff.mp hg t).symm) A.ρ)

theorem dim_of_rho_comm (h : A.Irred) (hc : ∀ g t, Commute (A.ρ g) (A.ρ t)) :
    A.dim = 1 := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  let W : Subrepresentation A.ρ :=
    ⟨Submodule.span k {x}, fun g y hy => by
      obtain ⟨c,hc⟩ := h.exists_acts (hc g)
      rw [hc.apply]
      exact Submodule.smul_mem _ _ hy⟩
  obtain hb|ht := (A.irred_iff.mp h).2 W
  · exact (hx (Submodule.span_singleton_eq_bot.mp hb)).elim
  · exact (finrank_eq_one_iff_of_nonzero x hx).mpr ht

theorem dim_of_commutator_le (h : A.Irred) (hc : commutator G ≤ A.ρ.ker) : A.dim = 1 := by
  apply h.dim_of_rho_comm
  intro g t
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, MonoidHom.eq_iff]
  apply hc
  nth_rw 2 [← inv_inv g]
  nth_rw 2 [← inv_inv t]
  rw [mul_inv_rev, ← mul_assoc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Irred

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Line
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Lines and eigenspaces

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Arith

variable {G : Type} [Group G] [TopologicalSpace G]

namespace Artin

variable (A : Artin qbar G) (χ : CFT.Char G)

/-- One-dimensional representations are characters. -/
theorem exists_char (h : A.dim = 1) : ∃ χ : CFT.Char G, A.character = χ := by
  let χ : G →* qbar := {
    toFun := A.character
    map_one' := by rw [character_one, h, Nat.cast_one]
    map_mul' := fun g t => (A.acts_of_dim_one h g).mul_character t
  }
  refine ⟨⟨χ, ?_⟩, rfl⟩
  convert A.isOpen_ker using 1
  all_goals try with_reducible_and_instances rfl
  ext g
  change A.character g = 1 ↔ g ∈ A.ρ.ker
  rw [← acts_one]
  exact ⟨fun he => he ▸ A.acts_of_dim_one h g,
    fun he => by rw [he.character, h, Nat.cast_one, one_mul]⟩

theorem exists_toArtin (h : A.dim = 1) :
    ∃ χ : CFT.Char G, A.character = χ.toArtin.character := by
  simpa only [CFT.Char.toArtin_character] using A.exists_char h


theorem pair_char :
    χ.toArtin.pair A = Module.finrank qbar (A.weight χ) :=
  (A.homWeight χ).finrank_eq

theorem weight_independent {ι : Type*} (c : ι → CFT.Char G) (hc : Function.Injective c)
    (x : ι → A.V) (s : Finset ι) (hx : ∀ i ∈ s, x i ∈ A.weight (c i))
    (he : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  have hl : LinearIndependent qbar (fun i => (c i : G → qbar)) :=
    (linearIndependent_monoidHom G qbar).comp (CFT.Char.toMonoidHom ∘ c)
      (CFT.Char.injective_toMonoidHom.comp hc)
  intro i hi
  refine (Module.forall_dual_apply_eq_zero_iff qbar _).mp fun f =>
    linearIndependent_iff'.mp hl s (fun j => f (x j)) ?_ i hi
  funext g
  rw [Finset.sum_apply, Pi.zero_apply]
  calc
    _ = ∑ j ∈ s, f (A.ρ g (x j)) := Finset.sum_congr rfl fun j hj => by
      rw [hx j hj g, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = 0 := by rw [← map_sum, ← map_sum, he, map_zero, map_zero]

end Artin

namespace Arith.CFT.Char

variable (χ ψ : CFT.Char G)

theorem acts (g : G) : χ.toArtin.Acts g (χ g) := rfl

instance toArtin_irred : χ.toArtin.Irred :=
  Artin.irred_of_dim_one _ χ.toArtin_dim

end Arith.CFT.Char

namespace Artin

variable [IsTopologicalGroup G] [CompactSpace G] (A : Artin qbar G)

theorem exists_pair_char_pos [IsMulCommutative G] (hp : 0 < A.dim) :
    ∃ χ : CFT.Char G, 0 < χ.toArtin.pair A := by
  obtain ⟨B,h,f,hf⟩ := A.exists_irred hp
  obtain ⟨χ,hχ⟩ := B.exists_toArtin h.dim_of_comm
  exact ⟨χ, by rw [← pair_congr_left A hχ]; exact h.pair_pos_iff.mpr ⟨f,hf⟩⟩

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative Galois groups

Group-centric wrappers for extensions of algebraic subfields of the
complex numbers. For `K ≤ L` and `(GKrel K L).Normal`, use
`GK K ⧸ GKrel K L` to reason about the relative group; to access
the natural action on the bigger field turn on `letI := incAlg h`
and use `galRelEquiv`.
-/

section
noncomputable section


namespace OAI.NumberTheory.Transcendence

open IntermediateField Topology

variable {K L M : IntermediateField ℚ ℂ}

lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_GaloisAPI
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois induction and parity

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField

variable {K L F : IntermediateField ℚ ℂ}

theorem injective_inclusion_GK (h : K ≤ L) : Function.Injective (inclusion_GK h) :=
  Subgroup.inclusion_injective _

theorem range_inclusion_GK (h : K ≤ L) : (inclusion_GK h).range = GKrel K L := by
  ext g; exact ⟨fun ⟨t,e⟩ => e ▸ t.prop, fun hg => ⟨⟨g,hg⟩,rfl⟩⟩

theorem Arith.CFT.GalChar.toArtin_baseChange (χ : CFT.GalChar K) (h : K ≤ L) :
    (χ.baseChange h).toArtin = χ.toArtin.res h := rfl

namespace Artin

variable {k : Type} [Field k]

section Ind

variable [NumberField L] (A A' : Artin k (GK L)) (B : Artin k (GK K)) (h : K ≤ L)

theorem dim_ind [NumberField K] : letI := incAlg h
    (A.ind h).dim = Module.finrank K L * A.dim := by
  let := incAlg h
  rw [ind, dim_coind _ _ _ (injective_inclusion_GK h), range_inclusion_GK, index_GKrel h]

theorem pair_ind_right : B.pair (A.ind h) = (B.res h).pair A :=
  (A.homToInd B h).finrank_eq

theorem character_ind_eq :
    (A.ind h).character = induce _ (isOpenMap_inclusion_GK h) A.character :=
  character_coind_eq _ _ _ (injective_inclusion_GK h)


variable {A A'} in
theorem character_ind_congr (e : A.character = A'.character) :
    (A.ind h).character = (A'.ind h).character := by
  rw [character_ind_eq, character_ind_eq, e]

variable [CharZero k]

theorem character_ind_refl : (A.ind le_rfl).character = A.character :=
  character_coind_id A

theorem character_tensor_ind :
    ((A.tensor (B.res h)).ind h).character = ((A.ind h).tensor B).character :=
  character_tensor_coind _ _ _ _ (continuous_inclusion_GK h)


end Ind

/-- If a character extends the full number of ways, induction is their sum. -/
theorem character_ind_sum
    [NumberField K] [NumberField L] (h : K ≤ L)
    {ι : Type} [Fintype ι] (χ : ι → CFT.GalChar K) (θ : CFT.GalChar L)
    (hχ : ∀ i, (χ i).baseChange h = θ)
    (hi : Function.Injective χ)
    (hd : letI := incAlg h; Fintype.card ι = Module.finrank K L) :
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar) := by
  let := incAlg h
  rw [character_eq_sum_nsmul_of_le _ (fun i => (χ i).toArtin)
    (fun i => (χ i).toArtin_irred) _ (fun _ => 1)]
  · simp
  · intro i
    rw [pair_ind_right, ← CFT.GalChar.toArtin_baseChange, hχ, θ.toArtin_irred.pair_self]
  · rw [dim_ind]
    simp [hd]
  · exact fun i j he => hi ((CFT.Char.character_toArtin_inj ..).mp he)

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Adic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetW _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic of normed fields

For an ultrametric normed field, we show that the topology on its valuation ring is adic
(for the ideal generated by any element of norm strictly between 0 and 1). We develop
some Hensel, integrality, DVR and residue APIs.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped instances, e.g. finite-module and
residue algebraicity results; see `Local.Basic`. A reminder about a Mathlib diamond:
when specializing an extension of residue fields `res K → res L` to the self-case,
the quotient `algebraMap` won't be defeq to the identity. Avoid this specialization,
or use `mapRes`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

/-! ### Adic topology -/

variable (p : ℕ) [Fact p.Prime]

/-! ### Integrality -/

/-! ### Residue and rank -/

section Orthogonal

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))

include hx

variable [FiniteDimensional K L]

omit hx
variable (K L)

theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank

end Orthogonal

section Residue

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

open IntermediateField

open Polynomial

/-- Monic polynomials on the integers in an algebraically closed normed field split there. -/
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩

instance instIsAlgClosedRes [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'

theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩

instance (priority := 100) instHenselianLocalRingSubtypeMemValuationSubringIntegersOfIsAlgClosed [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx

/-! ### Effect of a dense embedding -/

end Residue

/-! ### Discreteness and the unramified norm condition -/

/-! ### Root lifting -/

section Hensel

variable {R : Type*} [CommRing R] [IsLocalRing R]

open Polynomial

/-- In a local ring, a simple residue root has at most one lift. -/
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu

lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))

end Hensel

section Lift

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

open Polynomial

lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out (1-1) (2-1) rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu

lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h

end Lift

section Padic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]

variable {p}

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])

lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this

variable (p)

lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)

lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩

end Padic

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Frob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inertia and Frobenius

We prove existence of geometric Frobenius and the fact that it
generates the decomposition group modulo inertia. The key input
is surjectivity onto the residue Galois group, via lifting roots
of unity and infinite Galois theory; we also compute the index
after passage to the residue Galois group.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


/-! ### Residue action -/

variable (p : ℕ) [Fact p.Prime]

@[fun_prop]
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x

theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl

-- Cache to avoid potentially expensive topology instance searches.
scoped instance instT2SpaceResidueGal : T2Space (ResidueGal p) := krullTopology_t2

scoped instance instIsAlgClosureResPadicQpbar : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩

scoped instance instIsGaloisResPadicQpbar : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩

variable {p}

theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl

variable (F : IntermediateField ℚ_[p] (Qpbar p))

theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl

theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩

theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm

theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq

variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos

variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩

theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]

/-! ### Frobenius existence -/

theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)

theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩

/-! ### Frobenius generation -/

open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x

variable {K ι}

/-- Frobenius together with inertia topologically generates the
local Galois group: a closed subgroup containing both also contains
that group. -/
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h

theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩

theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩

theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')

/-! ### Changing Frobenius at a fixed place -/

theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩

variable {ι' : qbar →+* Qpbar p}

/-! ### Base change -/

/-! ### Inertia index -/

theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz

theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]

section
variable (K) [NumberField K] (ι)

theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]

theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]

theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]

variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]

theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]

end

/-! ### Good primes -/

open NumberField

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_PointedFrob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conjugacy and pointed Frobenius
Specify `arithFrobAt`; generation; conjugacy package allowing a change of
point above a given place.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith

open Local

variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩

namespace Local.IsGeoFrobK

variable {g : GK K} (h : IsGeoFrobK K ι g)
include h

lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl

lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]

lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg

end Local.IsGeoFrobK

variable [NumberField K]

theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK

variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm

namespace ConjFrob

variable {σ : GK K} (h : ConjFrob ι κ σ)
include h

omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]

omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]

lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]

private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt

lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩


end ConjFrob

omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))

variable (ι)

lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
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

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

namespace Place

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Rank
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gross ranks

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable (H : Subgroup G)

theorem invariants_rank :
    Module.finrank k (A.invariants H) = (triv k H).pair (A.restrict H) :=
  (pair_triv (A.restrict H)).symm


theorem invariants_top_iff : A.invariants H = ⊤ ↔ H ≤ A.ρ.ker := by
  refine ⟨fun he g hg => LinearMap.ext fun x =>
    (A.mem_invariants _).mp (he.symm ▸ Submodule.mem_top) g hg,
    fun h => invariants_restrict_of_le_ker A h⟩

variable [IsTopologicalGroup G] [CompactSpace H] [CharZero k]

theorem isAdditive_invariants :
    IsAdditive (fun A : Artin k G => Module.finrank k (A.invariants H)) where
  base := by rw [invariants_rank]; exact pair_null_right _
  congr e := by
    rw [invariants_rank, invariants_rank]
    exact pair_congr_right _ (by ext; simp [e])
  prod A B := by
    rw [invariants_rank, invariants_rank, invariants_rank]
    exact pair_prod_right _ (A.restrict H) (B.restrict H)

theorem invariants_rank_baseChange (L : Type) [Field L] [Algebra k L] :
    Module.finrank L ((A.baseChange L).invariants H) = Module.finrank k (A.invariants H) :=
  letI : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  invariants_baseChange (A.restrict H) L

end

open Arith Local

variable {k : Type} [Field k] {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin k (GK K)) (v : FinPlace K) (p : ℕ)

theorem localRank_finPlace {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank k (A.invariants (decompAt K ι)) :=
  let ⟨_,h⟩ := conjFrob_pointAt K ι
  (A.invariantsConj _ h.decomp).finrank_eq.symm


variable [CharZero k]

theorem isAdditive_localRank : IsAdditive (fun A : Artin k (GK K) => A.localRank v) :=
  isAdditive_invariants _

@[simp] theorem localRank_null : (null k (GK K)).localRank v = 0 :=
  (isAdditive_localRank v).base

@[simp] theorem localRank_prod :
    (A.prod B).localRank v = A.localRank v + B.localRank v := (isAdditive_localRank v).prod A B

@[simp] theorem localRank_baseChange (L : Type) [Field L] [Algebra k L] :
    (A.baseChange L).localRank v = A.localRank v := A.invariants_rank_baseChange _ _

variable {A B} in
theorem localRank_congr (h : A.character = B.character) :
    A.localRank v = B.localRank v := (isAdditive_localRank v).congr h

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_ArtinScalars
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euler polynomials under change of coefficients

Pass from a complex representation to an algebraic model over Qbar,
and compare Euler polynomials on inertia-invariants in this model
with their counterparts on the original representation.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin
open Polynomial

variable {k K G : Type} [Field k] [Field K] [Algebra k K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CharZero k] [CharZero K]

variable (k) in
/-- Descend the character of an Artin representation to a model over the smaller field. -/
theorem exists_character_model [CompactSpace G] [IsAlgClosed k] (B : Artin K G) :
    ∃ A : Artin k G, (A.baseChange K).character = B.character := by
  induction B using Artin.induction_on with
  | zero => exact ⟨.null _ _, (isAdditive_baseChange k G K).base.trans character_null.symm⟩
  | irred B hB =>
    obtain ⟨i, h⟩ := Irr.baseChange_surjective (k := k) K (Irr.ofRep _ hB)
    exact ⟨i.rep, congrArg Irr.character h⟩
  | prod B C hB hC =>
    obtain ⟨A, e⟩ := hB
    obtain ⟨D, e'⟩ := hC
    refine ⟨A.prod D, ((isAdditive_baseChange k G K).prod A D).trans ?_⟩
    rw [e, e', character_prod]
  | iso B C i hB =>
    obtain ⟨A, e⟩ := hB
    exact ⟨A, e.trans (character_iso _ _ i)⟩

variable [CompactSpace G] {A : Artin k G} {B : Artin K G}

open scoped TensorProduct in
/-- Compatibility of Euler polynomials with a model.

We identify the invariant spaces by base change, intertwining the operators. -/
theorem map_eulerWith
    (h : (A.baseChange K).character = B.character)
    (H : Subgroup G) [CompactSpace H] (g : G) (hg : g ∈ Subgroup.normalizer H) :
    (A.eulerWith H g hg).map (algebraMap k K) = B.eulerWith H g hg := by
  obtain ⟨e⟩ := (iso_iff _ _).mpr h
  let i := (A.invariants H).subtype
  let F : K ⊗[k] (A.invariants H) →ₗ[K] B.V :=
    e.toLinearMap ∘ₗ i.baseChange K
  have equivariant (a : G) :
      B.ρ a ∘ₗ F = e.toLinearMap ∘ₗ (A.ρ a ∘ₗ i).baseChange K := by
    rw [LinearMap.baseChange_comp]
    unfold F
    rw [← LinearMap.comp_assoc, ← e.isIntertwining' a, LinearMap.comp_assoc]
    rfl
  have hF (x) : F x ∈ B.invariants H := by
    rw [mem_invariants]
    intro a ha
    have hid : A.ρ a ∘ₗ i = i :=
      LinearMap.ext fun y => (A.mem_invariants _).mp y.prop a ha
    rw [← LinearMap.comp_apply, equivariant a, hid]
  let f := F.codRestrict _ hF
  have inj : Function.Injective f := by
    have : Function.Injective F :=
      e.toLinearEquiv.injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective)
    exact fun _ _ he => this (congrArg Subtype.val he)
  have surj : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    rw [Module.finrank_baseChange, ← A.invariants_rank_baseChange H K]
    exact (isAdditive_invariants H).congr h
  let t := LinearEquiv.ofBijective f ⟨inj, surj⟩
  have hc :
      B.onInvariants H g hg = t.conj ((A.onInvariants H g hg).baseChange K) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      t.symm_apply_apply]
    apply Subtype.ext
    change (B.ρ g ∘ₗ F) x = _
    rw [equivariant g, show A.ρ g ∘ₗ i = i ∘ₗ A.onInvariants H g hg from rfl,
      LinearMap.baseChange_comp]
    rfl
  rw [eulerWith, eulerWith, hc, t.charpoly_conj, LinearMap.charpoly_baseChange]
  ext
  rw [coeff_map, coeff_reverse, coeff_reverse, natDegree_map, coeff_map]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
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

lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]

lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val

lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')

lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm

@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)

variable {v} {w : FinPlace L} {i : K →+* L}

lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal

omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)

lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq («over» (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..

lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]

lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]

lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]

lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this

@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v

end FinPlace

namespace Place

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl

end Place

namespace FinPlace

open Place

variable (i : K →+* L) (v : FinPlace K)

instance instNonemptyAbove : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_FinitePlace
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport finite places along isomorphisms -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

theorem finPlaceEquiv_apply (e : K ≃+* L) (v : FinPlace L) :
    finPlaceEquiv e v = v.comap e.toRingHom := rfl

@[simp]
theorem absNorm_finPlaceEquiv (e : K ≃+* L) (v : FinPlace L) :
    (finPlaceEquiv e v).asIdeal.absNorm = v.asIdeal.absNorm := by
  conv_rhs => rw [FinPlace.absNorm_relF (show v.comap e.toRingHom = finPlaceEquiv e v from rfl)]
  rw [FinPlace.relF_equiv, pow_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Galois extension transport

Rename a finite Galois extension across field isomorphisms, matching
places, inertia and arithmetic Frobenius. In particular this lets us
move external Artin data to subfields of ℂ without changing Euler factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence.Arith

variable (k l K L : Type) [Field k] [Field l] [Field K] [Field L]
  [Algebra k l] [Algebra K L]

namespace Square

variable {k l K L} (e : Square k l K L)

theorem gal_apply_top (g : Gal(l/k)) (x : l) :
    e.gal g (e.top x) = e.top (g x) := by
  change e.top (g (e.top.symm (e.top x))) = _
  rw [RingEquiv.symm_apply_apply]

variable [NumberField k] [NumberField l] [NumberField K] [NumberField L]

theorem below (w : FinPlace L) :
    (finPlaceEquiv e.top w).comap (algebraMap k l) =
      finPlaceEquiv e.bot (w.comap (algebraMap K L)) := by
  rw [finPlaceEquiv_apply, finPlaceEquiv_apply, ← FinPlace.comap_comp, ← e.comm,
    FinPlace.comap_comp]

open RingOfIntegers

omit [NumberField k] [NumberField K] in
private theorem congruence (w : FinPlace L) (g : Gal(l/k)) (n : ℕ) :
    (∀ x : 𝓞 l, g • x - x ^ n ∈ (finPlaceEquiv e.top w).asIdeal) ↔
    (∀ x : 𝓞 L, e.gal g • x - x ^ n ∈ w.asIdeal) := by
  let f := mapRingEquiv e.top
  rw [f.surjective.forall]
  refine forall_congr' fun x => ?_
  change f (g • x - x ^ n) ∈ w.asIdeal ↔ _
  rw [map_sub, map_pow, show e.gal g • f x = f (g • x) from Subtype.ext (gal_apply_top ..)]

theorem frob [IsGalois k l] [IsGalois K L] (w : FinPlace L) (g : Gal(l/k)) :
    IsArithFrobAt (𝓞 k) g (finPlaceEquiv e.top w).asIdeal ↔
    IsArithFrobAt (𝓞 K) (e.gal g) w.asIdeal := by
  change (∀ x : 𝓞 l,
      g • x - x ^ ((finPlaceEquiv e.top w).comap
        (algebraMap k l)).asIdeal.absNorm ∈ (finPlaceEquiv e.top w).asIdeal) ↔ _
  rw [congruence, below, absNorm_finPlaceEquiv]
  rfl

omit [NumberField k] [NumberField K] in
theorem inertia (w : FinPlace L) :
    ((finPlaceEquiv e.top w).asIdeal.inertia Gal(l/k)).map e.gal.toMonoidHom =
      w.asIdeal.inertia Gal(L/K) := by
  ext g
  obtain ⟨g, rfl⟩ := e.gal.surjective g
  change e.gal.toMonoidHom g ∈ _ ↔ _
  rw [Subgroup.mem_map_iff_mem e.gal.injective]
  simpa only [pow_one] using! (e.congruence w g 1)

end Square

open OAI.NumberTheory.Transcendence

/-- Realize both fields (and the embedding) in ℂ. -/
theorem exists_square [NumberField K] [NumberField L] [IsGalois K L] :
    ∃ (k l : IntermediateField ℚ ℂ) (h : k ≤ l),
      NumberField k ∧ NumberField l ∧
      letI := incAlg h
      IsGalois k l ∧ Nonempty (Square k l K L) := by
  let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let g := f.comp (IsScalarTower.toAlgHom ℚ K L)
  let k := g.fieldRange
  let l := f.fieldRange
  have h : k ≤ l := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩
  let a : K ≃+* k := g.equivFieldRange.toRingEquiv
  let b : L ≃+* l := f.equivFieldRange.toRingEquiv
  let := incAlg h
  refine ⟨k, l, h, of_ringEquiv _ _ a, of_ringEquiv _ _ b, ?_, ⟨a.symm, b.symm, ?_⟩⟩
  · exact IsGalois.of_equiv_equiv (f := a) (g := b) rfl
  · ext x
    apply b.injective
    change algebraMap k l (a (a.symm _)) = b (b.symm _)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

variable (v : Place K)

lemma toAdele_injective : Function.Injective (toAdele (K := K)) :=
  Units.val_injective.comp unitsEquiv.injective

end Idele

/-! ### Topology -/

namespace RProd

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}

open RestrictedProduct

lemma secondCountable [Countable ι] [∀ i, SecondCountableTopology (X i)]
    (ha : ∀ i, IsOpen (A i)) : SecondCountableTopology (Πʳ i, [X i, A i]) := by
  have h (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by simp
  let U (s : Finset ι) := Set.range (inclusion X A (h s))
  have (s : Finset ι) : SecondCountableTopology (U s) :=
    letI : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.isInducing.secondCountableTopology
    (isEmbedding_inclusion_principal (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (isOpenEmbedding_inclusion_principal ha (h s)).isOpen_range)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine Set.mem_iUnion.mpr ⟨hx.toFinset, exists_inclusion_eq_of_eventually _ _ _ (fun i hi => ?_)⟩
  exact of_not_not (fun he => hi (hx.mem_toFinset.mpr he))

end RProd

namespace Adele

instance instSecondCountableTopology : SecondCountableTopology (Adele K) :=
  RProd.secondCountable Place.isOpen_subring

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Adele K} {x : Adele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subring :=
  RProd.tendsto_iff Place.isOpen_subring

end Adele

namespace Idele

instance instSecondCountableTopology : SecondCountableTopology (Idele K) :=
  RProd.secondCountable Place.isOpen_subgroup

lemma continuous_toAdele : Continuous (toAdele (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨hc, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  exact Adele.tendsto_iff.mpr
    ⟨fun v => (Units.continuous_val.tendsto _).comp (hc v),
      S, hs, he.mono fun y hy v hv => (hy v hv).1⟩

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

namespace Hecke

variable {K} (ψ : Hecke K)

lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant

@[fun_prop] lemma continuous : Continuous ψ := ψ.locallyConstant.continuous

lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl

lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp

open Place

section
variable {ψ} {v : FinPlace K}

lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]

lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := ite_eq_left h

lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp

lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]

lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]

end

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_L
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]

lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

end CFT.Hecke

namespace CFT.Hecke

variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))

lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _

lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S

lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf

lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)

lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt

lemma L_meromorphicOn : MeromorphicOn (ψ.L S) univ :=
  fun s _ => ψ.L_meromorphicAt S s

lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs

lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs

lemma L_excision (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  ψ.L_properties.excise S s

lemma L_analyticAt {s} (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s :=
  ψ.L_properties.analytic S s h

lemma L_ne_zero {s : ℂ} (hs : 1 < s.re) : ψ.L S s ≠ 0 :=
  ψ.L_properties.ne S s hs

lemma eulerDen_ne_zero (v) {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen v s ≠ 0 :=
  ψ.L_properties.den_ne v s hs

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Field
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The field cut out by a character
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

namespace Char


variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))

lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_FieldLocal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of pointed primes and relative Galois theory

For an inclusion of number fields, relate the finite indices in
the pointed decomposition/inertia groups to relative local field
degrees and ramification indices. For Galois inclusions identify
the image of the decomposition group with the stabilizer.

Apply to kernel fields to compute the split and unramified places.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Local


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over (comap_finPlace ι h))

lemma Local.relIndex_localInertia_eq :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [relIndex_localInertia_of_le ι h, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)

lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι

lemma relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact relIndex_localInertia_eq h ι

variable [(GKrel K L).Normal]

lemma card_map_restrictRel_decompAt :
    Nat.card ((decompAt K ι).map (restrictRel h)) = (finPlace L ι).place.relDeg (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_decompAt h]

lemma card_map_restrictRel_inertiaAt :
    Nat.card ((inertiaAt K ι).map (restrictRel h)) = (finPlace L ι).relE (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_inertiaAt h]

lemma map_restrictRel_decompAt :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) = MulAction.stabilizer Gal(L/K) (finPlace L ι).place := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_iff]
    apply Place.ext
    intro x
    rw [Place.abv_comap]
    change (finPlace L ι).abv (restrictRel h σ x) = (finPlace L ι).abv x
    rw [abv_finPlace, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x))‖ = _
    rw [inclAlg_restrictRel]
    exact (mem_range_resK ..).mp hσ _
  · rw [Place.card_stabilizer, card_map_restrictRel_decompAt]
    exact le_rfl

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_GlobalPlace
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of the algebraic closure

When working at p-adic places of the algebraic closure, we usually use
embeddings. Here we make explicit the relation with normalized
absolute values, decomposition and inertia groups.

Normalization: value `1/p` at `p`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable {p : ℕ} [Fact p.Prime]

variable (ι : qbar →+* Qpbar p)

/-- Under `resQ` (which is injective with range exactly the
decomposition group by `resQ_injective`, `mem_range_resQ`),
inertia agrees precisely with inertia for this absolute value:
the elements of the decomposition group acting trivially on the
residue field. -/
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Unramified
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unramified extensions

For an intermediate field, lying in the inertia-fixed field is equivalent
to having all nonzero norms in integral powers of p. For finite extensions
it is equivalent to having degree equal to the residue degree.

We also discuss Frobenius on roots of unity, the maximal unramified
extension (including its completion), and monogenicity.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


variable {p : ℕ} [Fact p.Prime]

/-! ### Roots of unity -/

namespace IsGeoFrob

variable {g : GQp p} {q : ℕ}

theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)

theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)

end IsGeoFrob

/-! ### Monogenicity -/

/-! ### Unramified norm characterization -/

variable {F : IntermediateField ℚ_[p] (Qpbar p)}

theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..

theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]

/-! ### Galois -/

/-! ### Residue fields -/

/-! ### DVRs -/

/-! ### Frobenius on unramified integers -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Coverage
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summary: place and Galois conventions

Corroboration results to help check the finite place conventions in
particular in paper 1. Includes:
* GK/localGal are the actual absolute Galois groups
  of the subfield of ℂ / the completion formed via ι;
* every finite place (prime; normalization compatible with ℚₚ)
  arises; equality = SamePlace; similarly for places (normalized
  valuations) of the algebraic closure; extensions of embeddings,
  change of embeddings;
* decomposition, inertia, Frobenius (geometric; all lifts);
* residue cardinality, degree, unramifiedness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- Krull topology upgrade of a Galois group isomorphism given by identity. -/
private theorem gal {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A C] [Algebra B C]
    [Algebra.IsAlgebraic A C] [Algebra.IsAlgebraic B C] [IsAlgClosed C]
    {H : Subgroup Gal(C/A)}
    (e : H ≃* Gal(C/B)) (he : ∀ g x, e g x = (g : Gal(C/A)) x) :
    IsAlgClosure B C ∧ ∃ e : H ≃ₜ* Gal(C/B), ∀ g x, e g x = (g : Gal(C/A)) x := by
  refine ⟨⟨inferInstance,inferInstance⟩, ⟨e, ?_, ?_⟩, he⟩
  · change Continuous e
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [he]
      exact continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ

private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)

theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  place := resPrime_finPlace ..
  norm := abv_finPlace K ι
  equality _ := finPlace_eq_iff ..
  orbit _ := samePlace_iff_orbit
  completion := ⟨inferInstance,denseRange_toLocal K ι,coe_toLocal K ι⟩
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  degree := finrank_localField_eq ..
  degreeOne := localField_eq_bot_iff ..
  unram := by rw [localField_le_unram, inertia_le_localGal_iff]
  localGalois := by
    rw [← fixingSubgroup_localField]
    exact gal (fixingSubgroupEquiv _) (fun _ _ => rfl)
  restriction := ⟨isClosedEmbedding_resK .., fun _ _ => resQ_apply ..⟩
  decomposition := mem_range_resK K ι
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_FiniteLevel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois extensions: places and Frobenius

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local NumberField
open scoped Pointwise

section
variable (K : Type*) {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] (w : FinPlace L)

omit [IsGalois K L] [NumberField K] in
private lemma stab_asIdeal :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      MulAction.stabilizer Gal(L/K) w.place := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← FinPlace.asIdeal_smul,
    FinPlace.place, Place.smul_fin, Place.fin.injEq]
  exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => by rw [h]⟩

private lemma card_inertia :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.relE (algebraMap K L) := by
  let v := w.comap (algebraMap K L)
  have hv : w.asIdeal.LiesOver v.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
  exact rfl
end


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private lemma incl_le (x : 𝓞 L) :
    ‖ι (inclAlg L (x:L))‖ ≤ 1 :=
  (PlaceIdentification.norm (placeIdentification L ι) (x:L)) ▸ (finPlace L ι).abv_le_one x

theorem map_restrictRel_inertiaAt :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩ x
    change _ ∈ (finPlace L ι).asIdeal
    rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x - x))‖ < 1
    rw [map_sub (inclAlg L), inclAlg_restrictRel]
    exact (((placeIdentification K ι).inertia σ).mp hσ).2 _ (incl_le ι x)
  · rw [card_map_restrictRel_inertiaAt, card_inertia]; exact le_rfl

theorem isArithFrobAt_restrictRel (σ : GK K) (hσ : IsGeoFrobK K ι σ⁻¹) :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    IsArithFrobAt (𝓞 K) (restrictRel h σ) (finPlace L ι).asIdeal := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  intro x
  have id := placeIdentification K ι
  have e : resCard K ι = Nat.card (𝓞 K ⧸ (finPlace L ι).asIdeal.under (𝓞 K)) := by
    rw [id.residue.1, ← comap_finPlace ι h]; rfl
  rw [← e, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖ι (inclAlg L (restrictRel h σ x - (x:L) ^ resCard K ι))‖ < 1
  have hx := ((id.frobenius _).mp hσ).2 _ (incl_le ι (restrictRel h σ • x))
  change ‖ι ((σ : GQ)⁻¹ (inclAlg L (restrictRel h σ x)) ^ _ -
    inclAlg L (restrictRel h σ x))‖ < 1 at hx
  rw [inclAlg_restrictRel, show ∀ x, (σ:GQ)⁻¹ ((σ:GQ) x) = x from (σ:GQ).symm_apply_apply] at hx
  rw [← neg_sub, map_neg, map_neg, norm_neg, map_sub (inclAlg L), map_pow, inclAlg_restrictRel]
  exact hx

theorem finiteLevelAt : FiniteLevelAt h ι := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  constructor
  · exact (map_restrictRel_decompAt h ι).trans (stab_asIdeal _ _).symm
  · exact map_restrictRel_inertiaAt h ι
  · intro g
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact isArithFrobAt_restrictRel h ι σ hσ
    · intro hg
      let σ := arithFrobAt K ι
      have id := placeIdentification K ι
      have hσ : IsGeoFrobK K ι σ⁻¹ := id.exists_frobenius
      have he := IsArithFrobAt.mul_inv_mem_inertia hg (isArithFrobAt_restrictRel h ι σ hσ)
      rw [← map_restrictRel_inertiaAt h ι] at he
      obtain ⟨τ,hτ,e⟩ := he
      refine ⟨τ * σ, (id.frobenius_coset _ hσ _).mpr ?_, ?_⟩
      · simpa using (inertiaAt K ι).inv_mem hτ
      · rw [map_mul, e, inv_mul_cancel_right]

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Artin
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport for Artin L-functions

Identify Euler factors of an external finite-Galois representation
with those in `OAI.NumberTheory.Transcendence.Artin`. We pass to an algebraic model
(`ArtinScalars`) and transport the Galois extension to subfields of ℂ
(`LFunction.Galois`). We match *all* finite primes and choices of
arithmetic Frobenius by choosing appropriate absolute Frobenius lifts
(`finiteLevelAt`) and checking the Euler polynomials. Thus the
meromorphic continuation and strip-divisor assertion carry over.

The inflation argument follows OpenAI's proof of `eulerWith_comp`
for Artin representations over ℚ.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin OAI.NumberTheory.Transcendence.Arith Local

open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma eulerWith_comp {G H : Type} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (V : Artin qbar H)
    (f : G →* H) (hf : Continuous f)
    (U : Subgroup G) (I : Subgroup H) (h : U.map f = I)
    (g : G) (hg : g ∈ Subgroup.normalizer U) :
    ∃ h', (V.comp f hf).eulerWith U g hg = V.eulerWith I (f g) h' := by
  subst I
  refine ⟨Subgroup.le_normalizer_map f ⟨_, hg, rfl⟩, ?_⟩
  have he : (V.comp f hf).invariants U = V.invariants (U.map f) := by
    ext
    rw [mem_invariants, mem_invariants]
    exact ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
  unfold eulerWith onInvariants
  rw [← (LinearEquiv.ofEq _ _ he).charpoly_conj]
  rfl

/-- Transport to the absolute representation framework, preserving Euler polynomials. -/
private theorem exists_abs [ComplexTheory] (A : Artin qbar Gal(L/K)) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (B : Artin qbar (GK k))
        (t : FinPlace K ≃ FinPlace k),
      (∀ v, (t v).asIdeal.absNorm = v.asIdeal.absNorm) ∧
      ∀ (v : FinPlace K) (w : FinPlace L), w.asIdeal.LiesOver v.asIdeal →
        ∀ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal →
          ∃ hg, B.localPoly (t v) = A.eulerWith (w.asIdeal.inertia Gal(L/K)) g hg := by
  obtain ⟨k, l, h, _, _, he⟩ := exists_square K L
  let := incAlg h
  obtain ⟨hgal, ⟨e⟩⟩ := he
  have := (normal_GKrel_iff h).mpr hgal
  let f := e.gal.toMonoidHom.comp (restrictRel h)
  have hf : Continuous f :=
    (continuous_of_discreteTopology : Continuous e.gal).comp (continuous_restrictRel h)
  refine ⟨k, inferInstance, A.comp f hf, finPlaceEquiv e.bot, absNorm_finPlaceEquiv _, ?_⟩
  intro v w hw g hg
  -- Match both primes by a single p-adic embedding.
  obtain ⟨p, hp, ι, hl⟩ : ∃ (p : ℕ) (_ : Fact p.Prime) (ι : qbar →+* Qpbar p),
      finPlace l ι = finPlaceEquiv e.top w := ⟨_, _, exists_finPlace _ _⟩
  have hk : finPlaceEquiv e.bot v = finPlace k ι := by
    rw [← FinPlace.liesOver_iff.mp hw, ← e.below, ← hl]
    exact comap_finPlace ι h
  -- Lift the Frobenius element.
  have hi : (inertiaAt k ι).map f = w.asIdeal.inertia Gal(L/K) := by
    unfold f
    rw [← Subgroup.map_map, (finiteLevelAt h ι).inertia, hl, e.inertia]
  obtain ⟨g', rfl⟩ := e.gal.surjective g
  rw [← e.frob, ← hl, ← (finiteLevelAt h ι).frobenius] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  -- Poly under inflation.
  obtain ⟨hn, heq⟩ := (ComplexTheory.atField k).poly (A.comp f hf) ι σ hσ
  rw [hk, heq]
  exact eulerWith_comp A f hf _ _ hi σ hn

open Polynomial in
private theorem eval_reverse_charpoly {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (z : ℂ) :
    T.charpoly.reverse.eval z = LinearMap.det (1 - z • T) := by
  let b := Module.Free.chooseBasis ℂ V
  rw [← LinearMap.det_toMatrix b, ← T.charpoly_toMatrix b,
    Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom,
    RingHom.map_det, map_sub, map_one]
  congr 1
  ext i j
  simp
  exact mul_comm _ _

private theorem match_euler [ComplexTheory] (V : Artin ℂ Gal(L/K)) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (B : Artin qbar (GK k))
        (t : FinPlace K ≃ FinPlace k),
      HasArtinEulerFactors V.ρ (fun v => B.eulerDen (t v)) := by
  obtain ⟨A, h⟩ := exists_character_model qbar V
  obtain ⟨k, _, B, t, hn, hp⟩ := exists_abs A
  refine ⟨k, inferInstance, B, t, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    exact ⟨w, FinPlace.liesOver_iff.mpr hw⟩
  · intro w
    have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    exact IsArithFrobAt.exists_of_isInvariant _ _ _
  intro v w hw g hg
  obtain ⟨hg', he⟩ := hp v w hw g hg
  let T := V.onInvariants _ g hg'
  -- Read off the inclusion needed to restrict V.ρ g.
  refine ⟨fun x hx => (T ⟨x, hx⟩).prop, fun s => ?_⟩
  change ((B.localPoly (t v)).eval₂ (algebraMap qbar ℂ)
      (((t v).asIdeal.absNorm : ℂ) ^ (-s))) = _
  rw [hn, he, ← Polynomial.eval_map, map_eulerWith h, eulerWith, eval_reverse_charpoly]
  rfl

/-- Corollary 1.2 (Artin): external transport. -/
theorem artinCriticalStrip_of_nonvanishing [ComplexTheory]
    (h : ArtinNonvanishing) : ArtinCriticalStrip := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  let A : Artin ℂ Gal(L/K) :=
    { V := V
      ρ := ρ
      isOpen_ker := isOpen_discrete _ }
  obtain ⟨k, _, B, t, hB⟩ := match_euler A
  refine ⟨_, hB, fun S => ?_⟩
  let S' := S.map t.toEmbedding
  have hs := ((ComplexTheory.atField k).spec B S' _).mpr rfl
  refine ⟨_, ⟨hs.nf, ?_, (ComplexTheory.atField k).ne B S'⟩, ?_⟩
  · intro s h1
    simpa [Function.comp_def, S'] using (t.hasProd_iff).mpr (hs.euler s h1)
  · intro s h0 h1 hoff
    have hn := h k B S' s h0 h1 hoff
    have hf := hs.nf (Set.mem_univ s)
    exact ⟨hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (hf.meromorphicOrderAt_eq_zero_iff.mpr hn).ge, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ray
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable {U : ∀ v : Place K, Set v.Completion}

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he

end Adele

namespace Idele

variable {U : ∀ v : Place K, Set v.Completionˣ}

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he

end Idele

namespace Idele

variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}

lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg

/-! ### Block coordinates -/

/-! ### S-ideles -/

/-! ### Ray quotients -/

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Norm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality of ideles

* `map` (extension): covariant, placewise.
* `normMap` (norm): contravariant, product over places above.
* Their functoriality, continuity, interaction with single-place
  elements; projection formula; action on level subgroups.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}

namespace Idele

variable (i : K →+* L)

variable {i} in
lemma normMap_single (h : w.comap i = v) (y : w.Completionˣ) :
    normMap i (single w y) = single v (Place.normMap h y) := by
  apply ext
  intro u
  rw [normMap_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i u) (Finset.mem_univ _)]
    · simp
    intro z _ hne
    rw [single_ne (fun e => hne (Subtype.ext e)), map_one]
  rw [single_ne hne]
  refine Finset.prod_eq_one fun z _ => ?_
  have : z.val ≠ w := by rintro rfl; exact hne (z.property.symm.trans h)
  rw [single_ne this, map_one]

@[simp] lemma normMap_id : normMap (RingHom.id K) = MonoidHom.id _ := by
  refine hom_ext (continuous_normMap _) continuous_id ?_
  intro v x
  rw [normMap_single v.comap_id, Place.normMap_id]; rfl

lemma normMap_comp (j : L →+* M) :
    normMap (j.comp i) = (normMap i).comp (normMap j) := by
  refine hom_ext (continuous_normMap _) ((continuous_normMap _).comp (continuous_normMap _)) ?_
  intro v x
  rw [MonoidHom.comp_apply, normMap_single (Place.comap_comp ..), normMap_single rfl,
    normMap_single rfl, ← Place.normMap_comp]

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ideal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ideal and ideal class maps; compact representatives; discreteness

Ideals obtained from valuations. S-ideles generate mod the diagonal when
S kills the class group, thus for S sufficiently large. Also, away from
the class-group obstruction, we can use S-ideles for arbitrary S after
taking the classNumber-th power.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open FractionalIdeal
open scoped nonZeroDivisors

lemma ideal_surjective : Function.Surjective (ideal (K := K)) := by
  intro I
  choose u hu using fun v : FinPlace K => v.ord_surjective (count K v I.val)
  let y (w : Place K) : w.Completionˣ :=
    match w with
    | .fin v => u v
    | .inf _ => 1
  have he : ∀ᶠ w in cofinite, y w ∈ w.subgroup :=
    Place.eventually_iff_fin.mpr ((finite_factors I.val).mono fun v hv =>
      mem_subgroup_ord.mp ((hu v).trans hv))
  exact ⟨⟨y, he⟩, ideal_ext fun v => (count_ideal _ v).trans (hu v)⟩

@[simp] lemma ideal_diag (a : Kˣ) :
    ideal (diag a) = toPrincipalIdeal (𝓞 K) K a := by
  apply ideal_ext
  intro v
  rw [count_ideal, coe_toPrincipalIdeal]
  exact FinPlace.ord_algebraUnits _ _

lemma ideal_eq_one (x : Idele K) : ideal x = 1 ↔ x ∈ level ∅ := by
  rw [mem_level]
  constructor
  · intro h w _
    cases w with
    | fin v =>
      rw [← mem_subgroup_ord, ← count_ideal, h]
      exact count_one ..
    | inf => simp
  · intro h
    refine ideal_ext (fun v => ?_)
    rw [count_ideal, Units.val_one, count_one, mem_subgroup_ord]
    exact h _ (by simp)

lemma classMap_surjective : Function.Surjective (classMap (K := K)) := by
  refine ClassGroup.induction K (fun I => ?_)
  obtain ⟨x, rfl⟩ := ideal_surjective I
  exact ⟨x, rfl⟩

lemma classMap_eq_one (x : Idele K) :
    classMap x = 1 ↔ ideal x ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [classMap, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff, mem_principal_ideals_iff]
  exact exists_congr fun _ => eq_comm

@[simp] lemma classMap_diag (a : Kˣ) : classMap (diag a) = 1 :=
  (classMap_eq_one _).mpr ⟨a, (ideal_diag a).symm⟩

lemma ker_classMap : (classMap (K := K)).ker = level ∅ ⊔ diag.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := (classMap_eq_one x).mp hx
    have : ideal (x / diag a) = 1 := by rw [map_div, ideal_diag, ha, div_self']
    exact Subgroup.mem_sup.mpr ⟨_, (ideal_eq_one _).mp this, _, ⟨a, rfl⟩, div_mul_cancel ..⟩
  · refine sup_le (fun x hx => ?_) ?_
    · change classMap x = 1
      rw [classMap, MonoidHom.comp_apply, (ideal_eq_one x).mpr hx, map_one]
    rintro _ ⟨a, rfl⟩
    exact classMap_diag a

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

variable (K) in
lemma isCompact_unitBall : IsCompact (unitBall K) := by
  apply isCompact_pi
  · intro v
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
    have : Units.val '' {y : v.Completionˣ | ‖(y : v.Completion)‖ = 1}
        = Metric.sphere 0 1 := by
      ext a
      rw [Metric.mem_sphere, dist_zero_right]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun h => ⟨Units.mk0 a (norm_pos_iff.mp (by rw [h]; norm_num)), h, rfl⟩⟩
    rw [this]
    exact isCompact_sphere ..
  · exact .of_forall fun v y h => (v.mem_subgroup y).mpr fun _ => h

lemma exists_unitBall {x : Idele K} (hx : x ∈ level ∅) :
    ∃ y ∈ unitBall K, ∀ H : Subgroup (Idele K), IsOpen (H : Set (Idele K)) →
      x / y ∈ H := by
  have hm t v : radial x t v ∈ v.subgroup := by cases v <;> simp [radial]
  let f (t : ℝ) : Idele K := ⟨radial x t, .of_forall (hm t)⟩
  have hc : Continuous f := by
    refine continuous_of_eventually ?_ (.of_forall fun v t => hm t v)
    intro v
    change Continuous fun t => radial x t v
    cases v with
    | fin => exact continuous_const
    | inf w =>
      rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff]
      simp only [Function.comp_def, radial, Units.coe_map, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      fun_prop
  have h0 : f 0 = 1 := by
    apply ext; intro v
    change radial x 0 v = 1
    cases v with
    | fin => rfl
    | inf => ext; simp [radial]
  refine ⟨x / f 1, fun v => ?_, fun H hH => ?_⟩
  · change ‖(x v / radial x 1 v : v.Completionˣ).val‖ = 1
    cases v with
    | fin w =>
      simpa [radial] using (mem_level.mp hx (.fin w) (by simp))
    | inf w =>
      have hp := norm_pos_iff.mpr (x (.inf w)).ne_zero
      simp [radial, norm_algebraMap', Real.exp_log hp, hp.ne']
  · rw [div_div_cancel]
    have he : f ⁻¹' (H : Set (Idele K)) = Set.univ :=
      (IsClopen.preimage ⟨H.isClosed_of_isOpen hH, hH⟩ hc).eq_univ
        ⟨0, by simp [h0]⟩
    exact Set.eq_univ_iff_forall.mp he 1

open scoped Pointwise in
variable (K) in
lemma compact_reps :
    ∃ s, IsCompact s ∧ ∀ x : Idele K, ∃ y ∈ s, ∀ H : Subgroup (Idele K),
      IsOpen (H : Set (Idele K)) → diag.range ≤ H → x / y ∈ H := by
  choose g hg using (classMap_surjective (K := K))
  refine ⟨Set.range g * unitBall K, (Set.finite_range _).isCompact.mul (isCompact_unitBall K),
    fun x => ?_⟩
  have : x / g (classMap x) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hg, div_self']
  rw [ker_classMap] at this
  obtain ⟨u, hu, a, ha, e⟩ := Subgroup.mem_sup.mp this
  obtain ⟨y, hy, h⟩ := exists_unitBall hu
  exact ⟨_, Set.mul_mem_mul (Set.mem_range_self (classMap x)) hy, fun H hH hd => by
    rw [← div_div, ← e, mul_div_right_comm]
    exact H.mul_mem (h H hH) (hd ha)⟩

lemma finiteIndex {H : Subgroup (Idele K)} (hH : IsOpen (H : Set (Idele K)))
    (hd : diag.range ≤ H) : H.FiniteIndex := by
  have : DiscreteTopology (Idele K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  obtain ⟨s, hc, hs⟩ := compact_reps K
  have : CompactSpace (Idele K ⧸ H) := by
    have he : QuotientGroup.mk '' s = (Set.univ : Set (Idele K ⧸ H)) := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨y, hy, hy'⟩ := hs x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (hy' H hH hd)).symm⟩
    exact ⟨he ▸ hc.image QuotientGroup.continuous_mk⟩
  have : Finite (Idele K ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

end Idele

namespace Adele

lemma trivial_of_small (a : K) (ha : ∀ v : Place K, v.abv a ≤ 1)
    (ha' : ∃ v : Place K, v.abv a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := ha'
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hn v : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) (ha v))
  have hw' : f w < 0 := mul_neg_of_pos_of_neg w.weight_pos (Real.log_neg (w.abv.pos hne) hw)
  have hf : (Function.support f).Finite :=
    (Place.hasFiniteSupport_log a).subset (fun v hv h => hv (by simp [f, h]))
  have : ∑ᶠ v, f v < 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    exact Finset.sum_neg' (fun v _ => hn v) ⟨w, hf.mem_toFinset.mpr hw'.ne, hw'⟩
  exact this.ne (Place.product_formula a)

instance instDiscreteTopologySubtypeMemAddSubgroupPrincipal : DiscreteTopology (principal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U (v : Place K) := if v.IsInf then Metric.ball (0 : v.Completion) 1 else (v.subring : Set _)
  have ho : IsOpen (pi U) := by
    refine isOpen_pi (fun v => ?_) ?_
    · by_cases h : v.IsInf
      · simp [U, h]
      · simpa [U, h] using v.isOpen_subring
    · exact Place.eventually_not_isInf.mono fun v hv => by simp [U, hv]
  have he : Subtype.val ⁻¹' pi U = ({0} : Set (principal K)) := by
    apply Set.Subset.antisymm
    · rintro ⟨_, a, rfl⟩ hx
      have hv v : algebraMap K v.Completion a ∈ U v := hx v
      have : a = 0 := by
        apply trivial_of_small
        · intro v
          cases v with
          | fin w => simpa [U] using hv (.fin w)
          | inf w => exact le_of_lt (by simpa [U] using hv (.inf w))
        · let w : InfinitePlace K := Classical.ofNonempty
          exact ⟨.inf w, by simpa [U] using hv (.inf w)⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
    · rw [Set.singleton_subset_iff]
      intro v
      change 0 ∈ U v
      cases v <;> simp [U]
  exact he ▸ ho.preimage continuous_subtype_val

end Adele

namespace Idele

instance instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag : DiscreteTopology (diag (K := K)).range := by
  let f (x : (diag (K := K)).range) : Adele.principal K :=
    ⟨toAdele x, by obtain ⟨_, a, rfl⟩ := x; exact ⟨_, (toAdele_diag a).symm⟩⟩
  have hc : Continuous f := (continuous_toAdele.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (toAdele_injective (congrArg Subtype.val e))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (diag (K := K)).range) hi]
  exact (isOpen_discrete _).preimage hc

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeExt
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniqueness by almost-all Euler data
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x

lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.residueImage_bot _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Class field theory: character correspondence

`Match χ ψ` means values of a continuous Galois character χ on arithmetic
Frobenii agree with values of a finite order Hecke character ψ on
uniformizers away from some finite set of primes.

`Reciprocity` is the assembly node that every χ has a match; uniqueness
(both sides); and local compatibility. `Existence` is that every ψ has a
match. We bundle the main interface into class `Full`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

namespace Match

variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}

variable [Reciprocity]

lemma localInfo (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    LocalInfo χ ψ ι := (Reciprocity.atField K).fin_loc h ι

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma unramified_iff (h : Match χ ψ) :
    ψ.Unramified (finPlace K ι) ↔
    ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1 := by
  have h' := (h.localInfo ι).ramification
  exact (Set.image_subset_iff (t := {1})).symm.trans
    ((h' ▸ Set.image_subset_iff))

lemma euler (h : Match χ ψ) (hu : ψ.Unramified (finPlace K ι)) {g : GK K}
    (hg : IsGeoFrobK K ι g⁻¹) : ψ.euler (finPlace K ι) = χ g := by
  obtain ⟨x,hx,he⟩ := ((h.localInfo ι).frobenius).le ⟨g,hg,rfl⟩
  simpa [hu.component_eq, show (finPlace K ι).ord x = 1 from hx] using he

end Match

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_BaseField
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local norms and traces to ℝ, ℚ_p; signs -/

section
noncomputable section

open NumberField Function
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}

variable (v)

variable {v}

lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeFinite
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order and archimedean components
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Place NumberField

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag

lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)

lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero

lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]

lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]

lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x

@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x

lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _

@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x

open Infinity

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeNorm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change by norm, restriction by idèle inclusion
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)

section Norm
variable (ψ : Hecke K)

lemma baseChange_id : ψ.baseChange (RingHom.id K) = ψ := by ext; simp

lemma baseChange_comp (j : L →+* M) :
    ψ.baseChange (j.comp i) = (ψ.baseChange i).baseChange j := by
  ext; simp [Idele.normMap_comp]

variable {i}

lemma component_baseChange {v : Place K} {w : Place L} (h : w.comap i = v) (x) :
    (ψ.baseChange i).component w x = ψ.component v (normMap h x) := by
  rw [component_apply, component_apply, baseChange_apply, Idele.normMap_single h]

variable {ψ} {v : FinPlace K} {w : FinPlace L}

lemma Unramified.baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).Unramified w := by
  subst v
  apply unramified_iff.mpr
  intro x hx
  rw [component_baseChange ψ (comap_fin i w)]
  exact unramified_iff.mp h _ (by rw [FinPlace.ord_normMap, hx, mul_zero])

lemma Unramified.euler_baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).euler w = ψ.euler v ^ w.relF i := by
  rw [(h.baseChange he).euler_eq]
  subst v
  rw [component_baseChange ψ (comap_fin i w), h.component_eq, FinPlace.ord_normMap]
  simp

end Norm

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Dual
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Character duality helpers
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField

section Algebraic

variable {A B : Type*} [CommGroup A] [Finite A] [Group B]

lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩

lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this

lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩

end Algebraic

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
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

theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Complete splitting -/

/-! ### Global cyclotomic characters -/

/-! ### Inertia surjectivity at p -/

variable (ι : qbar →+* Qpbar p)

variable (p)

variable {p}

/-! ### Evaluation away from p -/

namespace IsGeoFrob

variable {q : ℕ} {g : GQp p} {n : ℕ}

theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])

theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _

end IsGeoFrob

theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)

variable {ι} {K : IntermediateField ℚ ℂ}

namespace IsGeoFrobK

variable {σ : GK K} {n : ℕ}

theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn

end IsGeoFrobK

/-! ### Kernels -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_Summable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Convergence over prime ideals -/

section
open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Thesis

namespace Place

variable (v : Place K)

lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl

lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]

lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩

variable {v} {f g : v.Completion → ℂ}

lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩

lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous

lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2

lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩

lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]

lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _

lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x

lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _

lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]

lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Global
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace RProd

/- Elementary helpers -/

open scoped RestrictedProduct

lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))

end RProd

namespace Adele

@[fun_prop] lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))

lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)

lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)

lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height

end Adele

namespace Idele

@[fun_prop] lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]

instance instSigmaFiniteClassSlice : SigmaFinite (classSlice K) := by
  unfold classSlice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end Idele

namespace Thesis

variable {f : Tests K}

lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')

lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx

lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one

lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]

end Thesis

namespace Thesis

lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dite_eq_left hx]; rfl

lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)

end Thesis
open Thesis

namespace CFT

lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]

lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

namespace Hecke

variable (ψ : Hecke K)

lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl

@[fun_prop] lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

@[fun_prop] lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)

end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_LocalHaar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Haar module

Scaling of `dx` by the module character, normalization of `dmul`. Also local integrability
and estimates for height and Mellin integrals via contraction.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open scoped Pointwise NNReal ENNReal
open Metric Thesis

lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

variable (v : Place K)

lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]

private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]

private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]

lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]

lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl

lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]

lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]

lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding

lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩

lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  · rw [Measure.map_map h.measurable (by fun_prop)]
    rfl

instance instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top

private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl

private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))

private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top

private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl

lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (by fun_prop) (fun a => (v.moduleCharacter_pos a).ne')

private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable

instance instIsHaarMeasureUnitsCompletionDensityDmul : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm

lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, ite_eq_left hv, ite_eq_left (inferInstance : v.densityDmul.IsHaarMeasure)]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le

/-- Archimedean multiplicative integration = additive with density.
State the two conclusions together; the variant with explicit `unitOf` follows. -/
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]

end

private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, ite_eq_left (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]

lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, ite_eq_right hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)

namespace Infinity

variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩

omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩

lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]

lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]

lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f

lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp

/-- Multiplicative integral at a real place as a Lebesgue integral.
`g` should include the density factor; no need to know its value at 0. -/
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp

lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp

end Infinity

/-! ## Local integrability and estimates -/

private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  exact hi (memLp_one_iff_integrable.mp hf)

/-- Contraction bound. Used with powers of the module, on the additive or
multiplicative group. -/
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']

lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩

lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'

lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx

lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx

lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]

lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity

lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))

lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']

lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1

lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num

lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl

lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]

lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]

lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, ite_eq_left h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)

lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · apply Measurable.aestronglyMeasurable; fun_prop
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, ite_eq_left h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]

end OAI.NumberTheory.Transcendence.Arith.Place
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

namespace ArchPart

open Place.Infinity

variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]

end ArchPart

end Thesis
open Thesis

namespace Adele

@[fun_prop] lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi

variable {x y : Adele K}

lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))

variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)

lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)

end Adele

namespace Place

open Metric

variable (w : FinPlace K)

lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Fourier
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Fourier inversion

At finite places, induct on test functions starting with the unit-ball indicator
and using dilation, translation and linearity. At infinity reduce to the real
inner-product-space Fourier transform.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open Metric Function

/-! ## Finite -/

section Finite

variable (w : FinPlace K)

local notation "F" => Completion (fin w)

lemma finite_induction {p : (F → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : F) (a : Fˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt F hδ
  let I := {s : Set F // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set F := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z

end Finite

section

variable {v : Place K} {f g : v.Completion → ℂ}

lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono (by fun_prop) (by simp)

lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)

variable (v f)

lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]

lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]

lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]

lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]

lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)

end

section

variable (w : FinPlace K)
local notation "F" => Completion (fin w)

lemma dual_dual (x : F) :
    x ∈ closedBall (0:F) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)

private lemma stable (r : ℝ) (b : F) (hb : b ∈ closedBall (0:F) r) (y : F) :
    y-b ∈ closedBall (0:F) r ↔ y ∈ closedBall (0:F) r := by
  rw [mem_closedBall,dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]

lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:F) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]

lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]

lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _

lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp

lemma basic_scaled (a : Fˣ) (x : F) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]

lemma exists_fourier_basic_scaled :
    ∃ (a : Fˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]

private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]

private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl

variable {w} {f g : (fin w).Completion → ℂ}

private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl

private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]

private lemma Inverts.translate (hf : Inverts w f) (b : F) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : F) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : F => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]

private lemma Inverts.dilate (hf : Inverts w f) (a : Fˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'

private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z

end

/-! ## Archimedean -/

open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Infinity

private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h

variable {w : InfinitePlace K}

lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩

lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _

lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _

lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl

private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩

lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]

lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl

private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring

private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]

end Infinity

variable {v : Place K} {f : v.Completion → ℂ}

lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf

lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1

lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K] {f : Tests K}

lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]

lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))

lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Mellin
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zeta factors at finite places

Also general twists, analytic behavior under absolute convergence throughout ℂ.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt

end Thesis

namespace CFT.Hecke

open Thesis Place

variable (ψ : Hecke K)

lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])

lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]

lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)

lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))

lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]

lemma localZeta_mul (v : Place K) (f : v.Completion → ℂ) (c : ℂ) (s) :
    ψ.localZeta v (fun x => c * f x) s = c * ψ.localZeta v f s := by
  simp only [localZeta,mul_assoc,integral_const_mul]

lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)

variable (w : FinPlace K)

lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]

private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp

lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl

lemma localZeta_basic_ram (h : ¬ ψ.Unramified w) (s : ℂ) :
    ψ.localZeta (fin w) (fin w).basic s = 0 := by
  unfold Unramified at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have e := ψ.localZeta_dilate (fin w) (fin w).basic a⁻¹ s
  have hx := (mem_subgroup_fin ..).mp ha
  rw [funext (basic_dilate (a⁻¹).val (by simp [hx])),
    inv_inv,localTwist_apply,moduleCharacter_def,hx,one_pow,
    Complex.ofReal_one,Complex.one_cpow,mul_one] at e
  by_contra h
  exact hn (Subtype.ext ((mul_eq_right₀ h).mp e.symm))

private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w

lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]

lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]

lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]

lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]

variable {w} {f : (fin w).Completion → ℂ}

lemma localZeta_entire_of_vanish (hf : (fin w).Test f) (h0 : f 0 = 0) (s) :
    AnalyticAt ℂ (ψ.localZeta (fin w) f) s := by
  have hc : HasCompactSupport (fun x : (fin w).Completionˣ => f x) := by
    have h : 0 ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hf.1.eventually_eq 0] with x hx
      exact hx.trans h0)
    exact .of_support_subset_isCompact ((fin w).isCompact_units_preimage hf.2 h)
      (fun _ hx => subset_tsupport _ hx)
  unfold localZeta
  simp_rw [localTwist_apply, ← mul_assoc]
  apply analyticAt_power_integral (fun x : (fin w).Completionˣ => (fin w).moduleCharacter x)
    (by fun_prop) ((fin w).moduleCharacter_pos) (fun x => f x * (ψ.component (fin w) x : ℂ))
  intro t
  simp_rw [mul_assoc, ← localTwist_apply]
  have hfc := hf.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right

lemma exists_localZeta_num (hf : (fin w).Test f) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re → ψ.localZeta (fin w) f s = F s * (ψ.eulerDen w s)⁻¹ := by
  let g (x) := f x - f 0 * (fin w).basic x
  have hg : (fin w).Test g := by
    unfold g
    simp_rw [sub_eq_add_neg, ← neg_mul]
    exact hf.add ((test_basic w).const_mul _)
  have h0 : g 0 = 0 := by simp [g,basic]
  refine ⟨fun s => ψ.localZeta (fin w) g s * ψ.eulerDen w s +
      (if ψ.Unramified w then f 0 else 0), fun s => ?_, fun s hs => ?_⟩
  · exact ((ψ.localZeta_entire_of_vanish hg h0 s).mul
      (ψ.analyticAt_eulerDen w s)).add analyticAt_const
  have e := ψ.localZeta_sub hf ((test_basic w).const_mul (f 0)) hs
  rw [localZeta_mul] at e
  rw [add_mul,mul_assoc,mul_inv_cancel₀ (ψ.den_ne w hs.ne'),mul_one,e]
  split
  · next h => rw [localZeta_basic _ _ h hs, sub_add_cancel]
  · next h => simp [localZeta_basic_ram _ _ h]

end CFT.Hecke

namespace CFT.Hecke
open Place Place.Infinity

variable (ψ : Hecke K) {w : InfinitePlace K}

lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp

lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]

lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, ite_eq_left (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tate thesis — interface for Eisenstein series

Assembly node `Thesis.Theory`. Also see independent `Thesis.LTheory` for
Hecke continuation.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis



open CFT

universe u

variable {K : Type u} [Field K] [NumberField K]

lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Wave
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

section

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real

namespace OAI.NumberTheory.Transcendence.Wave

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

variable (k : ℕ)

theorem H_zero (x : ℝ) : H 0 x = 1 := by rw [H]

theorem H_one (x : ℝ) : H 1 x = x := by rw [H]

theorem H_step (x : ℝ) :
    H (k+2) x = x * H (k+1) x - (k+1 : ℝ)*a * H k x := by rw [H]

theorem H_temperate : Function.HasTemperateGrowth (H k) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [H]; fun_prop
  | one => rw [H]; fun_prop
  | more k ih ih' => rw [H]; fun_prop

theorem H_neg (x : ℝ) : H k (-x) = (-1)^k * H k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H_zero]
  | one => simp [H_one]
  | more k ih ih' =>
    rw [H_step, H_step k x, ih, ih', pow_succ _ k, pow_add]
    ring

theorem H_deriv (x : ℝ) :
    HasDerivAt (H k) (2*π * (x * H k x - H (k+1) x)) x := by
  have ha : 2*π*a = 1 := by unfold a; field_simp
  induction k using Nat.twoStepInduction with
  | zero => simp [H]; exact hasDerivAt_const _ _
  | one =>
    rw [H_step]
    simp [H,ha]
    exact hasDerivAt_id' x
  | more k ih ih' =>
    rw [show k+2+1 = k+1+2 from rfl, H_step (k+1), H]
    convert! ((hasDerivAt_id' x).mul ih').sub (ih.const_mul _) using 1
    all_goals try with_reducible_and_instances rfl
    rw [H_step]
    push_cast
    linear_combination H (k+1) x * ha

theorem G_neg (y x : ℝ) : G k (-y) (-x) = (-1)^k * G k y x := by
  rw [G, G, ← neg_add, H_neg]
  simp [gaussian, mul_assoc]

theorem G_step (y x : ℝ) :
    G (k+2) y x = (x+y)*G (k+1) y x - (k+1 : ℝ)*a * G k y x := by
  rw [G, H_step, G, G]
  ring

theorem G_deriv {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => G k (y s) (x s))
      (2*π*((x'*y t+y'*x t)*G k (y t) (x t) - (x'+y')*G (k+1) (y t) (x t))) t := by
  unfold G gaussian
  convert! ((H_deriv k _).comp t (hx.add hy)).mul
    ((((hx.pow 2).const_mul _).exp).mul (((hy.pow 2).const_mul _).exp)) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Function.comp_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  ring

theorem G_schwartz (y : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = (G k y x : ℂ) := by
  have ht : Function.HasTemperateGrowth
      (fun x => (H k (x+y) : ℂ) * gaussian y) := by
    have : Function.HasTemperateGrowth (fun x => H k (x+y)) :=
      (H_temperate k).comp (by fun_prop)
    fun_prop
  refine ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (H k (x+y):ℂ) * gaussian y))
    (schwartz ℝ Real.pi_pos), fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  change _ * (Real.exp (-π*‖x‖^2) : ℂ) = _
  simp [G, gaussian]
  ring

theorem G_integrable (y : ℝ) :
    Integrable (fun x => (G k y x : ℂ)) := by
  obtain ⟨f,hf⟩ := G_schwartz k y
  simp_rw [← hf]
  exact f.integrable

section Fourier

open FourierTransform

private theorem transform_step (y b : ℝ) :
    transform (k+1) y b = ((y:ℂ) - Complex.I * b) * transform k y b := by
  let f (x : ℝ) := (G k y x : ℂ)
  let g (x : ℝ) := (G (k+1) y x : ℂ)
  have d (x : ℝ) : HasDerivAt f (2 * (π:ℂ) * ((y:ℂ) * f x - g x)) x := by
    simpa using (G_deriv k (hasDerivAt_id' x) (hasDerivAt_const x y)).ofReal_comp
  have eq : deriv f = _ := funext fun x => (d x).deriv
  have hd : Integrable (deriv f) := by
    rw [eq]
    exact (((G_integrable k y).const_mul _).sub (G_integrable _ y)).const_mul _
  have h : 2 * (π:ℂ) * ((y:ℂ)*transform k y b - transform (k+1) y b)
      = 2 * π * Complex.I * b * transform k y b := by
    calc
      _ = 𝓕 (deriv f) b := by
        rw [Real.fourier_real_eq_integral_exp_smul, eq]
        have hi (l) : Integrable (fun x : ℝ => twist b x * (G l y x : ℂ)) :=
          (G_integrable l y).bdd_mul (c := 1) (by unfold twist; fun_prop)
            (Eventually.of_forall fun x => by simp only [twist, Complex.norm_exp_ofReal_mul_I, le_rfl])
        unfold transform
        rw [← integral_const_mul, ← integral_sub ((hi k).const_mul _) (hi (k+1)),
          ← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp only [smul_eq_mul, twist, f, g]
        ring
      _ = _ := by
        rw [Real.fourier_deriv (G_integrable k y) (fun x => (d x).differentiableAt) hd]
        beta_reduce
        rw [Real.fourier_real_eq_integral_exp_smul]
        rfl
  apply mul_left_cancel₀ (show 2*(π:ℂ) ≠ 0 by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)
  linear_combination -h

private theorem transform_eq (y b : ℝ) :
    transform k y b = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  induction k with
  | zero =>
    have hg := congrFun (fourier_gaussian_pi (b := 1) (by simp)) b
    have h : ∫ x : ℝ, twist b x * (gaussian x:ℂ) = gaussian b := by
      simpa [Real.fourier_real_eq_integral_exp_smul, twist, gaussian] using hg
    rw [pow_zero, one_mul, ← h, ← integral_mul_const]
    simp [transform, G, H_zero, mul_assoc]
  | succ k ih =>
    rw [transform_step, ih, pow_succ', mul_assoc]

theorem G_fourier (y b : ℝ) :
    ∫ x : ℝ, (G k y x:ℂ) * Complex.exp (-2 * π * Complex.I * x * b)
      = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  rw [← transform_eq]
  unfold transform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [twist]
  push_cast
  ring_nf

end Fourier

/-! ## Mellin transform -/

open Set

theorem radial_gaussian_mellin {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ x : ℝ in Ioi 0, (x:ℂ)^(s-1) * (Real.exp (-b*x^2):ℂ)
      = (b:ℂ)^(-(s/2)) * Complex.Gamma (s/2) := by
  have hp : 0 < (s/2).re := by simpa using hs
  have hb' := Complex.cpow_mul_ofReal_nonneg hb.le (-1) (s/2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Real.rpow_neg_one, ← one_div, Complex.ofReal_div] at hb'
  rw [hb', ← Complex.integral_cpow_mul_exp_neg_mul_Ioi hp hb]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
  rw [Complex.real_smul, ← Complex.cpow_mul_ofReal_nonneg (mem_Ioi.mp hx).le]
  rw [show s-1=1+2*(s/2-1) by ring, Complex.cpow_add _ _ hx', Complex.cpow_one]
  push_cast
  norm_num
  ring

/-- Recover an even function's integral if its positive-axis
integral is nonzero (which implies integrability). -/
theorem even_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E}
    (he : ∀ x, f (-x) = f x) (ha : ∫ x in Ioi 0, f x = a) (hne : a ≠ 0) :
    Integrable f ∧ ∫ x, f x = a + a := by
  have hb : ∫ x in Iic 0, f x = a := by
    simpa only [he, ha, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hi₁ : IntegrableOn f (Ioi 0) :=
    of_not_not (fun h => hne (ha.symm.trans (integral_undef h)))
  have hi₂ : IntegrableOn f (Iic 0) :=
    of_not_not (fun h => hne (hb.symm.trans (integral_undef h)))
  have hi : Integrable f := by simpa using hi₂.union hi₁
  exact ⟨hi, by simpa [ha,hb] using (integral_add_compl (s := Ioi 0) measurableSet_Ioi hi).symm⟩

theorem J_zero (s : ℂ) : J 0 s = Complex.Gammaℝ s := by rw [J]

theorem J_one (s : ℂ) : J 1 s = Complex.Gammaℝ (s+1) := by rw [J]

private theorem mellin_zero {s : ℂ} (hs : 0 < s.re) :
    Integrable (mellin 0 s) ∧ ∫ x, mellin 0 s x = J 0 s := by
  have hi : ∫ x in Ioi 0, mellin 0 s x = Complex.Gammaℝ s / 2 := by
    rw [eq_div_iff (by simp), mul_comm, Complex.Gammaℝ_def,
      neg_div, ← radial_gaussian_mellin Real.pi_pos hs]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [mellin, G, H_zero, gaussian, abs_of_pos (mem_Ioi.mp hx), mul_comm]
  simpa [J_zero] using even_integral (by simp [mellin, G, H_zero, gaussian]) hi
    (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (by simp))

private theorem mellin_even (s : ℂ) :
    ∀ x, mellin k s (-x) = mellin k s x := by
  intro x
  have h := G_neg k 0 x
  rw [neg_zero] at h
  rw [mellin, h, Real.sign_neg, abs_neg, mellin]
  push_cast
  rw [mul_right_comm ((-1:ℂ)^k), ← mul_pow]
  simp [mul_comm]

private theorem mellin_one_step (s : ℂ) :
    mellin 1 s =ᵐ[volume] mellin 0 (s+1) := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · rw [← mellin_even, ← mellin_even 0 _ x]
    exact this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G, H_zero, H_one]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  ring

private theorem mellin_step (s : ℂ) :
    mellin (k+2) s =ᵐ[volume]
      fun x => mellin (k+1) (s+1) x - (k+1:ℂ)*a * mellin k s x := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · simpa only [mellin_even] using this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G_step]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  simp only [one_pow]
  ring

theorem G_mellin {s : ℂ} (hs : 0 < s.re) :
    let f (x : ℝ) :=
      (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)
    Integrable f ∧ ∫ x, f x = J k s := by
  change Integrable (mellin k s) ∧ ∫ x, mellin k s x = _
  induction k using Nat.twoStepInduction generalizing s with
  | zero => exact mellin_zero hs
  | one =>
    rw [J_one, integral_congr_ae (mellin_one_step s)]
    exact ⟨(mellin_zero (by simpa using add_pos hs one_pos)).1.congr (mellin_one_step s).symm,
      (mellin_zero (by simpa using add_pos hs one_pos)).2.trans (J_zero _)⟩
  | more k ih ih' =>
    obtain ⟨hi,he⟩ := ih hs
    obtain ⟨hi',he'⟩ := ih' (s := s+1) (by simpa using add_pos hs one_pos)
    refine ⟨(hi'.sub (hi.const_mul _)).congr (mellin_step k s).symm, ?_⟩
    rw [integral_congr_ae (mellin_step k s), integral_sub hi' (hi.const_mul _),
      integral_const_mul, he', he]
    exact (by conv_rhs => rw [J])

/-- Companion Gaussian integral for a complex place. -/
theorem complex_mellin {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ z : ℂ, (Real.exp (-(2*π)*‖z‖^2):ℂ) * (‖z‖:ℂ)^(2*(s-1))
      = π * Complex.Gammaℂ s := by
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun x => (Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))]
  have h : ∫ x : ℝ in Ioi 0, x • ((Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))
      = ∫ x : ℝ in Ioi 0, (x:ℂ)^(2*s-1) * (Real.exp (-(2*π)*x^2):ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    rw [Complex.real_smul, show 2*s-1=2*(s-1)+1 by ring,
      Complex.cpow_add _ _ hx', Complex.cpow_one]
    ring
  have hm := radial_gaussian_mellin (b := 2*π) (by positivity) (s := 2*s) (by simpa)
  rw [show 2*s/2=s by ring, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
  have hv : volume.real (Metric.ball (0:ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [show Module.finrank ℝ ℂ = 2 by simp, hv]
  simp only [Nat.reduceSub, pow_one]
  rw [h, Complex.real_smul, two_smul, Complex.Gammaℂ_def]
  linear_combination 2 * (π:ℂ) * hm

end OAI.NumberTheory.Transcendence.Wave
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Standard
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Place.Infinity

variable {w : InfinitePlace K}

lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩

lemma fourier_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x) :
    (inf w).fourier (wave hw k y) x =
      ((y : ℂ) - Complex.I * equivReal hw x)^k *
        ((Wave.gaussian (equivReal hw x) : ℂ) * (Wave.gaussian y : ℂ)) := by
  rw [show wave hw k y = (fun z => (Wave.G k y (equivReal hw z) : ℂ)) by rfl,
    fourier_real hw (fun z => (Wave.G k y z : ℂ))]
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← Wave.G_fourier]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast <;> ring

lemma fourier_wave_small (hw : w.IsReal) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    (inf w).fourier (wave hw k 0) = fun x => (-Complex.I)^k * wave hw k 0 x := by
  funext x
  rw [fourier_wave]
  rcases hk with rfl|rfl
  · simp [wave,Wave.G,Wave.H_zero]
  · simp [wave,Wave.G,Wave.H_one,mul_assoc]

end Place.Infinity

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2

lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp

lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h

lemma parityBit_inv (w : InfinitePlace K) : ψ⁻¹.parityBit w = ψ.parityBit w := by
  simp [parityBit, parity]
  rfl

lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]

lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dite_eq_left hw]

lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp

lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,ite_eq_left h])

lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]

lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)

lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))

lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))

lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _

lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)

lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]

lemma invArch_ne_int [IsTotallyReal K] (n : ℤ)
    (h : ∀ w, ψ.parity w = (-1)^(1-n)) : ψ.invArch n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  rw [gammaFactor, ite_eq_left (IsTotallyReal.isReal w)]
  intro he
  obtain ⟨m,hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  have hm' : n + ψ.parityBit w = -(2*m : ℤ) := by exact_mod_cast hm
  specialize h w
  rw [ψ.parity_eq_bit w,
    show 1-n = 1 + (ψ.parityBit w : ℤ) + 2*m by omega,
    zpow_add₀ (by simp), zpow_mul, zpow_ofNat, neg_one_sq,
    one_zpow, mul_one, zpow_add₀ (by simp), zpow_one,zpow_natCast] at h
  exact (show (-1 : qbar) ≠ 1 by norm_num) ((mul_eq_right₀ (by simp)).mp h.symm)

lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp

private lemma hat_ratio [IsTotallyReal K] (v : Place K) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re →
        ψ.localZeta v (hat ψ⁻¹.standard v) s =
          ψ.localZeta v (ψ.standard v) s * F s := by
  cases v with
  | fin w =>
    obtain ⟨F,ha,h⟩ := ψ.exists_localZeta_num (ψ⁻¹.test_standard.hat.each (fin w))
    refine ⟨F,ha,fun s hs => ?_⟩
    rw [localZeta_standard_fin _ _ hs,h s hs,mul_comm]
  | inf w =>
    refine ⟨fun _ => (-Complex.I)^(ψ.parityBit w), fun _ => analyticAt_const, fun s _ => ?_⟩
    have hw := IsTotallyReal.isReal w
    rw [hat, standard_real _ hw, standard_real _ hw, parityBit_inv,
      fourier_wave_small hw (ψ.parityBit_small w), localZeta_mul, mul_comm]

/-- The right half-plane product for the dual test is that for the standard test
times an entire function. -/
lemma dual_product [IsTotallyReal K] :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ (s Z Z' : ℂ), 0 < s.re →
        HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z →
        HasProd (fun v => ψ.localZeta v (hat ψ⁻¹.standard v) s) Z' →
        Z' = Z * F s := by
  choose F ha h using ψ.hat_ratio
  have he : ∀ᶠ v in cofinite, hat ψ⁻¹.standard v = ψ.standard v := by
    filter_upwards [ψ⁻¹.test_standard.hat.basic, ψ.test_standard.basic] with v hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S,hS⟩ := outside_finset he
  refine ⟨fun s => ∏ v ∈ S, F v s, ?_, fun s Z Z' hs hZ hZ' => ?_⟩
  · intro s
    exact Finset.analyticAt_fun_prod _ (fun v _ => ha v s)
  have hP : HasProd (fun v => if v ∈ S then F v s else 1) (∏ v ∈ S, F v s) := by
    have eq : (∏ v ∈ S, if v ∈ S then F v s else 1) = ∏ v ∈ S, F v s :=
      Finset.prod_congr rfl fun _ hv => ite_eq_left hv
    rw [← eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  apply hZ'.unique
  convert! hZ.mul hP using 1
  all_goals try with_reducible_and_instances rfl
  funext v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, h v s hs]
  · rw [ite_eq_right hv, mul_one, hS v hv]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Integration
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration on restricted products

`Projective μ ν`: for all sufficiently large finite blocks, projecting the measure μ
restricted to the corresponding open subgroup gives product of the local measures ν.

* `Projective.integral` — Euler product formula for pure tensors (absolute convergence).
* `projective_of_haar` turns normalization on one box into normalization on
  all large blocks, for Haar measures.

-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.RProd

open scoped RestrictedProduct ENNReal

variable {ι : Type*} {X : ι → Type*}

variable [∀ i, MeasurableSpace (X i)]

section Projective

variable {A : ∀ i, Set (X i)}

variable [MeasurableSpace (Πʳ i, [X i, A i])]

variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]

/-- Euler integration with absolute convergence. -/
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩

lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩

end Projective

end OAI.NumberTheory.Transcendence.Arith.RProd
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_MixedTate_Rankin_Domain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration, fundamental domains, and the Petersson product

We use honest (measurable) orbit representatives at a torsion-free
level; the extra condition in `SiegelDomain` is for growth control.
For level independence we prove a reusable abstract unfolding lemma,
`unfold_tile`. This file proves the interfaces of `Petersson`.
-/

section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open MeasureTheory Set
open scoped NNReal Pointwise

open ModularGroup

/-- A measurable fundamental domain inside any measurable set meeting
all orbits. -/
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg

open Matrix

open ModularForm

open scoped ComplexOrder

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Unfold
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unfolding along a discrete subgroup

Existence of exact measurable fundamental domain (using `MixedTate.Rankin.exact_tile`).
Unfolding the periodization of an integrable function.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm

lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end

section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩

end

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Measure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic measures and fundamental domains
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable (K)

lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2

instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete

lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩

lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩

end Adele

lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)

namespace Idele

variable (K)

lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim

lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)

instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete

lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)

variable {K}

lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]

lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a

lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Mero
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meromorphic identity principle

Convenience API for the complex plane.
* `mero_eq` propagate punctured identity
* `meroNF_ext` if functions in normal form
* `mero_extend` version on codiscrete filter
-/

section
open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {f g : ℂ → ℂ} {x : ℂ}

lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))

lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)

lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds

lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)

lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Functional
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

namespace Tate

open CFT Idele

variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)

lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]

lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'

lemma Pair.symm (hp : Pair f g u v) : Pair g f v u := by
  intro t
  rw [hp, inv_inv, map_inv, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀ (mc_ne _)]

lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring

lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring

lemma Pair.center_zeta (hp : Pair f g 0 0) (hg : Regular g) (s) :
    zeta f ψ s = zeta g ψ⁻¹ (1-s) := by
  rw [zeta, hp.center_twist]
  exact (hg.periodic_twist ψ⁻¹ _).invert.2

lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp <;> linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)

lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u

lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha

lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..

lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)

lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl

lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _

lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring

lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl

lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h

lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))

lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩

lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop

lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))

lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp

lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]

lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring

lemma denom_dual (a : Idele K) (s) :
    denom ψ⁻¹ a⁻¹ (1-s) = denom ψ a s := by
  rw [denom, denom, delta_shift, delta_shift]
  simp only [delta]
  rw [show ψ⁻¹.zetaTwist (1-s) a⁻¹⁻¹ = _ from twist_invert ψ s a⁻¹, map_inv, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ (mc_ne _), mul_comm]

lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]

lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]

namespace ZetaPair

lemma symm (h : ZetaPair f g) : ZetaPair g f := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact ⟨h.right, h.left, _, _, hp.symm⟩

lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _

lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt

lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm

lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)

lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)

lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)

lemma completed_fe (h : ZetaPair f g) (s : ℂ) :
    completed f ψ s = completed g ψ⁻¹ (1-s) := by
  let j := fun t : ℂ => 1-t
  have hj : AnalyticAt ℂ j s := analyticAt_const.sub analyticAt_id
  have ht : Tendsto j (𝓝[≠] s) (𝓝[≠] (j s)) :=
    hj.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun t h => mt (sub_right_inj.mp) h)
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have ha' : moduleCharacter a⁻¹ ≠ 1 := by rwa [map_inv, Ne, inv_eq_one]
  refine mero_eval (completed_nf f ψ (mem_univ _))
    ((completed_nf g ψ⁻¹ (mem_univ _)).comp_analyticAt hj) ?_
  obtain ⟨_, _, hp⟩ := h.pair
  filter_upwards [h.completed_eq_raw ψ ha s,
    ht.eventually (h.symm.completed_eq_raw ψ⁻¹ ha' (j s))] with t h₁ h₂
  rw [h₁, Function.comp_apply, h₂]
  dsimp only [j, raw, Pi.div_apply]
  rw [denom_dual, (hp.centered a).center_zeta ψ (h.right.centered _)]

end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_FourierSeries
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolutely convergent Fourier series on compact quotients

An orthogonal separating family of unitary functions, closed under multiplication
and inverse, is enough. We also formulate the zero evaluation on a compact quotient
with fundamental domain.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section Series

variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]

lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩

variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace

lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]

end Series

section Quotient

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}

private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩

variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}

private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]

variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]

lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq

end Quotient

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Growth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic growth and summability
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable

namespace Adele

open Place

lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)

lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl

lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))

lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]

variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _

variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh

end Adele
namespace Thesis

variable {f : Tests K}

lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => ite_eq_left hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply] <;> positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _

lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x

lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _

lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz

end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Poisson
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic Poisson summation
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (by fun_prop)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩

lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv

lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2

lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))

lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]

lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]

end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Zeta
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tate zeta for pure tensors
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

open CFT Idele

lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))

variable {f : Tests K}

lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (ite_eq_left rfl)
  exact ⟨Units.mk0 x hx', rfl⟩

lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t

variable (ψ : Hecke K)

lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩

lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩

lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩

lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..

lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs

lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs

lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2

lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Continuation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuation of Hecke L-functions
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis

variable (ψ : Hecke K)

private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dite_eq_left he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)

private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩

lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)

lemma L_eq_arch_mul_Z {s} (h : ψ.invArch s ≠ 0) :
    ψ.L ∅ s = ψ.invArch s * Z ψ.standard ψ s :=
  mero_eval (ψ.isL_empty_and_eq.1.nf (mem_univ s))
    ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch s) h).mpr
      (Z_nf _ ψ (mem_univ s))) (ψ.isL_empty_and_eq.2 s)

lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))

private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg

variable (S : Finset (FinPlace K))

private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)

private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs

private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (ite_eq_left hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => ite_eq_right hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    all_goals try with_reducible_and_instances rfl
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]

lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S

lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s

lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)

lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))

lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]

lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Positive
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Landau positivity via a closed exponential cone on the ray

If the restriction of an entire function to (1,∞) belongs to the pointwise closed
cone generated by nonnegative declining exponentials, then its derivatives on this
ray have alternating signs. Indeed even the cone is stable under negative forward
differences, hence under negative derivatives.

Combined with Mathlib's Taylor positivity, this gives an inequality between values at
0 and 2. Compare the variation for Dirichlet series in Mathlib.
-/

section
noncomputable section

open Set Filter
open scoped ComplexOrder Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau

variable {f g : Ray → ℂ}

lemma cone_nonneg (hf : f ∈ cone) (x) : 0 ≤ f x := by
  refine cone_induction (fun f => 0 ≤ f x) (isClosed_le continuous_const (continuous_apply x))
    le_rfl (fun _ _ => add_nonneg) ?_ hf
  intro c q hc hq
  exact mul_nonneg hc (by positivity)

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Ray → ℂ}
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hf : ∀ᶠ i in l, F i ∈ ringCone) :
    f ∈ ringCone :=
  cone_closed.mem_of_tendsto (tendsto_pi_nhds.mpr ht) hf

lemma geometric (hf : f ∈ ringCone) (hn : ∀ x, ‖f x‖ < 1) :
    (fun x => (1 - f x)⁻¹) ∈ ringCone := by
  refine limit (F := fun S => ∑ n ∈ S, f ^ n) (l := (atTop : Filter (Finset ℕ))) ?_
    (Eventually.of_forall fun S => ringCone.sum_mem fun n _ => ringCone.pow_mem hf n)
  intro x
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact hasSum_geometric_of_norm_lt_one (hn x)

lemma difference (hf : f ∈ cone) {h : ℝ} (hh : 0 ≤ h) (g : Ray → Ray)
    (hg : ∀ x, (g x:ℝ) = x + h) : (fun x => f x - f (g x)) ∈ cone := by
  refine cone_induction (fun f => (fun x => f x - f (g x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · exact cone_closed.preimage (f := fun (f : Ray → ℂ) x => f x - f (g x)) (by fun_prop)
  · simpa only [Pi.zero_apply, sub_self] using! cone.zero_mem
  · intro a b ha hb
    convert cone.add_mem ha hb using 1
    all_goals try with_reducible_and_instances rfl
    ext x; simp only [Pi.add_apply] <;> ring
  · intro c q hc hq
    have hn : 0 ≤ c * (1 - (q ^ (-h) : ℝ)) :=
      mul_nonneg hc (sub_nonneg.mpr (by
        exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hh)))
    convert term_mem hn hq using 1
    all_goals try with_reducible_and_instances rfl
    ext x
    simp only [term, hg, neg_add, Real.rpow_add (by positivity : 0 < q), Complex.ofReal_mul]
    ring

variable {F : ℂ → ℂ}

lemma neg_deriv (hF : (fun x : Ray => F x) ∈ cone) (hd : Differentiable ℂ F) :
    (fun x : Ray => -deriv F x) ∈ cone := by
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun h x => h⁻¹ • (F x - F ((x:ℝ) + h : ℝ))) ?_ ?_
  · intro x
    simpa only [← smul_neg, neg_sub] using
      (hd x).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact cone_mul (cone_const (by positivity))
      (difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))

lemma alternating (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (n : ℕ) :
    (fun x : Ray => (-1)^n * iteratedDeriv n F x) ∈ cone := by
  have ha (n) : Differentiable ℂ (iteratedDeriv n F) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa using! hF
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using neg_deriv (F := fun x => (-1)^n * iteratedDeriv n F x) ih ((ha n).const_mul _)

lemma zero_ne (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    F 0 ≠ 0 := by
  let two : Ray := ⟨2,show (1:ℝ) < 2 by norm_num⟩
  have ha (n) : 0 ≤ (-1)^n * iteratedDeriv n F 2 := by
    simpa [two] using cone_nonneg (alternating hF hd n) two
  have hpos : 0 < F 2 := lt_of_le_of_ne (by simpa using ha 0) (Ne.symm hn)
  exact (hpos.trans_le (hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => ha n) (show (0:ℂ) ≤ 2 by norm_num))).ne'

end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis Landau
open scoped ComplexOrder

open Polynomial in
private lemma prod_root {z : ℂ} (hz : 0 < orderOf z) (m : ℕ) (y : ℂ) :
    ∏ i ∈ Finset.range (orderOf z * m), (1 - z ^ i * y) = (1 - y ^ orderOf z) ^ m := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (α := y) (IsPrimitiveRoot.orderOf z) hz rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,one_pow] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp_rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← h]

private lemma cone_prod_roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    {f : Ray → ℂ} (hf : f ∈ ringCone) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∏ i ∈ Finset.range n, (1 - z ^ i * f x)⁻¹) ∈ ringCone := by
  obtain ⟨m,rfl⟩ := orderOf_dvd_of_pow_eq_one hz
  have hd := Nat.pos_of_mul_pos_right hn
  simp_rw [Finset.prod_inv_distrib, prod_root hd, ← inv_pow]
  exact ringCone.pow_mem (Landau.geometric (ringCone.pow_mem hf _) (fun x => by
    rw [Pi.pow_apply, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h x) hd.ne')) m

variable (ψ : Hecke K) (S : Finset (FinPlace K))

private lemma local_cone {v} (hv : ψ.Unramified v) :
    (fun x : Ray => ∏ i ∈ Finset.range (orderOf ψ), ((ψ ^ i).eulerDen v x)⁻¹) ∈ ringCone := by
  have hz : (ψ.euler v : ℂ) ^ orderOf ψ = 1 := by
    have h := hv.euler_pow (orderOf ψ)
    rw [pow_orderOf_eq_one, euler_one] at h
    exact_mod_cast h.symm
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  simp_rw [eulerDen, hv.euler_pow, IntermediateField.coe_pow]
  refine cone_prod_roots ψ.orderOf_pos hz (f := fun x => _ ^ (-(x:ℂ))) ?_ ?_
  · change _ ∈ cone
    convert term_mem zero_le_one hq.le using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    rw [term, one_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro x
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans x.2))

private lemma cycle_cone (hS : ∀ v ∉ S, ψ.Unramified v) :
    (fun x : Ray => ψ.cycleL S x) ∈ ringCone := by
  let f (v : FinPlace K) (x : Ray) :=
    ∏ i ∈ Finset.range (orderOf ψ), if v ∈ S then 1 else ((ψ ^ i).eulerDen v x)⁻¹
  refine Landau.limit (l := atTop) (F := fun T => ∏ v ∈ T, f v) ?_ ?_
  · intro x
    simp only [Finset.prod_apply, f, cycleL]
    simp_rw [Finset.prod_comm (t := Finset.range (orderOf ψ))]
    exact tendsto_finsetProd _ (fun i _ =>
      ((ψ ^ i).isL_proof S).euler x (by simpa using (show 1 < (x:ℝ) from x.2)))
  · refine Eventually.of_forall fun T => ringCone.prod_mem fun v _ => ?_
    unfold f
    by_cases hv : v ∈ S
    · simpa only [ite_eq_left hv, Finset.prod_const_one] using! ringCone.one_mem
    · simp only [ite_eq_right hv]
      exact ψ.local_cone (hS v hv)

private lemma cycle_order (hS : ∀ v ∉ S, ψ.Unramified v) (hne : S.Nonempty) :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  have hm (s) : ∀ i ∈ Finset.range (orderOf ψ), MeromorphicAt ((ψ ^ i).L S) s :=
    fun i _ => (((ψ ^ i).isL_proof S).nf (mem_univ s)).meromorphicAt
  rw [← meromorphicOrderAt_prod (hm 1)]
  change meromorphicOrderAt (ψ.cycleL S) 1 < 0
  by_contra! h
  have ha {s} (hs : s ≠ 1) : AnalyticAt ℂ (ψ.cycleL S) s :=
    Finset.analyticAt_prod _ (fun _ _ => L_analytic_proof _ _ _ (fun _ => hs))
  let F := toMeromorphicNFOn (ψ.cycleL S) univ
  have hn : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn ..
  have hg (s) : F =ᶠ[𝓝[≠] s] ψ.cycleL S :=
    MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (fun t _ => MeromorphicAt.prod (hm t)) (mem_univ _)
  have he {s} (hs : s ≠ 1) : F s = ψ.cycleL S s :=
    mero_eval (hn (mem_univ s)) (ha hs).meromorphicNFAt (hg s)
  have hd : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    apply (hn (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hg s)]
    by_cases hs : s = 1
    · rwa [hs]
    exact (ha hs).meromorphicOrderAt_nonneg
  have hc : (fun x : Ray => F x) ∈ ringCone := by
    convert ψ.cycle_cone S hS using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    exact he (by exact_mod_cast (show 1 < (x:ℝ) from x.2).ne')
  have h2 : F 2 ≠ 0 := by
    rw [he (by norm_num), cycleL, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => L_ne_proof _ _ _ (by norm_num)
  apply Landau.zero_ne hc hd h2
  rw [he zero_ne_one, cycleL, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr ψ.orderOf_pos)
  rw [pow_zero, L_excise_proof]
  obtain ⟨v,hv⟩ := hne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [eulerDen_zero]))

private lemma cycle_neg :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  obtain ⟨T,hT⟩ := outside_finset ψ.eventually_unramified
  let v := (Classical.arbitrary (PPlace K 2)).val
  have h := ψ.cycle_order (insert v T) (fun w hw => hT w
    (fun hw' => hw (Finset.mem_insert_of_mem hw'))) ⟨v,Finset.mem_insert_self ..⟩
  simp_rw [L_ord_one_eq_empty _ (insert v T)] at h
  simp_rw [L_ord_one_eq_empty _ S]
  exact h

lemma L_order_proof :
    meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  refine (L_ord_one_lower ψ S).eq_of_not_lt' ?_
  have h := ψ.cycle_neg S
  split
  · next he =>
    subst ψ
    simp at h
    intro hn
    exact h.not_ge (by simpa using wtInt_step hn)
  · next he =>
    intro hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ψ.orderOf_pos),pow_zero] at h
    have hm : 1 < orderOf ψ := lt_of_le_of_ne ψ.orderOf_pos (Ne.symm
      (orderOf_eq_one_iff.not.mpr he))
    refine h.not_ge (le_trans ?_ (add_le_add (L_ord_one_lower 1 S)
      (Finset.single_le_sum ?_ (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr hm⟩))))
    · rw [ite_eq_left rfl,pow_one]
      exact le_trans (by norm_num) (add_le_add le_rfl (wtInt_step (k := 0) hn))
    · intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have hpow := pow_ne_one_of_lt_orderOf hne (Finset.mem_range.mp hmem)
      simpa only [ite_eq_right hpow] using L_ord_one_lower (ψ ^ i) S

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_LTheory
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hecke L-functions at nonpositive integers; LTheory
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace CFT.Hecke
open Thesis

variable (ψ : Hecke K) [IsTotallyReal K]

private lemma dual_eq_zero {s : ℂ} (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1)
    (hz : Z ψ.standard ψ s = 0) : Z ψ⁻¹.standard ψ⁻¹ (1-s) = 0 := by
  obtain ⟨F,ha,h⟩ := ψ.dual_product
  let f := hat ψ⁻¹.standard
  have hf := ψ⁻¹.test_standard.hat
  have hloc : Z f ψ =ᶠ[𝓝[≠] (2:ℂ)] Z ψ.standard ψ * F := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with z hx
    exact h z _ _ (zero_lt_one.trans hx) (ψ.test_standard.Z_hasProd ψ hx) (hf.Z_hasProd ψ hx)
  have he := mero_eq (Z_nf f ψ).meromorphicOn
    ((Z_nf _ ψ).meromorphicOn.mul (fun z _ => (ha z).meromorphicAt)) hloc s
  have he' := mero_eval (Z_nf f ψ (mem_univ s))
    (((ψ.test_standard.Z_analytic ψ s hs).mul (ha s)).meromorphicNFAt) he
  rw [ψ⁻¹.test_standard.Z_fe, inv_inv, sub_sub_cancel]
  exact he'.trans (by rw [Pi.mul_apply,hz,zero_mul])

private lemma special_ne (n : ℤ) (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 := by
  have ha := ψ.invArch_ne_int n h
  have hs : ψ = 1 → (n:ℂ) ≠ 0 ∧ (n:ℂ) ≠ 1 := by
    rintro rfl
    exact ⟨fun he => ha (by rw [he,invArch_one_zero]),
      by exact_mod_cast (hn.trans_lt zero_lt_one).ne⟩
  rw [L_eq_arch_mul_Z _ ha]
  refine mul_ne_zero ha ?_
  intro hz
  have hd : (ψ⁻¹).L ∅ (1-n) = 0 := by
    have ha' := (ψ⁻¹).invArch_ne (s := 1-n)
      (by simpa using (show (n:ℝ) < 1 by exact_mod_cast hn.trans_lt zero_lt_one))
    rw [L_eq_arch_mul_Z _ ha', ψ.dual_eq_zero hs hz, mul_zero]
  rcases hn.lt_or_eq with hlt | rfl
  · exact L_ne_proof _ _ _ (by simp; exact_mod_cast (show 1 < 1 - n by omega)) hd
  · have he : ψ⁻¹ ≠ 1 := fun he => (hs (by simpa using he)).1 (by simp)
    have hord := L_order_proof (ψ⁻¹) ∅
    rw [ite_eq_right he] at hord
    exact ((isL_proof _ _).nf (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mp hord
      (by simpa using hd)

end CFT.Hecke

theorem Thesis.assemblyStepLTheory : Thesis.LTheory where
  properties ψ := {
    isL := ψ.isL_proof
    excise := ψ.L_excise_proof
    analytic := ψ.L_analytic_proof
    ne := ψ.L_ne_proof
    order := ψ.L_order_proof
    ne_special := ψ.special_ne
    den_ne := fun v _ h => ψ.den_ne v h
  }

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.principal_countable _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSigmaFiniteClassSlice _root_.OAI.NumberTheory.Transcendence.Arith.Idele.principal_countable _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zetaTwist_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting the Hecke critical-line assertion

We compare the place-indexed idèles of `Transcendence.Arith` with
the units of Mathlib's adèle ring. Pullback along the comparison map
preserves the Euler factors of finite-order Hecke characters.
Invariance of those factors under field isomorphisms lets us
transport the assertion from subfields of ℂ to any number field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField OAI.NumberTheory.Transcendence Arith Filter

variable {K : Type} [Field K] [NumberField K]

namespace HeckeTransport

/-! ### Comparison on idèles -/

section Finite
variable (v : FinPlace K)

lemma surjective_finiteMap : Function.Surjective (finiteMap v) := by
  have proper : IsProperMap (finiteMap v) := by
    -- Proper since the two norms are related by taking positive powers.
    apply isProperMap_of_comp_of_t2 (continuous_finiteMap v)
      (continuous_norm.rpow_const (p := (v.deg : ℝ)⁻¹) (fun _ => .inr (by positivity)))
    convert isProperMap_dist (0 : v.place.Completion) using 1
    all_goals try with_reducible_and_instances rfl
    ext x
    rw [Function.comp_apply, norm_finiteMap, dist_zero_left,
      Real.pow_rpow_inv_natCast (norm_nonneg _) v.deg_pos.ne']
  intro y
  exact v.denseRange_algebraMap K |>.induction_on y proper.isClosedMap.isClosed_range
    (fun t => ⟨_, finiteMap_algebraMap v t⟩)

/-- Comparison of valuation and additive order in the two conventions. -/
lemma valuation_finiteMap_iff (x : v.place.Completionˣ) (n : ℤ) :
    Valued.v (finiteMap v x) = WithZero.exp (-n) ↔ v.ord x = n := by
  -- Compare with a global element of order n.
  obtain ⟨t, ht⟩ := v.exists_abv_eq_step_zpow (-n)
  let y := algebraMap K v.place.Completion t
  have hn : ‖y‖ = v.step ^ (-n) := (Place.norm_algebraMap _ _).trans ht
  have hv : Valued.v (finiteMap v y) = WithZero.exp (-n) := by
    rw [finiteMap_algebraMap]
    exact (v.valuedAdicCompletion_eq_valuation' t).trans ((v.abv_eq_step_zpow_iff t _).mp ht)
  rw [v.ord_eq_iff, ← hv, ← hn]
  rw [le_antisymm_iff, ← Valued.toNormedField.norm_le_iff,
    ← Valued.toNormedField.norm_le_iff, ← le_antisymm_iff,
    norm_finiteMap, norm_finiteMap, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) v.deg_pos.ne']

lemma surjective_localUnits : Function.Surjective (localUnits v) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ (surjective_finiteMap v) inferInstance

end Finite

section Global

open scoped Classical in
lemma ideleMap_single (v : FinPlace K) (x) :
    ideleMap (Idele.single (.fin v) x) = ideleSingle v (localUnits v x) := by
  apply Units.ext
  refine Prod.ext ?_ (IsDedekindDomain.FiniteAdeleRing.ext K ?_)
  · funext w
    change infiniteMap w ((Idele.single (.fin v) x) (.inf w)) = 1
    rw [Idele.single_ne (by simp), Units.val_one, map_one]
  · intro w
    change localComponent w (Idele.single (.fin v) x (.fin w)) =
      RestrictedProduct.mulSingle
        (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K) v (localComponent v x) w
    by_cases h : w = v
    · subst w
      rw [Idele.single_same, RestrictedProduct.mulSingle_eq_same]
    · rw [Idele.single_ne (by simpa), map_one, RestrictedProduct.mulSingle_eq_of_ne _ _ h]

end Global

open scoped Classical

/-! ### Comparison on characters -/

variable (χ : HeckeCharacter K)

lemma component_asHecke (v : FinPlace K) (x) :
    ((asHecke χ).component (.fin v) x : ℂ) = χ.character (ideleSingle v (localUnits v x)) :=
  congrArg χ.character (ideleMap_single v x)

lemma asHecke_unramified (v : FinPlace K) :
    (asHecke χ).Unramified v ↔ IsUnramifiedAt χ v := by
  rw [CFT.Hecke.unramified_iff, IsUnramifiedAt, (surjective_localUnits v).forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa using! (valuation_finiteMap_iff v x 0).symm
  · rw [← component_asHecke]
    exact Subtype.ext_iff

theorem euler_asHecke : HasHeckeEulerFactors χ (asHecke χ).eulerDen where
  exists_uniformizer (v : FinPlace K) :=
    ⟨localUnits v v.uniformizer, (valuation_finiteMap_iff _ _ 1).mpr v.ord_uniformizer⟩
  formula v u hu s := by
    obtain ⟨x, rfl⟩ := surjective_localUnits v u
    have hx := (valuation_finiteMap_iff v x 1).mp hu
    rw [CFT.Hecke.eulerDen, ← asHecke_unramified, ← component_asHecke]
    split
    · next h => rw [h.component_eq, hx, zpow_one]
    · next h => simp [CFT.Hecke.euler, h]

/-! ### Transport along isomorphisms -/

variable {F : Type} [Field F] [NumberField F]

lemma euler_baseChange_equiv (ψ : CFT.Hecke K) (e : K ≃+* F) (w : FinPlace F) :
    (ψ.baseChange e.toRingHom).euler w = ψ.euler (w.comap e.toRingHom) := by
  by_cases hv : ψ.Unramified (w.comap e.toRingHom)
  · rw [hv.euler_baseChange rfl, FinPlace.relF_equiv, pow_one]
  · have hw : ¬ (ψ.baseChange e.toRingHom).Unramified w := by
      intro h
      have hw : (w.comap e.toRingHom).comap e.symm.toRingHom = w :=
        (finPlaceEquiv e).symm_apply_apply w
      have := h.baseChange hw
      rw [← CFT.Hecke.baseChange_comp,
        show e.symm.toRingHom.comp e.toRingHom = RingHom.id K from
          RingHom.ext e.symm_apply_apply, CFT.Hecke.baseChange_id] at this
      exact hv this
    rw [CFT.Hecke.euler, ite_eq_right hw, CFT.Hecke.euler, ite_eq_right hv]

lemma transport [Thesis.LTheory.{0}] (ψ : CFT.Hecke K)
    (S : Finset (FinPlace K)) (e : K ≃+* F) :
    IsLFunction ψ.eulerDen S
      ((ψ.baseChange e.toRingHom).L ((finPlaceEquiv e).symm.finsetCongr S)) where
  nf := CFT.Hecke.L_meromorphicNFOn ..
  ne _ hs := CFT.Hecke.L_ne_zero _ _ hs
  euler s hs := by
    apply (finPlaceEquiv e).hasProd_iff.mp
    convert (ψ.baseChange e.toRingHom).L_hasProd ((finPlaceEquiv e).symm.finsetCongr S) hs using 1
    all_goals try with_reducible_and_instances rfl
    funext w
    rw [Function.comp_apply, CFT.Hecke.eulerDen, absNorm_finPlaceEquiv, CFT.Hecke.eulerDen,
      euler_baseChange_equiv, ← finPlaceEquiv_apply]
    simp

end HeckeTransport

open HeckeTransport

/-- The Hecke corollary in terms of idèles and ℂ-valued characters
follows from the corresponding critical-line assertion for subfields of ℂ. -/
theorem heckeCriticalStrip_of_nonvanishing [Thesis.LTheory.{0}]
    (h : HeckeNonvanishing) : HeckeCriticalStrip := by
  intro K _ _ χ
  refine ⟨_, euler_asHecke χ, fun S => ?_⟩
  -- Embed the base number field into ℂ.
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv _ _ e
  let ψ := (asHecke χ).baseChange e.toRingHom
  let T := (finPlaceEquiv e).symm.finsetCongr S
  have hol {s : ℂ} (hs : s.re < 1) : AnalyticAt ℂ (ψ.L T) s :=
    ψ.L_analyticAt T (fun _ => ne_of_apply_ne Complex.re hs.ne)
  exact ⟨ψ.L T, transport (asHecke χ) S e, fun _ _ => hol,
    fun s lo hi off => ⟨hol hi, h i.fieldRange ψ T s lo hi off⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerMackey
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mackey for invariants

Restrict an induction to D and take D-invariants. Evaluation on
double coset representatives identifies with the product of spaces
of subgroup invariants.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k G H ι : Type} [Field k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H]
  (A : Artin k H) (f : H →* G) (ho : IsOpenMap f)
  (D : Subgroup G)
  (r : ι → G) (S : ι → Subgroup H)

private lemma right_fixed (v : (A.coind f ho).invariants D) (g : G) (d : D) :
    A.eval f ho (g*d) v.val = A.eval f ho g v.val := by
  rw [← eval_rho, ((A.coind f ho).mem_invariants D).mp v.prop _ d.prop]

lemma finrank_coind_invariants [Fintype ι]
    (cover : ∀ g, ∃ (i : ι) (h : H) (d : D), f h * (r i * d) = g)
    (stab : ∀ i j h, (r j)⁻¹ * (f h * r i) ∈ D ↔ i = j ∧ h ∈ S i) :
    Module.finrank k ((A.coind f ho).invariants D) =
      ∑ i, Module.finrank k (A.invariants (S i)) := by
  have hv (v : (A.coind f ho).invariants D) (i : ι) :
      A.eval f ho (r i) v.val ∈ A.invariants (S i) := by
    rw [mem_invariants]
    intro h hh
    simpa only [mul_inv_cancel_left, eval_mul] using
      right_fixed A f ho D v (r i) ⟨_,(stab i i h).mpr ⟨rfl,hh⟩⟩
  let T : ((A.coind f ho).invariants D) →ₗ[k] (∀ i, A.invariants (S i)) := {
    toFun v i := ⟨_, hv v i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  suffices b : Function.Bijective T from
    (LinearEquiv.ofBijective T b).finrank_eq.trans (Module.finrank_pi_fintype k)
  constructor
  · intro v v' e
    refine Subtype.ext (A.eval_ext f ho fun g => ?_)
    obtain ⟨i,h,d,rfl⟩ := cover g
    rw [eval_mul,eval_mul,right_fixed,right_fixed]
    exact congrArg (A.ρ h) (congrArg Subtype.val (congrFun e i))
  intro x
  have cover' := cover
  choose i h d hd using cover'
  let F (g : G) := A.ρ (h g) (x (i g)).val
  have spec (j : ι) (t : H) (u : D) :
      F (f t * (r j * u)) = A.ρ t (x j).val := by
    generalize he : f t * (r j * u) = g
    have ht : i g = j ∧ t⁻¹ * h g ∈ S (i g) := by
      rw [← stab, map_mul, map_inv]
      have eq : (r j)⁻¹ * ((f t)⁻¹ * f (h g) * r (i g)) = u.val * (d g).val⁻¹ := by
        apply (mul_right_cancel (b := (d g).val))
        simp only [mul_assoc,hd,inv_mul_cancel,mul_one]
        rw [inv_mul_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,he]
      rw [eq]
      exact (u * (d g)⁻¹).prop
    rw [← ht.1]
    have := (A.mem_invariants _).mp (x (i g)).prop _ ht.2
    nth_rw 1 [← this, ← rho_mul_apply, mul_inv_cancel_left]
  have hf (t : H) (g : G) : F (f t * g) = A.ρ t (F g) := by
    obtain ⟨j,s,u,rfl⟩ := cover g
    rw [spec, ← mul_assoc, ← map_mul,spec,rho_mul_apply]
  let v : (A.coind f ho).V := ⟨F,hf⟩
  have hv : v ∈ (A.coind f ho).invariants D := by
    intro u
    refine Subtype.ext (funext fun g => ?_)
    change F (g * u) = F g
    obtain ⟨j,s,t,rfl⟩ := cover g
    rw [spec,mul_assoc,mul_assoc]
    exact spec j s (t*u)
  refine ⟨⟨v,hv⟩,funext fun j => Subtype.ext ?_⟩
  change F (r j) = _
  simpa using spec j 1 1

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerPolynomial
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler polynomials via root multiplicity

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Euler
open Polynomial

variable {k : Type*} [Field k]


private lemma change_root (T : k[X] → k[X]) (hm : ∀ P Q, T (P*Q) = T P * T Q)
    (a b : k) (hr : ∀ P, (T P).IsRoot a ↔ P.IsRoot b)
    (hs : rootMultiplicity a (T (X - C b)) = 1)
    (P : k[X]) (h : P ≠ 0) (hne : T P ≠ 0) :
    rootMultiplicity a (T P) = rootMultiplicity b P := by
  induction n : rootMultiplicity b P generalizing P with
  | zero =>
    apply rootMultiplicity_eq_zero
    rw [hr]
    rw [← rootMultiplicity_pos h, n]; exact lt_irrefl _
  | succ n ih =>
    classical
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr ((rootMultiplicity_pos h).mp (by show 0 < rootMultiplicity b P; omega))
    rw [rootMultiplicity_mul h, rootMultiplicity_X_sub_C,ite_eq_left rfl] at n
    rw [hm] at hne ⊢
    rw [rootMultiplicity_mul hne, hs, ih Q (right_ne_zero_of_mul h)
      (right_ne_zero_of_mul hne) (by omega)]
    omega

lemma rootMultiplicity_reverse (P : k[X]) (h : P ≠ 0) (a : k) (ha : a ≠ 0) :
    rootMultiplicity a P.reverse = rootMultiplicity a⁻¹ P := by
  have hr (Q : k[X]) : Q.reverse.IsRoot a ↔ Q.IsRoot a⁻¹ := by
    let := invertibleOfNonzero (inv_ne_zero ha)
    have := eval₂_reverse_eq_zero_iff (RingHom.id k) a⁻¹ Q
    rw [invOf_eq_inv, inv_inv] at this
    exact this
  refine change_root _ reverse_mul_of_domain a _ hr ?_ _ h (reverse_eq_zero.not.mpr h)
  have h' := reverse_eq_zero.not.mpr (X_sub_C_ne_zero a⁻¹)
  apply le_antisymm
  · have he := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ a) h'
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at he
    exact he.trans ((reverse_natDegree_le _).trans (by rw [natDegree_X_sub_C]))
  · exact (rootMultiplicity_pos h').mpr ((hr _).mpr (by simp))


namespace Good

variable {P Q : k[X]}

lemma ne (h : Good P) : P ≠ 0 := fun e => one_ne_zero (by rw [← h.eval,e,eval_zero])

lemma one : Good (1 : k[X]) where
  eval := eval_one
  finite a ha := by simp at ha

lemma mul (h : Good P) (h' : Good Q) : Good (P * Q) where
  eval := by rw [_root_.Polynomial.eval_mul,h.eval,h'.eval,one_mul]
  finite a ha := by
    have : P.IsRoot a ∨ Q.IsRoot a := by simpa using ha
    exact this.elim (h.finite a) (h'.finite a)

lemma comp (h : Good P) {n : ℕ} (hn : 0 < n) : Good (P.comp (X ^ n)) where
  eval := by rw [eval_comp,eval_pow,eval_X,zero_pow hn.ne',h.eval]
  finite a ha := by
    rw [IsRoot,eval_comp,eval_pow,eval_X] at ha
    exact (h.finite _ ha).of_pow hn.ne'

lemma mult_comp [CharZero k] (h : Good P) {n : ℕ} (hn : 0 < n)
    (a : k) (ha : a ≠ 0) :
    rootMultiplicity a (P.comp (X ^ n)) = rootMultiplicity (a ^ n) P := by
  refine change_root (·.comp (X ^ n)) (fun P Q => mul_comp ..) a _
    (fun P => by simp [IsRoot]) ?_ P h.ne (h.comp hn).ne
  rw [sub_comp,X_comp,C_comp]
  have he := X_pow_sub_C_ne_zero hn (a ^ n)
  refine le_antisymm (not_lt.mp ?_) ((rootMultiplicity_pos he).mpr (by simp))
  rw [one_lt_rootMultiplicity_iff_isRoot he]
  rw [derivative_sub, derivative_X_pow, derivative_C]
  simp [IsRoot,ha,hn.ne']


variable {ι : Type*}

lemma finset {s : Finset ι} {f : ι → k[X]} (h : ∀ i ∈ s, Good (f i)) :
    Good (∏ i ∈ s, f i) :=
  Finset.prod_induction _ Good (fun _ _ => mul) one h

lemma mult_finset {s : Finset ι} {f : ι → k[X]} (h : ∀ i ∈ s, Good (f i)) (a : k) :
    rootMultiplicity a (∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have hs : ∀ i ∈ s, Good (f i) := fun _ hm => h _ (Finset.mem_insert_of_mem hm)
    rw [Finset.prod_insert hi, rootMultiplicity_mul (hi'.mul (finset hs)).ne, ih hs, Finset.sum_insert hi]

lemma finite_of_mem_roots (h : Good P) {a} (ha : a ∈ P.roots) : IsOfFinOrder a :=
  h.finite _ ((mem_roots h.ne).mp ha)

variable [IsAlgClosed k]

lemma factor (h : Good P) :
    P = (P.roots.map (fun a => 1 - C a⁻¹ * X)).prod := by
  let R := (P.roots.map (fun a => 1 - C a⁻¹ * X)).prod
  let c := P.leadingCoeff * (P.roots.map (fun a => -a)).prod
  have hf : P = C c * R := by
    refine (IsAlgClosed.splits P).eq_prod_roots.trans ?_
    rw [map_mul, mul_assoc, map_multiset_prod,Multiset.map_map]
    unfold R
    rw [← Multiset.prod_map_mul]
    refine congrArg (fun s => C P.leadingCoeff * Multiset.prod s)
      (Multiset.map_congr rfl fun a ha => ?_)
    rw [Function.comp_apply,map_neg,neg_mul,mul_sub,mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (h.finite_of_mem_roots ha).isUnit.ne_zero, map_one,one_mul, neg_sub]
  have hc : c = 1 := by
    have e : R.eval 0 = 1 := by simp [R,eval_multiset_prod]
    have := h.eval
    rwa [hf,_root_.Polynomial.eval_mul,eval_C,e,mul_one] at this
  exact hf.trans (by rw [hc,map_one,one_mul])

lemma ext (h : Good P) (h' : Good Q)
    (e : ∀ a : k, IsOfFinOrder a → rootMultiplicity a P = rootMultiplicity a Q) : P = Q := by
  classical
  have he : P.roots = Q.roots := by
    refine Multiset.ext.mpr fun a => ?_
    rw [count_roots,count_roots]
    by_cases ha : IsOfFinOrder a
    · exact e a ha
    · rw [rootMultiplicity_eq_zero (mt (h.finite a) ha),rootMultiplicity_eq_zero (mt (h'.finite a) ha)]
  rw [h.factor,h'.factor,he]

end Good

open Module End
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [CharZero k] (T : Module.End k V)

lemma mult_reverse_charpoly (h : IsOfFinOrder T) (a : k) (ha : a ≠ 0) :
    rootMultiplicity a T.charpoly.reverse = finrank k (T.eigenspace a⁻¹) := by
  have hs : (X ^ orderOf T - 1 : k[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr h.orderOf_pos.ne')
  have ht : T.IsSemisimple :=
    isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree (by simp)
  rw [rootMultiplicity_reverse T.charpoly T.charpoly_monic.ne_zero a ha,
    ← LinearMap.finrank_maxGenEigenspace_eq,
    (isFinitelySemisimple_iff_isSemisimple.mpr ht).maxGenEigenspace_eq_eigenspace]


lemma good_reverse_charpoly (h : IsOfFinOrder T) : Good T.charpoly.reverse := by
  have he : T.charpoly.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact T.charpoly_monic
  refine ⟨he,?_⟩
  intro a ha
  have hz : a ≠ 0 := by rintro rfl; exact one_ne_zero (he.symm.trans ha)
  have hm := (rootMultiplicity_pos (reverse_eq_zero.not.mpr T.charpoly_monic.ne_zero)).mpr ha
  rw [mult_reverse_charpoly T h a hz, Module.finrank_pos_iff] at hm
  obtain ⟨x,hx⟩ := exists_ne (0 : T.eigenspace a⁻¹)
  have hp (n : ℕ) : (T^n) x.val = (a⁻¹^n) • x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply,ih,map_smul,mem_eigenspace_iff.mp x.prop,pow_succ,smul_smul]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf T,h.orderOf_pos,?_⟩
  rw [← inv_eq_one, ← inv_pow]
  exact smul_left_injective k (Subtype.coe_ne_coe.mpr hx) (by
    dsimp only
    rw [one_smul, ← hp,pow_orderOf_eq_one]; rfl)

end Artin.Euler

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_GalLocalLemmas
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois character finite local API

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma isUnramified_finPlace : χ.IsUnramified (finPlace K ι) ↔ inertiaAt K ι ≤ χ.ker :=
  inertiaGroup_le_normal ..

variable {χ ι}

lemma IsUnramified.atPrime_eq (hu : χ.IsUnramified (finPlace K ι))
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    χ.atPrime (finPlace K ι) = χ g := by
  rw [atPrime, ite_eq_left hu]
  obtain ⟨σ,hσ⟩ := conjFrob_pointAt K ι
  have hg' := (hσ.arith g).mp hg
  have h := (arithFrobAt_spec K (pointAt (finPlace K ι)))
  have d := hu ((h.iff_inv_mul_mem _).mp hg')
  rw [← ker_toUnits, MonoidHom.mem_ker, inv_inv, map_mul, map_inv,
    mul_inv_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm (χ.toUnits σ), mul_inv_cancel_right] at d
  exact congrArg Units.val d

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerTwist
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists locally unramified with prescribed value

Variant of `CFT.Twisting` test construction, generalized from
character values to arbitrary roots of unity; reuses order argument.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT
open Descent Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinPlace K)
  {m : ℕ} (φ : (ZMod m)ˣ →* qbar)
  (hm : ¬ v.resPrime.val ∣ m)

include hm in
private lemma mod_frob :
    (modCyc m (arithFrob v)).val = v.asIdeal.absNorm := by
  simpa [resCard_eq_absNorm] using (arithFrobAt_spec K (pointAt v)).modCyc_inv hm

include hm in
private lemma atPrime_cyc :
    (cycChar K φ).atPrime v = φ (modCyc m (arithFrob v)) := by
  have hu : (cycChar K φ).IsUnramified v := by
    rintro _ ⟨g,hg,rfl⟩
    change φ (modCyc m (resQ (pointAt v) g)) = 1
    exact (congrArg φ (modCyc_inertia (pointAt v) hg hm)).trans (map_one _)
  rw [Char.atPrime, ite_eq_left hu]; rfl

private lemma power_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega


theorem exists_atPrime (z : qbar) (hz : IsOfFinOrder z) :
    ∃ χ : GalChar K, χ.atPrime v = z ∧
      ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (e : K ≤ L) (w : FinPlace L),
        w.comap (inc e) = v → (χ.baseChange e).atPrime w = z ^ w.relF (inc e) := by
  let q := v.asIdeal.absNorm
  have he : q = v.resPrime.val ^ v.f := v.absNorm_eq
  have hp := v.resPrime.property
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt v.f_pos.ne'
  let m := q ^ orderOf z - 1
  have hqd := one_lt_pow₀ hq hz.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ v.resPrime.val ∣ m := by
    have ha : v.resPrime.val ∣ q := he.symm ▸ dvd_pow_self _ v.f_pos.ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha hz.orderOf_pos.ne'))
  have ho := power_test hq hz.orderOf_pos _ (mod_frob v hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m (arithFrob v)) (z := z)
    (by rw [ho,pow_orderOf_eq_one])
  refine ⟨cycChar K φ,(atPrime_cyc v φ hm).trans hφ,?_⟩
  rintro L _ e w hw
  have hm' : ¬w.resPrime.val ∣ m := by rwa [← hw, FinPlace.resPrime_comap] at hm

  have hr : modCyc m (arithFrob w) = modCyc m (arithFrob v) ^ w.relF (inc e) :=
    Units.ext (by rw [mod_frob w hm', Units.val_pow_eq_pow_val, mod_frob v hm, FinPlace.absNorm_relF hw,
      Nat.cast_pow])
  change (cycChar L φ).atPrime w = _
  rw [atPrime_cyc w φ hm', hr, map_pow, hφ]

end Arith.CFT

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerMultiplicity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler multiplicity by local rank of twist

Given finite place v, take a Galois character unramified at v with
value z on arithmetic Frobenius. The multiplicity of z in the
Euler polynomial equals the local rank of the representation
twisted by this character. Also deduce independence of Frobenius choices.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial Representation
namespace Artin
open Arith Local

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin qbar G) (χ : CFT.Char G)

theorem character_twist :
    (A.twist χ).character = A.character * χ := by
  funext g
  rw [Pi.mul_apply,mul_comm,character_apply,character_apply]
  exact (LinearMap.trace qbar _).map_smul _ _

theorem character_twist_tensor :
    (A.twist χ).character = (A.tensor χ.toArtin).character := by
  rw [character_twist,character_tensor,χ.toArtin_character]


theorem twist_fixed (g : G) (x : A.V) :
    (A.twist χ).ρ g x = x ↔ A.ρ g x = (χ g)⁻¹ • x := by
  rw [eq_inv_smul_iff₀ (χ.ne_zero g)]
  rfl

omit [IsTopologicalGroup G] in
lemma eulerWith_of_acts (H : Subgroup G) (g : G) (hg)
    (c : qbar) (hc : A.Acts g c) :
    A.eulerWith H g hg =
      ((X + C (-c)) ^ Module.finrank qbar (A.invariants H)).reverse := by
  have e : A.onInvariants H g hg = 0 - (-c) • 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = 0 - (-c) • x.val
    rw [hc.apply, neg_smul, sub_neg_eq_add, zero_add]
  rw [eulerWith, e, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, pow_comp, X_comp]

lemma stab_closed (x : A.V) : IsClosed (A.stab x : Set G) :=
  (A.stab x).isClosed_of_isOpen ((A.stab x).isOpen_of_mem_nhds
    (Filter.mem_of_superset (A.isOpen_ker.mem_nhds A.ρ.ker.one_mem)
      (fun _ hg => LinearMap.congr_fun hg x)))

lemma onInvariants_finite [CompactSpace G] (H : Subgroup G) (g : G) (hg) :
    IsOfFinOrder (A.onInvariants H g hg) := by
  obtain ⟨n,hn,h⟩ := A.uniform_order
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  rw [onInvariants, Module.End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h g) _)

end

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin qbar (GK K)) (v : FinPlace K)
  {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K}

lemma mem_decomp_invariants (hg : IsGeoFrobK K ι g⁻¹) (x : A.V) :
    x ∈ A.invariants (decompAt K ι) ↔ x ∈ A.invariants (inertiaAt K ι) ∧ A.ρ g x = x := by
  rw [mem_invariants,mem_invariants]
  exact ⟨fun h => ⟨fun _ ht => h _ (inertiaAt_le_decompAt K ι ht),
    h g ((decompAt K ι).inv_mem_iff.mp hg.mem_decompAt)⟩,
    fun h _ ht => hg.decompAt_le (A.stab_closed x) h.1 ((A.stab x).inv_mem h.2) ht⟩

omit [NumberField K] in
lemma good_eulerWith (H : Subgroup (GK K)) (t : GK K) (ht) :
    Euler.Good (A.eulerWith H t ht) :=
  Euler.good_reverse_charpoly _ (A.onInvariants_finite H t ht)

lemma good_localPoly : Euler.Good (A.localPoly v) := A.good_eulerWith ..

lemma mult_eulerWith (hg : IsGeoFrobK K ι g⁻¹)
    (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime (finPlace K ι) = z) :
    rootMultiplicity z (A.eulerWith _ g (normalizes_inertia hg)) =
      (A.twist χ).localRank (finPlace K ι) := by
  have hu := (χ.atPrime_ne_zero_iff _).mp (e.symm ▸ hz)
  have hk := (χ.isUnramified_finPlace ι).mp hu
  have hχ := (hu.atPrime_eq hg).symm.trans e
  let I := A.invariants (inertiaAt K ι)
  let W := (A.onInvariants _ g (normalizes_inertia hg)).eigenspace z⁻¹
  have he : W.map I.subtype = ((A.twist χ).invariants (decompAt K ι) : Submodule qbar A.V) := by
    ext x
    have hi : x ∈ (A.twist χ).invariants (inertiaAt K ι) ↔ x ∈ I := by
      unfold I
      rw [mem_invariants,mem_invariants]
      exact forall_congr' fun t => forall_congr' fun ht => by
        rw [twist_fixed, show χ t = 1 from hk ht,inv_one,one_smul]
    rw [Submodule.mem_map,mem_decomp_invariants _ hg,hi,twist_fixed,hχ]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.prop,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),rfl⟩
  rw [localRank_finPlace, eulerWith,
    Euler.mult_reverse_charpoly _ (A.onInvariants_finite ..) z hz]
  exact ((Submodule.equivMapOfInjective I.subtype I.subtype_injective W).trans
    (LinearEquiv.ofEq _ _ he)).finrank_eq

theorem mult_localPoly (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime v = z) :
    rootMultiplicity z (A.localPoly v) = (A.twist χ).localRank v := by
  simpa only [finPlace_pointAt] using!
    A.mult_eulerWith (arithFrobAt_spec K (pointAt v)) χ z hz (by rwa [finPlace_pointAt])

theorem localPoly_finPlace (hg : IsGeoFrobK K ι g⁻¹) :
    A.localPoly (finPlace K ι) = A.eulerWith _ g (normalizes_inertia hg) := by
  refine (A.good_localPoly _).ext (A.good_eulerWith ..) fun z hz => ?_
  obtain ⟨χ,e,-⟩ := CFT.exists_atPrime (finPlace K ι) z hz
  rw [mult_localPoly _ _ χ z hz.isUnit.ne_zero e, mult_eulerWith _ hg χ z hz.isUnit.ne_zero e]


lemma isAdditive_twistLocalRank (χ : CFT.GalChar K) :
    IsAdditive (fun A => (twist A χ).localRank v) where
  base := (localRank_congr v (B := null _ _) (by simp [character_twist])).trans (by simp)
  congr h := localRank_congr v (by rw [character_twist, character_twist,h])
  prod A B := by
    rw [← localRank_prod]
    exact localRank_congr v (by simp [character_twist,add_mul])

lemma isMultiplicative_localPoly :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.localPoly v) where
  base := (good_localPoly ..).ext .one fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [mult_localPoly _ v χ z hz.isUnit.ne_zero e,(isAdditive_twistLocalRank v χ).base]
    exact (rootMultiplicity_eq_zero (by simp)).symm
  congr h := (good_localPoly ..).ext (good_localPoly ..) fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).congr h
  prod A B := by
    have h := (A.good_localPoly v).mul (B.good_localPoly v)
    refine (good_localPoly ..).ext h fun z hz => ?_
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [rootMultiplicity_mul h.ne]
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).prod A B

variable (χ : CFT.GalChar K)
open scoped Classical

omit [NumberField K] in
lemma invariants_char (H : Subgroup (GK K)) :
    Module.finrank qbar (χ.toArtin.invariants H) = if H ≤ χ.ker then 1 else 0 := by
  have he : Module.finrank qbar (χ.toArtin.invariants H) = χ.toArtin.dim ↔ H ≤ χ.ker := by
    rw [← χ.toArtin_ker, ← invariants_top_iff]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h,finrank_top]; rfl⟩
  have hl : Module.finrank qbar (χ.toArtin.invariants H) ≤ χ.toArtin.dim := Submodule.finrank_le _
  rw [χ.toArtin_dim] at he hl
  rw [← he]
  split
  · assumption
  · omega

lemma localPoly_char :
    χ.toArtin.localPoly v = 1 - C (χ.atPrime v) * X := by
  rw [localPoly, eulerWith_of_acts _ _ _ _ _ (χ.acts _), invariants_char,
    CFT.Char.atPrime, CFT.Char.IsUnramified]
  have reverse_one : reverse (1 : Polynomial qbar) = 1 := by rw [← C_1, reverse_C]
  have reverse_X : reverse (X : Polynomial qbar) = 1 := by rw [← mul_one X, reverse_X_mul, reverse_one]
  split
  · rw [pow_one,reverse_add_C]
    simp [sub_eq_add_neg, reverse_X]
    try exact neg_mul _ _
  · simp [reverse_one]

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerInduction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local induction

Double cosets of the decomposition group correspond to places above the
given one; stabilizer corresponds to the decomposition group upstairs.
Thus ranks for induction are sums of ranks. Applying also to twists,
obtain induction of Euler polynomials by root multiplicities.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local
namespace Artin

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
  (e : F ≤ L) (v : FinPlace F)

namespace Double

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

theorem point_above (r : GK F) :
    finPlace L (point ι r) ∈ above e (finPlace F ι) := by
  rw [mem_above,comap_finPlace]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre ι r⁻¹)).symm


theorem exists_point (w : above e (finPlace F ι)) :
    ∃ r : GK F, finPlace L (point ι r) = w := by
  have hw := (mem_above ..).mp w.prop
  have hp : w.val.resPrime.val = p := by
    rw [← FinPlace.resPrime_comap (inc e), hw, resPrime_finPlace]
  obtain ⟨κ,hκ⟩ := pPlace_surjective L p ⟨w,hp⟩
  have hk : finPlace L κ = w := congrArg Subtype.val hκ
  rw [← hk,comap_finPlace] at hw
  obtain ⟨g,r,rfl⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp hw.symm)
  refine ⟨r⁻¹,?_⟩
  rw [← hk,point,inv_inv]
  exact (finPlace_eq_iff ..).mpr (samePlace_post _ _ g)

omit [NumberField F] [NumberField L] in
theorem relate (a b : GK F) (t : GK L) :
    b⁻¹ * (inclusion_GK e t * a) ∈ decompAt F ι ↔
      ∀ x : qbar, ‖point ι b (t.val x)‖ = ‖point ι a x‖ := by
  rw [decompAt,mem_range_resK,(a⁻¹).val.surjective.forall]
  exact forall_congr' fun x => by
    have hx : a.val ((a⁻¹).val x) = x :=
      (DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel a)) x)
    change (‖point ι b (t.val (a.val ((a⁻¹).val x)))‖ = ‖point ι a x‖) ↔ _
    rw [hx]

variable (r : above e (finPlace F ι) → GK F)
  (hr : ∀ i, finPlace L (point ι (r i)) = i)
include hr

lemma cover (a : GK F) :
    ∃ i, ∃ t : GK L, ∃ d : decompAt F ι, inclusion_GK e t * (r i * d) = a := by
  let i := (⟨_,point_above e ι a⟩ : above e (finPlace F ι))
  obtain ⟨g,t,h⟩ := samePlace_iff_orbit.mp
    ((finPlace_eq_iff L _ (point ι a)).mp (hr i))
  have hd := (relate e ι a (r i) t).mpr (fun x => by
    rw [← h]
    exact (norm_gqp_apply g _).symm)
  refine ⟨i,t⁻¹,⟨_,hd⟩,?_⟩
  dsimp only
  rw [map_inv,mul_inv_cancel_left,inv_mul_cancel_left]

lemma stab (i j) (t : GK L) :
    (r j)⁻¹ * (inclusion_GK e t * r i) ∈ decompAt F ι ↔
      i = j ∧ t ∈ decompAt L (point ι (r i)) := by
  rw [relate,decompAt,mem_range_resK]
  constructor
  · intro h
    have he : i = j := by
      apply Subtype.ext
      rw [← hr, ← hr, finPlace_eq_iff]
      intro x hx
      rw [← h,(mem_GK L).mp t.prop x hx]
    subst j; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact h

end Double

variable {k : Type} [Field k]

theorem localRank_ind (A : Artin k (GK L)) :
    (A.ind e).localRank v = ∑ w ∈ above e v, A.localRank w := by
  let ι := pointAt v
  choose r hr using Double.exists_point e ι
  rw [← show finPlace F ι = v from finPlace_pointAt _, localRank_finPlace, ind,
    A.finrank_coind_invariants _ _ _ _ _
      (Double.cover e ι r hr) (Double.stab e ι r hr), ← Finset.sum_attach (above e _)]
  apply Finset.sum_congr rfl
  intro i _
  exact (A.localRank_finPlace _).symm.trans (congrArg A.localRank (hr i))

open Polynomial

variable (A : Artin qbar (GK L))

omit [NumberField F] in
theorem character_ind_twist (χ : CFT.GalChar F) :
    ((A.ind e).twist χ).character =
      ((A.twist (χ.baseChange e)).ind e).character := by
  rw [character_twist_tensor, ← A.character_tensor_ind]
  rw [← CFT.GalChar.toArtin_baseChange]
  exact character_ind_congr e (A.character_twist_tensor (χ.baseChange e)).symm

/-- Local Artin formalism. -/
theorem localPoly_ind :
    (A.ind e).localPoly v =
      ∏ w ∈ above e v, (A.localPoly w).comp (X ^ w.relF (inc e)) := by
  have hw (w : FinPlace L) (_ : w ∈ above e v) :=
    (A.good_localPoly w).comp (w.relF_pos (inc e))
  refine (good_localPoly ..).ext (Euler.Good.finset hw) fun z hz => ?_
  obtain ⟨χ,he,hχ⟩ := CFT.exists_atPrime v z hz
  have hn := hz.isUnit.ne_zero
  rw [mult_localPoly _ _ χ z hn he, localRank_congr _ (character_ind_twist e A χ),
    localRank_ind, Euler.Good.mult_finset hw]
  refine Finset.sum_congr rfl fun w hm => ?_
  rw [(A.good_localPoly w).mult_comp (w.relF_pos (inc e)) _ hn,
    mult_localPoly A _ _ _ (pow_ne_zero _ hn) (hχ e w ((mem_above ..).mp hm))]


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerDen
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Denominators of Euler factors

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Polynomial
namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A : Artin qbar (GK K)) (v : FinPlace K) (s : ℂ)

namespace Euler

lemma isMultiplicative_eulerDen :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.eulerDen v s) where
  base := by rw [eulerDen,(isMultiplicative_localPoly v).base,eval₂_one]
  congr h := by rw [eulerDen,eulerDen,(isMultiplicative_localPoly v).congr h]
  prod A B := by rw [eulerDen,eulerDen,eulerDen,(isMultiplicative_localPoly v).prod,eval₂_mul]

lemma eulerDen_char (χ : CFT.GalChar K) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [eulerDen,localPoly_char,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_X]
  rfl

lemma eulerDen_ind (e : K ≤ L) (B : Artin qbar (GK L)) :
    (B.ind e).eulerDen v s = ∏ w ∈ above e v, B.eulerDen w s := by
  rw [eulerDen, localPoly_ind, eval₂_finsetProd]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [eval₂_comp,eval₂_pow,eval₂_X,eulerDen,
    FinPlace.absNorm_relF ((mem_above ..).mp hw)]

  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

lemma Good.eval₂_eq {P : Polynomial qbar} (h : Good P) (z : ℂ) :
    P.eval₂ qbar.val.toRingHom z =
      (P.roots.map fun a : qbar => 1 - (a : ℂ)⁻¹ * z).prod := by
  conv_lhs => rw [h.factor]
  rw [eval₂_multiset_prod,Multiset.map_map]
  simp

lemma Good.norm_of_mem_roots {P : Polynomial qbar} (h : Good P) {a} (ha : a ∈ P.roots) :
    ‖(a : ℂ)‖ = 1 :=
  (h.finite_of_mem_roots ha).norm_eq_one

lemma Good.eval₂_ne {P : Polynomial qbar} (h : Good P) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    P.eval₂ qbar.val.toRingHom z ≠ 0 := by
  rw [h.eval₂_eq]
  intro he
  obtain ⟨a,ha,e⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have := congrArg norm (sub_eq_zero.mp e).symm
  rw [norm_mul,norm_inv,h.norm_of_mem_roots ha,inv_one,one_mul,norm_one] at this
  exact hz this

lemma eulerDen_ne (hs : s.re ≠ 0) : A.eulerDen v s ≠ 0 := by
  have h := HeightOneSpectrum.one_lt_absNorm v
  have hm : StrictMono (fun x : ℝ => (v.asIdeal.absNorm : ℝ) ^ x) :=
    fun _ _ he => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast h) he
  apply (A.good_localPoly v).eval₂_ne
  rw [Complex.norm_natCast_cpow_of_pos (lt_trans zero_lt_one h),Complex.neg_re]
  exact fun he => neg_ne_zero.mpr hs (hm.injective (he.trans (Real.rpow_zero _).symm))

end Euler

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticEuler
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler product propagation

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter
open scoped Classical
namespace Artin.Euler

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

lemma isMultiplicative_factors (s : ℂ) :
    IsMultiplicative (fun A => factors A S s) where
  base := by
    funext v
    rw [factors,(isMultiplicative_eulerDen v s).base]
    simp
  congr h := by
    funext v
    rw [factors,factors,(isMultiplicative_eulerDen v s).congr h]
  prod A B := by
    funext v
    rw [Pi.mul_apply,factors,factors,factors,(isMultiplicative_eulerDen v s).prod]
    split <;> simp [mul_comm]

lemma factors_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s : ℂ) (v : FinPlace K) :
    factors (V.ind e) S s v =
      ∏ w ∈ above e v, factors V (overPlaces (inc e) S) s w := by
  rw [factors, eulerDen_ind]
  split
  · symm
    exact Finset.prod_eq_one (fun w hw => by
      rw [factors,ite_eq_left (by rwa [mem_overPlaces, (mem_above ..).mp hw])])
  · rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w hw => by
      rw [factors,ite_eq_right (by rwa [mem_overPlaces, (mem_above ..).mp hw])]

lemma factors_hasProd_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s x : ℂ)
    (h : HasProd (factors V (overPlaces (inc e) S) s) x) :
    HasProd (factors (V.ind e) S s) x := by
  have ht : Tendsto (overPlaces (inc e)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T
    refine ⟨T.image (FinPlace.comap (inc e)),?_⟩
    intro T' h' w hw
    exact mem_overPlaces.mpr (h' (Finset.mem_image_of_mem _ hw))
  refine Tendsto.congr' ?_ (h.comp ht)
  refine Eventually.of_forall fun T => ?_
  rw [Function.comp_apply]
  simp_rw [factors_ind]
  rw [← Finset.prod_biUnion]
  · apply Finset.prod_congr _ (by intros; rfl)
    ext w; simp
  · intro v _ u _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      hne (((mem_above ..).mp hw).symm.trans ((mem_above ..).mp hw'))

variable {A B S} {s x y : ℂ}

lemma hasProd_prod (ha : HasProd (factors A S s) x) (hb : HasProd (factors B S s) y) :
    HasProd (factors (A.prod B) S s) (x*y) := by
  rw [(isMultiplicative_factors S s).prod]
  exact ha.mul hb

lemma hasProd_of_prod (ha : HasProd (factors A S s) x) (hx : x ≠ 0)
    (hb : HasProd (factors (A.prod B) S s) y) :
    HasProd (factors B S s) (y / x) := by
  rw [(isMultiplicative_factors S s).prod] at hb
  refine Tendsto.congr' ?_ (Tendsto.div hb ha hx)
  filter_upwards [ha.eventually_ne hx] with T ht
  simp only [Pi.div_apply, Pi.mul_apply, Finset.prod_mul_distrib]
  exact mul_div_cancel_left₀ _ ht

end Artin.Euler

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerInterpolate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation with integral coefficients

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {k : Type} [Field k]

namespace Artin.Brauer

/-- Unit criterion. An additive subgroup closed under products contains 1
if for each prime p one can manufacture a natural number prime to p
as a finite linear combination with integral (over ℤ) coefficients. -/
theorem one_mem_of_relations (T : AddSubgroup k)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (h : ∀ p : ℕ, p.Prime →
      ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r t : ι → k),
        ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, t i ∈ T) ∧
        (c : k) = ∑ i, r i * t i) : 1 ∈ T := by
  by_contra hn
  let R : Subring k := {
    carrier := {x | ∀ t ∈ T, x * t ∈ T}
    zero_mem' t _ := by rw [zero_mul]; exact T.zero_mem
    one_mem' t ht := by rwa [one_mul]
    add_mem' ha hb t ht := by rw [add_mul]; exact T.add_mem (ha _ ht) (hb _ ht)
    neg_mem' ha t ht := by rw [neg_mul]; exact T.neg_mem (ha _ ht)
    mul_mem' ha hb t ht := by rw [mul_assoc]; exact ha _ (hb _ ht) }
  let I : Ideal R := {
    carrier := {a | (a:k) ∈ T}
    zero_mem' := T.zero_mem
    add_mem' := T.add_mem
    smul_mem' x y hy := x.prop _ hy }
  obtain ⟨M,hM,hle⟩ := I.exists_le_maximal (mt (I.eq_top_iff_one).mp hn)
  let B := integralClosure R k
  obtain ⟨Q,hQ,e⟩ := M.exists_ideal_over_maximal_of_isIntegral (S := B)
    (by
      intro x hx
      have he : x = 0 := Subtype.ext (congrArg B.val (show algebraMap R B x = 0 from hx))
      exact he.symm ▸ M.zero_mem)
  rw [← e] at hle
  obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, p.Prime ∧ ∀ c : ℕ, (c : B ⧸ Q) = 0 → p ∣ c := by
    rcases CharP.exists' (B ⧸ Q) with hc|⟨p,hp,hc⟩
    · exact ⟨2,Nat.prime_two,fun _ he => (Nat.cast_eq_zero.mp he).symm ▸ dvd_zero _⟩
    · exact ⟨p,hp.out,fun c => (CharP.cast_eq_zero_iff _ p c).mp⟩
  obtain ⟨c,ι,_,r,t,hc,hr,ht,hct⟩ := h p hp
  apply hc (hd c _)
  rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
  let r' (i : ι) : B := ⟨r i, (hr i).tower_top⟩
  let t' (i : ι) : R := ⟨t i, hT _ (ht i)⟩
  have eq : (c : B) = ∑ i, r' i * algebraMap R B (t' i) := by
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [map_natCast, map_sum]
    exact hct
  rw [eq]
  exact Q.sum_mem fun i _ => Q.mul_mem_left _ (hle (show t' i ∈ I from ht i))

theorem one_mem_of_eval {G : Type} [Finite G] (S : AddSubgroup (G → k))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (h : ∀ g, 1 ∈ S.map (Pi.evalAddMonoidHom _ g)) : 1 ∈ S := by
  classical
  have aux (s : Finset G) : ∃ a ∈ S, ∀ g ∈ s, a g = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,S.zero_mem,by simp⟩
    | insert g _ _ ih =>
      obtain ⟨a,ha,e⟩ := ih
      obtain ⟨b,hb,hb1⟩ := h g
      change b g = 1 at hb1
      refine ⟨a + b - a * b, S.sub_mem (S.add_mem ha hb) (hS a ha b hb), fun x hx => ?_⟩
      change a x + b x - a x * b x = 1
      rcases Finset.mem_insert.mp hx with rfl|h'
      · rw [hb1, mul_one, add_sub_cancel_left]
      · rw [e _ h', one_mul, add_sub_cancel_right]
  let := Fintype.ofFinite G
  obtain ⟨a,ha,e⟩ := aux Finset.univ
  exact (show a = 1 from funext fun g => e g (Finset.mem_univ _)) ▸ ha

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGroup
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Group lemmas for Brauer induction

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {G : Type} [Group G]


open scoped IsMulCommutative in
lemma nil_of_comm [IsMulCommutative G] : Group.IsNilpotent G :=
  inferInstanceAs (Group.IsNilpotent G)

lemma nil_sup_center (H : Subgroup G) [Group.IsNilpotent H] :
    Group.IsNilpotent ↥(H ⊔ Subgroup.center G) := by
  let Z := Subgroup.center G
  have : Group.IsNilpotent Z := nil_of_comm
  let f : H × Z →* ↥(H ⊔ Z) := {
    toFun := fun x => ⟨x.1.val * x.2.val, Subgroup.mem_sup_of_normal_right.mpr
      ⟨_,x.1.prop,_,x.2.prop,rfl⟩⟩
    map_one' := Subtype.ext (one_mul _)
    map_mul' := fun x y => Subtype.ext (by
      change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
        (x.1.val * x.2.val) * (y.1.val * y.2.val)
      rw [mul_assoc, ← mul_assoc y.1.val, Subgroup.mem_center_iff.mp x.2.prop y.1.val,
        mul_assoc, mul_assoc]) }
  apply Group.nilpotent_of_surjective f
  intro x
  obtain ⟨y,hy,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp x.prop
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext e⟩

variable [Finite G]

/-- High p-power projection. -/
lemma exists_projection (p : ℕ) :
    ∃ k : ℕ, (∀ g : G, (g ^ (p^k)) ^ (p^k) = g ^ (p^k)) ∧
      (∀ g : G, (∃ i : ℕ, g ^ (p^i) = 1) → g ^ (p^k) = 1) := by
  let f (i : ℕ) (g : G) := g ^ (p ^ (2 ^ i))
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,h,h'⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun e => ⟨_,_,e,h'⟩) (fun e => ⟨_,_,e,h'.symm⟩)
  have hij' : 2^i * 2 ≤ (2 : ℕ)^j := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hij
  let k := 2^j - 2^i
  have hk : 0 < k := by have := Nat.lt_two_pow_self (n := i); omega
  have hs (g : G) : (g ^ (p^k)) ^ (p^k) = g ^ (p^k) := by
    rw [← pow_mul, ← pow_add]
    let t := k - 2^i
    have e1 : k+k = 2^j + t := by omega
    have e2 : k = 2^i + t := by omega
    rw [e1, e2, pow_add, pow_add, pow_mul, pow_mul]
    exact congrArg (· ^ (p ^ t)) (congrFun he.symm g)
  refine ⟨k,hs,?_⟩
  rintro g ⟨n,hn⟩
  induction n generalizing g with
  | zero =>
    rw [pow_zero, pow_one] at hn
    rw [hn, one_pow]
  | succ n ih =>
    rw [← hs]
    apply ih
    rw [← pow_mul, ← pow_add, show k+n = n.succ + (k-1) by omega, pow_add, pow_mul, hn, one_pow]

set_option maxHeartbeats 1000000 in
lemma sylow_fixed_count {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {g : G} {n : ℕ} (h : g ^ (p^n) = 1) :
    ¬p ∣ Nat.card {t : G ⧸ (P : Subgroup G) // g • t = t} := by
  classical
  let X := G ⧸ (P : Subgroup G)
  let := Fintype.ofFinite X
  let f := MulAction.toEndHom (M := G) (α := X)
  have hf : f g ^ (p ^ n) = 1 := by rw [← map_pow, h, map_one]
  have hm : Nat.card X ≡ Nat.card (Function.fixedPoints (f g)) [MOD p] := by
    simpa only [← Nat.card_eq_fintype_card] using
      Equiv.Perm.card_fixedPoints_modEq (f := f g) (p := p) (n := n) hf
  exact fun hd => P.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerPush
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Push and pull of representations of finite groups

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
  {G'' : Type} [Group G''] [TopologicalSpace G''] [DiscreteTopology G''] [Finite G'']
  (A : Artin k G) (B : Artin k G') (f : G →* G')


omit [Finite G] [DiscreteTopology G'] [Finite G'] in
theorem irred_pull (hf : Function.Surjective f) :
    (B.pull f).Irred ↔ B.Irred :=
  B.irred_comp _ _ hf

omit [DiscreteTopology G] [Finite G] in
theorem Acts.push {A : Artin k G} {x : G} {c : k} (h : A.Acts x c)
    (hc : f x ∈ Subgroup.center G') : (A.push f).Acts (f x) c := by
  rw [acts_iff]
  intro v
  refine Subtype.ext (funext fun t => ?_)
  change v.val (t * f x) = c • v.val t
  rw [Subgroup.mem_center_iff.mp hc t, v.prop, h.apply]

variable [CharZero k]

theorem pair_push_left : (A.push f).pair B = A.pair (B.pull f) :=
  pair_coind ..

omit [CharZero k] [Finite G] in
theorem pair_push_right : B.pair (A.push f) = (B.pull f).pair A :=
  pair_coind_right ..

omit [Finite G] in
theorem character_push_push (f' : G' →* G'') :
    ((A.push f).push f').character = (A.push (f'.comp f)).character :=
  character_coind_trans _ _ _ continuous_of_discreteTopology _ _ continuous_of_discreteTopology

omit [Finite G] in
theorem character_pull_push (hf : Function.Surjective f) :
    ((B.pull f).push f).character = B.character :=
  character_coind_comp_of_surjective _ _ _ _ hf

theorem isAdditive_character_push :
    IsAdditive (fun A : Artin k G => (A.push f).character) :=
  isAdditive_character_coind _ _ continuous_of_discreteTopology

theorem character_push_congr {A A' : Artin k G} (h : A.character = A'.character) :
    (A.push f).character = (A'.push f).character :=
  (isAdditive_character_push f).congr h

omit [Finite G] in
/-- Induction factors through any subgroup containing the image. -/
theorem exists_pushSub (H : Subgroup G') (hf : f.range ≤ H) :
    ∃ W : Artin k H, (A.push f).character = W.pushSub.character := by
  let f' := f.codRestrict H (fun x => hf ⟨x,rfl⟩)
  exact ⟨A.push f', (A.character_push_push f' H.subtype).symm⟩

omit [Finite G] in
theorem character_through (f' : G' →* G'') (g : G →* G'')
    (he : ∀ x, f' (f x) = g x) (hf : Function.Surjective f) :
    ((B.pull f).push g).character = (B.push f').character := by
  rw [← show f'.comp f = g from MonoidHom.ext he, ← character_push_push]
  exact character_push_congr _ (character_pull_push _ _ hf)


variable {M : Type*} [AddCommMonoid M]

omit [Finite G] [Finite G'] [CharZero k] in
private theorem IsAdditive.compose {d : Artin k G' → M} (hd : IsAdditive d)
    {F : Artin k G → Artin k G'} (hF : IsAdditive (fun A => (F A).character)) :
    IsAdditive (fun A => d (F A)) where
  base := by
    rw [← hd.base]
    exact hd.congr (hF.base.trans character_null.symm)
  congr e := hd.congr (hF.congr e)
  prod A A' := by
    rw [← hd.prod]
    exact hd.congr ((hF.prod ..).trans (character_prod ..).symm)

theorem IsAdditive.compPush {d : Artin k G' → M} (hd : IsAdditive d) :
    IsAdditive (fun A => d (A.push f)) :=
  hd.compose (isAdditive_character_push f)

omit [Finite G] [Finite G'] [CharZero k] in
theorem IsAdditive.compPull {d : Artin k G → M} (hd : IsAdditive d) :
    IsAdditive (fun B => d (B.pull f)) where
  base := hd.base
  congr e := hd.congr (funext fun _ => congrFun e _)
  prod B B' := hd.prod (B.pull f) (B'.pull f)

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerRelation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.compactSpace_GK _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul _root_.OAI.NumberTheory.Transcendence.Artin.baseChangeHomEquiv_tmul_apply _root_.OAI.NumberTheory.Transcendence.Artin.blocks_apply _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange_eq _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.invariants_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.ker_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mult_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.onFixed_apply _root_.OAI.NumberTheory.Transcendence.Artin.pair_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.Artin.tensorHomLinear_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-prime relation for Brauer induction

Fix g and p. Write g = z*gₚ with z = g^(p^k) using an idempotent
power map. In the centralizer C of z, consider the permutation
character ψ on cosets of a Sylow p-subgroup P. Then ψ(gₚ) is
a natural number prime to p (fixed points modulo p).

The translate x ↦ ψ(z⁻¹*x) can be made as an integral-coefficient
combination of characters induced from nilpotent subgroups. Indeed,
induce via P·Z(C) and use the scalar action of z on its irreducibles.
Coefficients are algebraic integers (roots of unity times natural numbers).
Induce on to G; the value at g is just ψ(gₚ), since among conjugates
t⁻¹*g*t, the support needs (t⁻¹*g*t)^(p^k)=z, or t ∈ C.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k] [IsAlgClosed k]


omit [IsAlgClosed k] in
lemma FromNil.push {A : Artin k G} (h : FromNil A)
    {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
    (f : G →* G') : FromNil (A.push f) := by
  obtain ⟨H,_,W,h⟩ := h
  let u := f.comp H.subtype
  refine ⟨u.range, Group.nilpotent_of_surjective _ u.rangeRestrict_surjective, ?_⟩
  rw [character_push_congr f h]
  obtain ⟨V,e⟩ := W.exists_pushSub u u.range le_rfl
  exact ⟨V, (W.character_push_push H.subtype f).trans e⟩

omit [DiscreteTopology G] [CharZero k] [IsAlgClosed k] in
lemma integral_of_acts (i : Irr k G) {g : G} {c : k} (h : i.rep.Acts g c) :
    IsIntegral ℤ c := by
  have := i.irred.nontrivial
  apply IsIntegral.of_pow (Nat.card_pos (α := G))
  have h' : algebraMap k (Module.End k i.rep.V) c = i.rep.ρ g := h.symm
  have : c ^ Nat.card G = 1 := by
    apply (algebraMap k (Module.End k i.rep.V)).injective
    rw [map_pow, h', ← map_pow, pow_card_eq_one', map_one, map_one]
  rw [this]
  exact isIntegral_one

variable (k) in
private lemma translate {z : G} (hz : z ∈ Subgroup.center G)
    (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      ∀ x, ∑ i, r i * (A i).character x = W.pushSub.character (z*x) := by
  let E := H ⊔ Subgroup.center G
  obtain ⟨V,e⟩ := W.exists_pushSub H.subtype E (by rw [Subgroup.range_subtype]; exact le_sup_left)
  change W.pushSub.character = (V.push E.subtype).character at e
  let y : E := ⟨z, (show Subgroup.center G ≤ E from le_sup_right) hz⟩
  have hy : y ∈ Subgroup.center E :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp hz g)
  choose c hc using fun i : Irr k E => i.irred.exists_acts_center hy
  let := Fintype.ofFinite (Irr k E)
  refine ⟨Irr k E,inferInstance,fun i => (V.mult i : k) * c i,fun i => i.rep.push E.subtype,
    fun i => (isIntegral_natCast _).mul (integral_of_acts i (hc i)),
    fun i => ⟨E,nil_sup_center H,i.rep,rfl⟩,fun x => ?_⟩
  have d := (isAdditive_character_push E.subtype).decomp V _ (Finset.subset_univ _)
  beta_reduce at d
  rw [e, d, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : (i.rep.push E.subtype).Acts z (c i) := (hc i).push _ hz
  rw [mul_assoc, Pi.smul_apply, nsmul_eq_mul, ha.mul_character]

omit [CharZero k] [IsAlgClosed k] in
private lemma induced_single (C : Subgroup G) {g : G} (hg : g ∈ C)
    {ι : Type} [Fintype ι] (A : ι → Artin k C) (r : ι → k)
    (hs : ∀ (t : G) (ht : t⁻¹*g*t ∈ C), t ∉ C →
      ∑ i, r i * (A i).character ⟨_,ht⟩ = 0) :
    ∑ i, r i * (A i).pushSub.character g = ∑ i, r i * (A i).character ⟨g,hg⟩ := by
  classical
  let := Fintype.ofFinite (G ⧸ C)
  simp_rw [pushSub, character_fromOpen, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (QuotientGroup.mk (1 : G) : G ⧸ C)]
  · let t : G ⧸ C := QuotientGroup.mk (1 : G)
    have hmt : t.out ∈ C := by simpa using QuotientGroup.eq.mp t.out_eq.symm
    have ht : t.out⁻¹*g*t.out ∈ C := C.mul_mem (C.mul_mem (C.inv_mem hmt) hg) hmt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left ht]
    let u : C := ⟨t.out⁻¹,C.inv_mem hmt⟩
    rw [show (⟨_,ht⟩ : C) = u * ⟨g,hg⟩ * u⁻¹ from Subtype.ext (by simp [u]), character_conj]
  · intro t _ hne
    split_ifs with h
    · apply hs
      intro hmt
      apply hne
      exact t.out_eq.symm.trans (Eq.symm (QuotientGroup.eq.mpr (by simpa using hmt)))
    · simp
  · simp

omit [CharZero k] [IsAlgClosed k] in
private lemma perm_zero {p : ℕ} (P : Sylow p G) (g : G)
    (hg : ∀ n : ℕ, g ^ (p ^ n) ≠ 1) :
    (triv k (P : Subgroup G)).pushSub.character g = 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  rw [pushSub, character_fromOpen]
  refine Finset.sum_eq_zero fun t _ => dite_eq_right ?_
  intro ht
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨_,ht⟩
  have h : (MulAut.conj t.out⁻¹ g) ^ (p ^ n) = 1 := by
    rw [MulAut.conj_apply, inv_inv]
    exact congrArg Subtype.val hn
  rw [← map_pow, map_eq_one_iff _ (MulAut.conj _).injective] at h
  exact hg n h


variable (k) in
lemma relation (g : G) (p : ℕ) (hp : p.Prime) :
    ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      (c : k) = ∑ i, r i * (A i).character g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hs,hkill⟩ := exists_projection (G := G) p
  let n := p ^ d
  let C := Subgroup.centralizer ({g ^ n} : Set G)
  have hg : g ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl g).pow_right n)
  let x : C := ⟨g,hg⟩
  let z := x ^ n
  have hz : z ∈ Subgroup.center C :=
    Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.prop)
  have hz' := (Subgroup.center C).inv_mem hz
  have hzn : z ^ n = z := Subtype.ext (hs g)
  have test (y : C) : (z⁻¹ * y) ^ n = 1 ↔ y ^ n = z := by
    have hc : Commute z⁻¹ y := (Subgroup.mem_center_iff.mp hz' y).symm
    rw [hc.mul_pow, inv_pow, hzn, inv_mul_eq_one, eq_comm]
  let P : Sylow p C := Classical.ofNonempty
  have := P.isPGroup'.isNilpotent
  obtain ⟨ι,_,r,A,hr,hA,e⟩ := translate k hz' P (triv k _)
  refine ⟨_,ι,inferInstance,r,fun i => (A i).pushSub,
    sylow_fixed_count P ((test x).mpr rfl), hr, fun i => (hA i).push _, ?_⟩
  rw [induced_single C hg, e]
  · exact (character_perm ..).symm
  · intro t ht hnt
    rw [e]
    apply perm_zero
    intro i hi
    have hn : (z⁻¹ * (⟨_,ht⟩ : C)) ^ n = 1 :=
      Subtype.ext (hkill _ ⟨i, congrArg Subtype.val hi⟩)
    have hm : (t⁻¹*g*t)^n = g^n := congrArg Subtype.val ((test _).mp hn)
    apply hnt
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [eq_comm, ← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    rw [show t⁻¹*g*t = MulAut.conj t⁻¹ g by simp, ← map_pow, MulAut.conj_apply, inv_inv] at hm
    exact hm

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Span
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral character span

A property has two-of-three if it's defined on characters, and
any two of A,B,A⊕B imply the third. Then the property propagates
from generators to integral character span. The `On`-style use
case ("on odd representations...") works simply by declaring the
property false for disallowed representations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] {P Q : Artin k G → Prop}

variable {A B C}

omit [IsTopologicalGroup G] in
lemma mem_charSpan (h : P A) : A.character ∈ charSpan P :=
  AddSubgroup.subset_closure ⟨A,h,rfl⟩

omit [IsTopologicalGroup G] in
lemma charSpan_le {S : AddSubgroup (G → k)} :
    charSpan P ≤ S ↔ ∀ A, P A → A.character ∈ S := by
  rw [charSpan, AddSubgroup.closure_le, Set.image_subset_iff]
  exact Iff.rfl

omit [IsTopologicalGroup G] in
lemma charSpan_mono (h : ∀ A, P A → Q A) : charSpan P ≤ charSpan Q :=
  charSpan_le.mpr fun A ha => mem_charSpan (h A ha)


namespace TwoOfThree

variable (h : TwoOfThree P)
include h

lemma prod (ha : P A) (hb : P B) : P (A.prod B) := (h.iff_right ha).mpr hb

lemma diff {x} (hx : x ∈ charSpan P) :
    ∃ A B, P A ∧ P B ∧ x = A.character - B.character := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hm =>
    obtain ⟨A,ha,rfl⟩ := hm
    exact ⟨A,_,ha,h.base,by rw [character_null, sub_zero]⟩
  | zero => exact ⟨_,_,h.base,h.base,(sub_self _).symm⟩
  | neg _ _ ih =>
    obtain ⟨A,B,ha,hb,rfl⟩ := ih
    exact ⟨B,A,hb,ha,neg_sub ..⟩
  | add _ _ _ _ i j =>
    obtain ⟨A,B,ha,hb,rfl⟩ := i
    obtain ⟨C,D,hc,hd,rfl⟩ := j
    exact ⟨_,_,h.prod ha hc,h.prod hb hd, by rw [character_prod, character_prod, sub_add_sub_comm]⟩

lemma mem_span : A.character ∈ charSpan P ↔ P A := by
  refine ⟨fun ha => ?_, mem_charSpan⟩
  obtain ⟨C,B,hc,hb,e⟩ := h.diff ha
  rw [← h.iff_right hb]
  exact (h.congr (A := B.prod A) (B := C) (by rw [character_prod, e, add_sub_cancel])).mpr hc

lemma of_span (ha : A.character ∈ charSpan Q) (hq : ∀ B, Q B → P B) : P A :=
  h.mem_span.mp (charSpan_mono hq ha)

end TwoOfThree

@[to_additive (dont_translate := k G)]
lemma IsMultiplicative.of_span {M : Type*} [CommMonoid M] {f : Artin k G → M}
    (hf : IsMultiplicative f)
    (ha : A.character ∈ charSpan P)
    (h : ∀ B, P B → f B = 1) : f A = 1 :=
  hf.twoOfThree.of_span ha h

@[to_additive (dont_translate := k G)]
lemma IsMultiplicativeOn.twoOfThree [CharZero k] [CompactSpace G]
    {M : Type*} [CommMonoid M] {f : Artin k G → M}
    (hf : IsMultiplicativeOn P f) :
    TwoOfThree (fun A => P A ∧ f A = 1) where
  base := ⟨hf.stable.base,hf.base⟩
  congr e := by
    rw [← hf.stable.congr e]
    exact and_congr_right (fun ha => by rw [hf.congr ha e])
  iff_right ha := by
    rw [hf.stable.prod_iff, and_iff_right ha.1]
    exact and_congr_right (fun hb => by rw [hf.prod ha.1 hb, ha.2, one_mul])

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerNilpotent
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.compactSpace_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Brauer induction from nilpotent subgroups

By `Interpolate`, to show 1 is in the character span it suffices,
for each g and p, to give some linear combination with algebraic
integer coefficients whose value at g is a natural number prime to p.
This is exactly `relation`; the relevant multiplicative closure
comes from the projection formula.

As usual once 1 is in the span so is every character, again by
projection formula.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k]

lemma FromNil.tensor {A : Artin k G} (h : FromNil A) (B : Artin k G) :
    FromNil (A.tensor B) := by
  obtain ⟨H,hH,W,e⟩ := h
  refine ⟨H,hH,W.tensor (B.restrict H),?_⟩
  rw [character_tensor, e, ← character_tensor]
  exact (W.character_tensor_coind B _ _ _).symm

lemma nil_mul_char {x} (hx : x ∈ nilSpan k G) (A : Artin k G) :
    x * A.character ∈ nilSpan k G := by
  let S := (nilSpan k G).comap (AddMonoidHom.mulRight A.character)
  refine (charSpan_le (S := S)).mpr ?_ hx
  intro B h
  change B.character * A.character ∈ nilSpan k G
  rw [← character_tensor]
  exact mem_charSpan (h.tensor A)


lemma nil_mul {x y} (hx : x ∈ nilSpan k G) (hy : y ∈ nilSpan k G) :
    x * y ∈ nilSpan k G :=
  (charSpan_le (S := (nilSpan k G).comap (AddMonoidHom.mulLeft x))).mpr
    (fun _ _ => nil_mul_char hx _) hy

variable [IsAlgClosed k]

variable (k G) in
lemma one_mem_nilSpan : 1 ∈ nilSpan k G := by
  refine one_mem_of_eval _ (fun _ hx _ hy => nil_mul hx hy) fun g =>
    one_mem_of_relations _ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,nil_mul hx hy,rfl⟩
  · intro p hp
    obtain ⟨c,ι,_,r,A,hc,hr,hA,e⟩ := relation k g p hp
    exact ⟨c,ι,inferInstance,r,fun i => (A i).character g,hc,hr,
      fun i => ⟨_,mem_charSpan (hA i),rfl⟩,e⟩

theorem mem_nilSpan (A : Artin k G) : A.character ∈ nilSpan k G := by
  simpa only [one_mul] using nil_mul_char (one_mem_nilSpan k G) A

theorem vanishes_of_nilpotent {M : Type*} [AddCommMonoid M] {f : Artin k G → M}
    (hf : IsAdditive f)
    (h : ∀ (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H), f W.pushSub = 0)
    (A : Artin k G) : f A = 0 := by
  apply hf.of_span (mem_nilSpan A)
  rintro B ⟨H,hH,W,e⟩
  rw [hf.congr e]
  exact h H W

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Inflation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inflation of inductions

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k] [CharZero k]
  {G Q : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

omit [IsTopologicalGroup G] in
lemma character_coindInflate (A : Artin k G) (b : G →* Q)
    (hb : Function.Surjective b) (bc : Continuous b) (bo : IsOpenMap b)
    (hk : b.ker ≤ A.ρ.ker) :
    ((A.coind b bo).comp b bc).character = A.character := by
  let B := A.descend b hb bo hk
  have h : B.comp b bc = A := descend_comp ..
  rw [← h]
  ext
  rw [character_comp, character_comp, character_coind_comp_of_surjective _ _ _ _ hb]


variable [CompactSpace G]
  {H P : Type} [Group H] [TopologicalSpace H]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]

/-- A base change identity. Given a commutative square
```
       a
    H --> P
  f |     | g
    G --> Q
       b
```
of suitable groups, if a,b are surjective and f maps ker(a) onto ker(b),
then induction along g pulls back to induction along f.
-/
theorem character_inflation (W : Artin k P) (f : H →* G) (g : P →* Q)
    (a : H →* P) (b : G →* Q)
    (fc : Continuous f) (fo : IsOpenMap f)
    (gc : Continuous g) (go : IsOpenMap g)
    (ac : Continuous a) (ao : IsOpenMap a)
    (bc : Continuous b) (bo : IsOpenMap b)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (he : b.comp f = g.comp a) (hk : b.ker ≤ a.ker.map f) :
    ((W.comp a ac).coind f fo).character =
      ((W.coind g go).comp b bc).character := by
  let A := (W.comp a ac).coind f fo
  have h : b.ker ≤ A.ρ.ker := by
    apply le_ker_coind
    refine hk.trans (Subgroup.map_mono ?_)
    intro t ht
    change W.ρ (a t) = 1
    rw [show a t = 1 from ht, map_one]
  change A.character = _
  rw [← character_coindInflate A b hb bc bo h]
  have eq : (A.coind b bo).character = (W.coind g go).character := by
    rw [← character_coind_congr g go gc
      (character_coind_comp_of_surjective W a ao ac ha)]
    unfold A
    rw [character_coind_trans _ _ _ fc _ _ bc, character_coind_trans _ _ _ ac _ _ gc]
    congr 2
  exact funext fun x => congrFun eq _

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerSupport
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support through a quotient

Consider an additive invariant of representations of a finite group.
`Supported` means it vanishes on irreps nontrivial on a given subgroup.
For support on ker(f), pushing along f detects vanishing at zero.
Moreover if the invariant vanishes on pushforwards along e,
it vanishes everywhere provided f∘e has range equal to f's.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommMonoid M]

variable {A : Artin k G} (f : G →* Q) {d : Artin k G → M}

theorem Irred.dim_push_zero (h : A.Irred) (hk : ¬ f.ker ≤ A.ρ.ker) :
    (A.push f).dim = 0 := by
  by_contra hp
  have hp' := (A.push f).pair_self_pos (Nat.pos_of_ne_zero hp)
  rw [pair_push_left] at hp'
  obtain ⟨w,hw⟩ := h.pair_pos_iff.mp hp'
  apply hk
  refine le_trans ?_ (ker_le_of_injective w hw)
  intro g hg
  change (A.push f).ρ (f g) = 1
  rw [show f g = 1 from hg, map_one]

theorem IsAdditive.supported_push {d : Artin k Q → M} (hd : IsAdditive d) :
    Supported f.ker (fun A => d (A.push f)) :=
  fun _ h hk => hd.all.of_dim_zero (h.dim_push_zero f hk)

theorem IsAdditive.eq_of_irred {d' : Artin k G → M}
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (he : ∀ A : Artin k G, A.Irred → d A = d' A) (A : Artin k G) : d A = d' A := by
  induction A using induction_on with
  | zero => rw [hd.base, hd'.base]
  | irred A h => exact he _ h
  | prod _ _ i j => rw [hd.prod, hd'.prod, i, j]
  | iso A B e i => rwa [← hd.congr e.character, ← hd'.congr e.character]

namespace Supported

omit [Finite G] [DiscreteTopology G] [CharZero k] in
lemma mono {N N' : Subgroup G} (h : Supported N d) (he : N' ≤ N) :
    Supported N' d :=
  fun A ha hk => h A ha (fun hn => hk (he.trans hn))

variable (h : Supported f.ker d) (hd : IsAdditive d)
include h hd

/-- A supported invariant factors through pushforward. -/
theorem projects (hf : Function.Surjective f) (A : Artin k G) :
    d A = d ((A.push f).pull f) := by
  refine hd.eq_of_irred ((hd.compPull f).compPush f) ?_ A
  intro B hb
  by_cases hk : f.ker ≤ B.ρ.ker
  · exact hd.congr (B.character_coindInflate f hf _ _ hk).symm
  rw [h B hb hk]
  exact ((hd.compPull f).supported_push f B hb hk).symm

lemma projects_range (A : Artin k G) :
    d A = d ((A.push f.rangeRestrict).pull f.rangeRestrict) :=
  projects f.rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict]) hd f.rangeRestrict_surjective A

/-- If the pushforward vanishes, so does the invariant. -/
theorem zero_of_dim_push_zero (ha : (A.push f).dim = 0) : d A = 0 := by
  rw [h.projects_range f hd]
  apply (hd.compPull f.rangeRestrict).all.of_dim_zero
  have he : (A.push f.rangeRestrict).pushSub.character = (A.push f).character :=
    character_push_push ..
  rw [← dim_eq_of_character_eq _ _ he, pushSub, dim_fromOpen] at ha
  exact (mul_eq_zero.mp ha).resolve_left Subgroup.FiniteIndex.index_ne_zero

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- Ascent of vanishing through subgroups with same image. -/
theorem ascend (e : H →* G)
    (he : ∀ x : G, ∃ y : H, f (e y) = f x)
    (hz : ∀ B : Artin k H, d (B.push e) = 0) (A : Artin k G) :
    d A = 0 := by
  let q := f.rangeRestrict
  have hep : Function.Surjective (q.comp e) := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := he x
    exact ⟨y,Subtype.ext hy⟩
  let B := (A.push q).pull (q.comp e)
  rw [← hz B, h.projects_range f hd A, h.projects_range f hd (B.push e)]
  refine (hd.compPull q).congr ?_
  rw [character_push_push]
  exact (character_pull_push _ _ hep).symm

end Supported

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGlue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.compactSpace_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gluing support from proper subgroups

Suppose for every proper subgroup H containing the center, our additive
invariant composed with induction from H is supported through q
(i.e. on irreps, vanishes except on those factoring through q).
Two criteria for deducing global support, assuming the group is
not nilpotent:
* kernel of q central;
* a connectivity property on proper subgroups.

Both use determination from proper subgroups containing the center
(by Brauer induction from nilpotent subgroups).

In the connectivity case, choose a proper subgroup hitting the quotient,
subtract off an invariant factoring through the quotient so as to have
complete vanishing on induction from that subgroup; propagate such
vanishing down along inclusions, up along inclusions preserving image
in the quotient, and by conjugation.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G Q : Type} [Group G] [Group Q]
  {M : Type*} [AddCommGroup M]


variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]

lemma character_push_conj (A : Artin k G) (g : G) :
    (A.push (MulAut.conj g).toMonoidHom).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_push_right]
  exact pair_congr_left _ (funext fun t => i.rep.character_conj g t)

variable {d d' : Artin k G → M}

lemma VanishesFrom.down (hd : IsAdditive d) {H K : Subgroup G} (e : H ≤ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,he⟩ := W.exists_pushSub H.subtype K (by rwa [Subgroup.range_subtype])
  exact (hd.congr he).trans (h V)


lemma VanishesFrom.twist (hd : IsAdditive d) {H K : Subgroup G} (g : G)
    (e : ∀ x ∈ H, g*x*g⁻¹ ∈ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,hv⟩ := W.exists_pushSub ((MulAut.conj g).toMonoidHom.comp H.subtype) K (by
    rintro _ ⟨x,rfl⟩
    exact e _ x.prop)
  rw [← character_push_push, character_push_conj] at hv
  exact (hd.congr hv).trans (h V)

omit [CharZero k] [Finite G] in
private theorem IsAdditive.sub (hd : IsAdditive d) (hd' : IsAdditive d') :
    IsAdditive (fun A => d A - d' A) where
  base := by rw [hd.base, hd'.base, sub_zero]
  congr e := by rw [hd.congr e, hd'.congr e]
  prod _ _ := by rw [hd.prod, hd'.prod, add_sub_add_comm]

lemma eq_of_proper [IsAlgClosed k] (hn : ¬ Group.IsNilpotent G)
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (h : ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ →
      VanishesFrom (fun A => d A - d' A) H) :
    d = d' := by
  funext A
  rw [← sub_eq_zero]
  apply Brauer.vanishes_of_nilpotent (hd.sub hd')
  intro H hH
  apply VanishesFrom.down (hd.sub hd') le_sup_left (h (H ⊔ Subgroup.center G) le_sup_right ?_)
  intro he
  have := Brauer.nil_sup_center H
  rw [he, Group.isNilpotent_top] at this
  exact hn this


namespace LocalSupport

variable {q : G →* Q} (h : LocalSupport q d) (hd : IsAdditive d)
include h

omit [CharZero k] in
lemma mono {Q' : Type} [Group Q'] (q' : G →* Q') (hk : q'.ker ≤ q.ker) :
    LocalSupport q' d :=
  fun H hZ hne => (h H hZ hne).mono (fun t ht => hk (show H.subtype t ∈ q'.ker from ht))

variable [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

lemma sub_push {b : Artin k Q → M} (hb : IsAdditive b) :
    LocalSupport q (fun A => d A - b (A.push q)) := by
  intro H hZ hne W hw hk
  exact sub_eq_zero.mpr ((h H hZ hne W hw hk).trans
    ((hb.congr (W.character_push_push H.subtype q)).trans
      (hb.supported_push _ W hw hk)).symm)

include hd

lemma propagates : Brauer.Propagation q (VanishesFrom d) where
  down := VanishesFrom.down hd
  twist := VanishesFrom.twist hd
  up {H K} e hZ hne hi hH W :=
    (h K hZ hne).ascend _ (hd.compPush K.subtype) (Subgroup.inclusion e)
      (fun x => by
        obtain ⟨y,hy,he⟩ := hi ⟨_,x.prop,rfl⟩
        exact ⟨⟨y,hy⟩,he⟩)
      (fun V => (hd.congr (V.character_push_push _ K.subtype)).trans (hH V)) W

/-- Primitive obstruction. -/
lemma zero_of_induced {A : Artin k G} (ha : A.Irred) (hk : ¬q.ker ≤ A.ρ.ker)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hne : H ≠ ⊤)
    (W : Artin k H) (e : A.character = W.pushSub.character) :
    d A = 0 := by
  rw [hd.congr e]
  apply (h H hZ hne).zero_of_dim_push_zero _ (hd.compPush H.subtype)
  rw [← ha.dim_push_zero q hk]
  exact dim_eq_of_character_eq _ _
    ((W.character_push_push H.subtype q).symm.trans (character_push_congr q e.symm))

variable [IsAlgClosed k]

theorem of_glues (hn : ¬Group.IsNilpotent G) (hg : Brauer.Glues q) :
    Supported q.ker d := by
  obtain ⟨B,hZ,hne,hB,prop⟩ := hg
  let u := q.comp B.subtype
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨y,hy,e⟩ := show x ∈ B.map q by rw [hB]; trivial
    exact ⟨⟨y,hy⟩,e⟩
  let b := fun V : Artin k Q => d ((V.pull u).pushSub)
  have hb : IsAdditive b := (hd.compPush B.subtype).compPull u
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q)
    (prop _ ((h.sub_push hb).propagates (hd.sub (hb.compPush q))) ?_)
  intro W
  apply sub_eq_zero.mpr
  exact ((h B hZ hne).projects u (hd.compPush B.subtype) hu W).trans
    (hb.congr (W.character_push_push B.subtype q).symm)

theorem of_central (hn : ¬Group.IsNilpotent G) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center G) :
    Supported q.ker d := by
  let b := fun V : Artin k Q => d (V.pull q)
  have hb : IsAdditive b := hd.compPull q
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q) ?_
  intro H hZ hne W
  apply sub_eq_zero.mpr
  refine ((h H hZ hne).projects_range _ (hd.compPush H.subtype) W).trans ?_
  let u := q.comp H.subtype
  let V := W.push u.rangeRestrict
  have hker : q.ker ≤ u.rangeRestrict.ker.map H.subtype := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun g hg => ⟨⟨g,hZ (hk hg)⟩,hg,rfl⟩
  have sq : ((V.pull u.rangeRestrict).push H.subtype).character =
      ((V.push u.range.subtype).pull q).character :=
    V.character_inflation H.subtype u.range.subtype u.rangeRestrict q
      continuous_of_discreteTopology _ continuous_of_discreteTopology _ _
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _)
      u.rangeRestrict_surjective hq rfl hker
  exact (hd.congr sq).trans (hb.congr ((W.character_push_push u.rangeRestrict u.range.subtype).trans
    (W.character_push_push H.subtype q).symm))

end LocalSupport

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerSylow
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Subgroup connectivity via Sylow normalizers

Inspired by Lemke Oliver and Smith (arXiv:2405.08383 §2).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Subgroup

variable {G Q : Type} [Group G] [Group Q]
  {q : G →* Q} {P : Subgroup G → Prop} (r : Propagation q P)
  {p : ℕ} [Fact p.Prime]


include r in
/-- Propagate to non-full subgroups by enlarging. -/
lemma Propagation.nonfull (B : Subgroup G) (hB : B.map q = ⊤) (hb : P B)
    (H : Subgroup G) (hz : center G ≤ H) (h : H.map q ≠ ⊤) : P H := by
  let K := (H.map q).comap q
  have hk : H ≤ K := le_comap_map q H
  have hk' : K ≠ ⊤ := by
    intro e
    exact h (top_le_iff.mp ((le_of_eq hB.symm).trans ((Subgroup.map_mono
      (show B ≤ K from e.symm ▸ le_top)).trans (map_comap_le _ _))))
  refine r.down hk (r.up inf_le_right (hz.trans hk) hk' ?_ (r.down inf_le_left hb))
  intro x hx
  obtain ⟨b,hb,rfl⟩ := show x ∈ B.map q by rw [hB]; trivial
  exact ⟨b,⟨hb,show q b ∈ H.map q from map_comap_le _ _ hx⟩,rfl⟩


variable [Finite G] [IsMulCommutative Q]

open scoped IsMulCommutative in
/-- Frattini: Sylow normalizers hit abelian quotients. -/
lemma normalizer_map (q : G →* Q) (S : Sylow p G) :
    q.range ≤ (normalizer S).map q := by
  let N := (S.map q).comap q
  rw [q.range_eq_map, ← S.normalizer_sup_eq_top' (show S ≤ N from le_comap_map _ _),
    Subgroup.map_sup]
  exact sup_le le_rfl ((map_comap_le _ _).trans (Subgroup.map_mono le_normalizer))


include r in
lemma Propagation.via_normalizer
    (H : Subgroup G) (hz : center G ≤ H) (hne : H ≠ ⊤)
    (S : Sylow p H) (h : P (normalizer (S.map H.subtype))) : P H := by
  refine r.up (map_subtype_le (normalizer S)) hz hne ?_
    (r.down (le_normalizer_map _) h)
  rw [map_map]
  simpa only [MonoidHom.range_comp,range_subtype] using normalizer_map (q.comp H.subtype) S

include r in
omit [IsMulCommutative Q] in
lemma Propagation.conjugacy (S : Sylow p G) (h : P (normalizer S)) (S' : Sylow p G) :
    P (normalizer S') := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G S' S
  exact r.twist g (fun x hx => (le_normalizer_map (H := S') (MulAut.conj g).toMonoidHom)
    ⟨_,hx,rfl⟩) h


include r in
lemma Propagation.of_sylow
    (hc : ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G)
    (S : Sylow p G) (h : P (normalizer S))
    (T : Subgroup G) (ht : IsPGroup p T) (hz : ¬ T ≤ center G) :
    P (normalizer T) := by
  revert T
  refine fun T => wellFounded_gt.induction
    (C := fun T : Subgroup G => IsPGroup p T → ¬ T ≤ center G → P (normalizer T)) T ?_
  · intro T ih ht hz
    let H : Subgroup G := normalizer T
    have hH : H ≠ ⊤ := fun e => hz (hc T (normalizer_eq_top_iff.mp e) ht)
    obtain ⟨U,hu⟩ := (ht.comap_of_injective H.subtype H.subtype_injective).exists_le_sylow
    have e : (T.comap H.subtype).map H.subtype = T :=
      (subgroupOf_map_subtype _ _).trans (inf_of_le_left le_normalizer)
    rcases (le_trans (le_of_eq e.symm) (Subgroup.map_mono hu)).eq_or_lt with eq|lt
    · suffices hn : ¬ p ∣ T.index from r.conjugacy S h (ht.toSylow hn)
      obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ht
      have m : (T.comap H.subtype).index ≡ T.index [MOD p] :=
        Sylow.card_quotient_normalizer_modEq_card_quotient hn
      rw [map_subtype_inj.mp (e.trans eq)] at m
      exact fun hd => U.not_dvd_index ((m.dvd_iff dvd_rfl).mpr hd)
    · exact r.via_normalizer H (center_le_normalizer _) hH U
        (ih _ lt (U.isPGroup'.map _) (fun he => hz (lt.le.trans he)))


theorem glues_of_central
    (hq : Function.Surjective q) (hz : center G ≠ ⊤)
    (hc : ∀ p : ℕ, p.Prime → ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G) :
    Glues q := by
  by_cases hz' : (center G).map q = ⊤
  · refine ⟨center G,le_rfl,hz,hz',?_⟩
    intro P r hb H h h'
    exact r.up h h h' (by rw [hz']; exact le_top) hb
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (index_eq_one.not.mpr hz')
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Classical.ofNonempty
  have hs : (normalizer S).map q = ⊤ :=
    top_le_iff.mp ((q.range_eq_top_of_surjective hq).symm.le.trans (normalizer_map q S))
  refine ⟨normalizer S,center_le_normalizer _,?_,hs,?_⟩
  · intro e
    have h := hc p hp _ (normalizer_eq_top_iff.mp e) S.isPGroup'
    exact S.not_dvd_index (hd.trans ((index_dvd_of_le (Subgroup.map_mono h)).trans
      (index_map_dvd _ hq)))
  intro P r hb H h hne
  by_cases hf : H.map q = ⊤
  · let U : Sylow p H := Classical.ofNonempty
    refine r.via_normalizer H h hne U (r.of_sylow (hc p hp) S hb _ (U.isPGroup'.map _) ?_)
    intro he
    apply U.not_dvd_index
    refine hd.trans ((index_dvd_of_le (Subgroup.map_mono he)).trans ?_)
    rw [map_map]
    exact index_map_dvd _ (MonoidHom.range_eq_top.mp (by rwa [MonoidHom.range_comp,range_subtype]))

  · exact r.nonfull _ hs hb H h hf

omit [Finite G] in
lemma Centrality.not_nil (h : Centrality G) (hz : center G ≠ ⊤) :
    ¬Group.IsNilpotent G := by
  intro hn
  have := QuotientGroup.nontrivial_iff.mpr hz
  refine Group.IsNilpotent.center_ne_bot (G ⧸ center G) (bot_unique ?_)
  let q := QuotientGroup.mk' (center G)
  intro x hx
  let T := zpowers x
  have : T.Normal := ⟨fun y hy z => by
    rw [mem_center_iff.mp (zpowers_le.mpr hx hy) z, mul_inv_cancel_right]
    exact hy⟩
  let H := T.comap q
  let f := (q.comp H.subtype).codRestrict T (fun g => g.prop)
  have hf : f.ker ≤ center H := by
    intro g hg
    have hg' : g.val ∈ center G := QuotientGroup.eq_one_iff _ |>.mp
      (congrArg Subtype.val (show f g = 1 from hg))
    exact mem_center_iff.mpr fun t => Subtype.ext (mem_center_iff.mp hg' t.val)
  have he := h H inferInstance (f.isMulCommutative_of_isCyclic_of_ker_le_center hf)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  exact QuotientGroup.eq_one_iff _ |>.mpr (he (show q g ∈ T from mem_zpowers _))


open scoped IsMulCommutative in
lemma Centrality.glues (h : Centrality G) (hz : center G ≠ ⊤)
    (hq : Function.Surjective q) (hd : center G ⊓ q.ker = ⊥) :
    Glues q := by
  refine glues_of_central hq hz ?_
  intro p hp T ht hpt
  have : Fact p.Prime := ⟨hp⟩
  let H := T ⊓ q.ker
  have hn : H = ⊥ := by
    have : Group.IsNilpotent H := hpt.to_inf_left.isNilpotent
    have hc := h ((center H).map H.subtype) inferInstance inferInstance
    by_contra hne
    have := H.nontrivial_iff_ne_bot.mpr hne
    refine Group.IsNilpotent.center_ne_bot H (bot_unique fun g hg => ?_)
    exact Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by
      rw [← hd]; exact ⟨hc ⟨_,hg,rfl⟩,g.prop.2⟩)
  let f := q.comp T.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr fun g hg =>
    Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by rw [← hn]; exact ⟨g.prop,hg⟩)
  exact h T ht ⟨⟨fun x y => hf (by rw [map_mul,map_mul,mul_comm])⟩⟩

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerClifford
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clifford theory of weights

A primitive irreducible representation restricts to scalars
on any abelian normal subgroup.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin
open Arith Subgroup Representation

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (A : Artin qbar G)
  (N : Subgroup G) [N.Normal] (χ : CFT.Char N)

namespace Clifford


attribute [local instance] OAI.NumberTheory.Transcendence.Artin.Clifford.action
omit [Finite G] in
lemma center_le : center G ≤ MulAction.stabilizer G χ := by
  intro g hg
  exact DFunLike.ext _ _ fun x => congrArg χ (Subtype.ext (by
    change g⁻¹ * x.val * g⁻¹⁻¹ = _
    rw [inv_inv,mul_assoc,mem_center_iff.mp hg,inv_mul_cancel_left]))

omit [Finite G] in
lemma translate (g : G) (x : A.V) (hx : x ∈ (A.restrict N).weight χ) :
    A.ρ g x ∈ (A.restrict N).weight (g • χ) := by
  intro t
  let u := MulAut.conjNormal g⁻¹ t
  have e : A.ρ u.val x = χ u • x := hx u
  change A.ρ t.val (A.ρ g x) = χ u • A.ρ g x
  rw [← map_smul, ← e]
  change (A.ρ t.val * A.ρ g) x = (A.ρ g * A.ρ (g⁻¹*t.val*g⁻¹⁻¹)) x
  rw [← map_mul, ← map_mul, inv_inv, ← mul_assoc g, mul_inv_cancel_left]


lemma dim_ge :
    (MulAction.stabilizer G χ).index * Module.finrank qbar ((A.restrict N).weight χ) ≤ A.dim := by
  let I := G ⧸ MulAction.stabilizer G χ
  let := Fintype.ofFinite I
  let W := (A.restrict N).weight χ
  let t (i : I) (f : I → W) := A.ρ i.out (f i).val
  let L : (I → W) →ₗ[qbar] A.V := {
    toFun f := ∑ i, t i f
    map_add' x y := (Finset.sum_congr rfl fun i _ => map_add (A.ρ i.out) _ _).trans
      Finset.sum_add_distrib
    map_smul' c x := (Finset.sum_congr rfl fun i _ => (A.ρ i.out).map_smul c _).trans
      (Finset.smul_sum ..).symm
  }
  have h : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun f hf => funext fun i => Subtype.ext ?_
    have e := (A.restrict N).weight_independent _
      (MulAction.injective_ofQuotientStabilizer G χ) (fun j => t j f) Finset.univ
      (fun j _ => by
        have he : j.out • χ = MulAction.ofQuotientStabilizer G χ j :=
          congrArg (MulAction.ofQuotientStabilizer G χ) j.out_eq
        rw [← he]
        exact translate A N χ j.out _ (f j).prop)
      hf i (Finset.mem_univ i)
    calc
      _ = (A.ρ i.out⁻¹ * A.ρ i.out) (f i).val := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
      _ = A.ρ i.out⁻¹ 0 := congrArg (A.ρ i.out⁻¹) e
      _ = _ := map_zero _

  rw [index_eq_card,Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    using! L.finrank_le_finrank_of_injective h

set_option backward.isDefEq.respectTransparency false in
theorem scalar (h : A.Irred) (hp : A.Primitive) (hχ : 0 < χ.toArtin.pair (A.restrict N))
    (g : N) : A.Acts g (χ g) := by
  let H := MulAction.stabilizer G χ
  let W : Subrepresentation (A.restrict H).ρ :=
    ⟨(A.restrict N).weight χ, fun t x hx => by
      have := translate A N χ t x hx
      rw [show t.val • χ = χ from t.prop] at this
      exact this⟩
  let B := (A.restrict H).subrep W
  have he : (B.pushSub).dim = H.index * Module.finrank qbar ((A.restrict N).weight χ) := by
    rw [pushSub, fromOpen, dim_coind _ _ _ H.subtype_injective, range_subtype]
    rfl
  have hm : A.mult ≤ B.pushSub.mult := by
    rw [mult_le_iff, ← h.pair_pos_iff, pair_comm, pushSub, pair_push_left]
    rw [pair_char] at hχ
    exact pair_pos_of_injective B (A.restrict H) hχ _ ((A.restrict H).incl_injective W)
  have ha : A.character = B.pushSub.character :=
    (iso_iff ..).mp (iso_of_mult_le _ _ hm (he.le.trans (dim_ge A N χ)))
  have hh := hp H (center_le N χ) B ha
  have hw : (A.restrict N).weight χ = ⊤ := by
    have e := (dim_eq_of_character_eq _ _ ha).trans he
    rw [index_eq_one.mpr hh,one_mul] at e
    exact Submodule.eq_top_of_finrank_eq e.symm
  exact LinearMap.ext fun x => (show x ∈ (A.restrict N).weight χ from hw.symm ▸ Submodule.mem_top) g

end Clifford

theorem Primitive.centrality (hp : A.Primitive) (h : A.Irred) (hk : Function.Injective A.ρ) :
    Brauer.Centrality G := by
  intro T ht hc
  obtain ⟨χ,hχ⟩ := (A.restrict T).exists_pair_char_pos h.dim_pos
  intro g hg
  have e := Clifford.scalar A T χ h hp hχ ⟨g,hg⟩
  exact mem_center_iff.mpr fun t => hk (by
    change A.ρ g = _ at e
    rw [map_mul,map_mul,e,mul_smul_comm,smul_mul_assoc,one_mul,mul_one])

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerRelative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetW _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommGroup M]

/-- Inflate an induction of a character. -/
lemma inflate [IsTopologicalGroup G] [CompactSpace G]
    (q : G →* Q) (qc : Continuous q) (hq : Function.Surjective q)
    (K : Subgroup Q) (χ : CFT.Char K)
    {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (fc : Continuous f) (fo : IsOpenMap f) (hf : f.range = K.comap q) :
    ∃ ψ : CFT.Char H,
      (∀ t (x : K), q (f t) = x → ψ t = χ x) ∧
      (ψ.toArtin.coind f fo).character = (χ.toArtin.pushSub.comp q qc).character := by
  have hu (t : H) : f t ∈ K.comap q := hf ▸ ⟨_,rfl⟩
  let a := (q.comp f).codRestrict K hu
  have ac : Continuous a := (qc.comp fc).subtype_mk _
  refine ⟨χ.comp a ac,fun t x e => congrArg χ (Subtype.ext e),
    χ.toArtin.character_inflation f K.subtype a q fc _ continuous_subtype_val _ ac
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _) ?_ hq rfl ?_⟩
  · intro x
    obtain ⟨g,he⟩ := hq x
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, he]; exact x.prop
    exact ⟨t,Subtype.ext he⟩
  · intro g hg
    have e : q g = 1 := hg
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, e]; exact K.one_mem
    exact ⟨t,Subtype.ext e,rfl⟩

variable [DiscreteTopology G] [Finite G]

namespace Test

variable {N : Subgroup G} {d : Artin qbar G → M}
  (h : Test N d) (hd : IsAdditive d)
include h hd

lemma quotient (q : G →* Q) (hq : Function.Surjective q) :
    Test (N.map q) (fun V => d (V.pull q)) := by
  rintro K hK χ ⟨x,⟨g,hg,e⟩,hne⟩
  let H := K.comap q
  obtain ⟨ψ,hψ,he⟩ := inflate q continuous_of_discreteTopology hq K χ H.subtype
    continuous_subtype_val (fun _ _ => isOpen_discrete _) H.range_subtype
  have hg' : g ∈ H := by rw [show H = K.comap q from rfl, Subgroup.mem_comap, e]; exact x.prop
  refine (hd.congr he.symm).trans (h H ?_ ψ ⟨⟨g,hg'⟩,hg, (hψ ⟨g,hg'⟩ x e).symm ▸ hne⟩)
  intro z hz
  change q z ∈ K
  refine hK (Subgroup.mem_center_iff.mpr fun y => ?_)
  obtain ⟨y,rfl⟩ := hq y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]

lemma push (f : Q →* G) (hi : Function.Injective f)
    (hz : Subgroup.center G ≤ f.range)
    (χ : CFT.Char Q) (x : Q) (hx : f x ∈ N) (hne : χ x ≠ 1) :
    d (χ.toArtin.push f) = 0 := by
  let e := MonoidHom.ofInjective hi
  let u := e.symm.toMonoidHom
  have hu (y) : f (u y) = f.range.subtype y :=
    congrArg Subtype.val (e.apply_symm_apply y)
  let ψ := χ.comp u continuous_of_discreteTopology
  refine (hd.congr (χ.toArtin.character_through u f f.range.subtype hu e.symm.surjective).symm).trans
    (h f.range hz ψ ⟨e x,hx,?_⟩)
  change χ (e.symm (e x)) ≠ 1
  rwa [e.symm_apply_apply]


lemma subgroup (H : Subgroup G) (hz : Subgroup.center G ≤ H) :
    Test (N.comap H.subtype) (fun V => d V.pushSub) := by
  rintro K hK χ ⟨x,hx,hne⟩
  refine (hd.congr (χ.toArtin.character_push_push K.subtype H.subtype)).trans
    (h.push hd (H.subtype.comp K.subtype) (H.subtype_injective.comp K.subtype_injective) ?_ χ x hx hne)
  intro g hg
  have : (⟨g,hz hg⟩ : H) ∈ K := hK (Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp hg y.val))
  exact ⟨⟨_,this⟩,rfl⟩

lemma line (A : Artin qbar G) (ha : A.dim = 1) (hk : ¬ N ≤ A.ρ.ker) : d A = 0 := by
  obtain ⟨χ,e⟩ := A.exists_toArtin ha
  rw [hd.congr e, ← hd.congr χ.toArtin.character_coind_id]
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ N, x ∉ A.ρ.ker := by
    by_contra! h
    exact hk h
  refine h.push hd (.id G) Function.injective_id (fun _ _ => ⟨_,rfl⟩) χ x hx ?_
  intro he
  exact hne (by rw [ker_congr e, ← acts_one, ← he]; exact χ.acts x)

end Test


omit [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q] in
lemma comm_le_map (f : G →* Q) (hf : Function.Surjective f)
    (N : Subgroup G) (hn : commutator G ≤ N) :
    commutator Q ≤ N.map f :=
  calc
    _ = (commutator G).map f := by
      rw [map_commutator_eq, f.range_eq_top_of_surjective hf]; rfl
    _ ≤ _ := Subgroup.map_mono hn

variable (ih : Below M (Nat.card G)) (N : Subgroup G) (hn : commutator G ≤ N)
  (d : Artin qbar G → M) (hd : IsAdditive d) (ht : Test N d)

include ih hn hd ht

private lemma faithful (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker)
    (hne : d A ≠ 0) :
    Function.Injective A.ρ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  let K := A.ρ.ker
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  let B := A.quotient K le_rfl
  have e : B.pull q = A := quotient_comp ..
  have hn' : Nat.card (G ⧸ K) < Nat.card G := by
    simpa only [← K.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_right (Nat.card_pos (α := G ⧸ K)) (K.one_lt_card_iff_ne_bot.mpr h)
  rw [← e] at ha hk hne
  exact hne (ih _ hn' _ (comm_le_map q hq N hn) _
    (hd.compPull q) (ht.quotient hd q hq) B ((irred_pull B q hq).mp ha)
    (fun h => hk (Subgroup.map_le_iff_le_comap.mp h)))


private lemma loc [N.Normal] : LocalSupport (QuotientGroup.mk' N) d := by
  intro H hz hne
  have hn' : Nat.card H < Nat.card G := by
    have := QuotientGroup.nontrivial_iff.mpr hne
    simpa only [← H.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_left (Nat.card_pos (α := H)) (Finite.one_lt_card (α := G ⧸ H))
  change Supported ((QuotientGroup.mk' N).ker.comap H.subtype) _
  rw [QuotientGroup.ker_mk']
  refine ih _ hn' _ ?_ _ (hd.compPush H.subtype) (ht.subgroup hd H hz)
  rw [← Subgroup.map_le_iff_le_comap, map_commutator_eq]
  exact (Subgroup.commutator_mono le_top le_top).trans hn


private lemma step : Supported N d := by
  intro A ha hk
  by_contra hne
  have hf := faithful ih N hn d hd ht A ha hk hne
  have hz : Subgroup.center G ≠ ⊤ := by
    intro h
    have := Subgroup.center_eq_top_iff.mp h
    exact hne (ht.line hd A ha.dim_of_comm hk)
  have := Subgroup.Normal.of_commutator_le G hn
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hn
  have hl := loc ih N hn d hd ht
  let q := QuotientGroup.mk' N
  have hk' : ¬q.ker ≤ A.ρ.ker := by rwa [QuotientGroup.ker_mk']
  have hp : A.Primitive := fun H hH W e => by
    by_contra hc; exact hne (hl.zero_of_induced hd ha hk' H hH hc W e)
  have hc := hp.centrality A ha hf
  have hn' := hc.not_nil hz
  have hg : Glues q := by
    refine hc.glues hz (QuotientGroup.mk'_surjective N) ?_
    let C := Subgroup.center G ⊓ q.ker
    let f := QuotientGroup.mk' C
    have hs := (hl.mono f ((QuotientGroup.ker_mk' C).le.trans inf_le_right)).of_central
      hd hn' (QuotientGroup.mk'_surjective C)
      ((QuotientGroup.ker_mk' C).le.trans inf_le_left)
    have le : f.ker ≤ A.ρ.ker := by
      by_contra e; exact hne (hs A ha e)
    rw [QuotientGroup.ker_mk', (MonoidHom.ker_eq_bot_iff _).mpr hf] at le
    exact bot_unique le
  exact hne (hl.of_glues hd hn' hg A ha hk')


omit ih

theorem relative : Supported N d := by
  suffices ∀ n, Below M n from this _ _ (Nat.lt_succ_self _) _ hn _ hd ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ _ hlt
    exact fun N hn d hd ht => step (ih _ hlt) N hn d hd ht

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerParity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Brauer induction of prescribed parity

Relative Brauer induction tests d on subgroups containing the center.
Thus projection to a specified sign under a central involution tests
only characters of that sign.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- Relative Brauer induction in subgroup form. -/
lemma span
    (N : Subgroup G) (hn : commutator G ≤ N)
    (S : AddSubgroup (G → qbar))
    (ht : ∀ H : Subgroup G, Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
      (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) →
      χ.toArtin.pushSub.character ∈ S)
    (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker) :
    A.character ∈ S := by
  let q := QuotientAddGroup.mk' S
  refine (QuotientAddGroup.eq_zero_iff _).mp
    (relative N hn (fun A => q A.character) ?_ ?_ A ha hk)
  · exact {
      base := by rw [character_null,map_zero]
      congr := fun he => congrArg q he
      prod := fun _ _ => by rw [character_prod,map_add]
    }
  · exact fun H hz χ hx => (QuotientAddGroup.eq_zero_iff _).mpr (ht H hz χ hx)


end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGalois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Brauer induction for Galois representations

A two-of-three property propagates

* from induced characters to all representations,
* from induced totally odd characters to totally odd representations,
* similarly to totally odd irreps nontrivial on N, using only totally
  odd characters nontrivial on the preimage of N,

where N contains the commutator subgroup. In the odd cases put
a totally real hypothesis on both sides.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith
namespace Artin.TwoOfThree

variable {F : IntermediateField ℚ ℂ} [NumberField F]
  {P : Artin qbar (GK F) → Prop} (h : TwoOfThree P)
  (A : Artin qbar (GK F))

include h


theorem brauer
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (e : F ≤ L) (χ : CFT.GalChar L),
      P (χ.toArtin.ind e)) :
    P A := by
  refine induction_on A h.base ?_ (fun _ _ => h.prod) (fun _ _ e => (h.congr e.character).mp)
  intro A ha
  let K := A.kernel.toSubgroup
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have qc : Continuous q := QuotientGroup.continuous_mk
  let B := A.quotient K le_rfl
  have he : B.comp q qc = A := quotient_comp ..
  have hb : B.Irred := (B.irred_comp q qc hq).mp (he.symm ▸ ha)
  by_cases hk : ⊤ ≤ B.ρ.ker
  · obtain ⟨χ,hχ⟩ := A.exists_toArtin (by
      rw [← he]
      exact hb.dim_of_commutator_le (le_top.trans hk))
    exact (h.congr (hχ.trans χ.toArtin.character_ind_refl.symm)).mpr (ht F _ χ)
  rw [← he, ← h.mem_span]
  refine Brauer.span ⊤ le_top (preSpan P q) ?_ B hb hk
  intro H _ ψ _
  obtain ⟨L,_,e,hL⟩ := exists_GKrel_eq (H.comap q)
    ((isOpen_discrete (H : Set (GK F ⧸ K))).preimage qc)
  obtain ⟨χ,_,hc⟩ := Brauer.inflate q qc hq H ψ (inclusion_GK e)
    (continuous_inclusion_GK e) (isOpenMap_inclusion_GK e)
    ((range_inclusion_GK e).trans hL)
  exact mem_charSpan ((h.congr hc).mp (ht L e χ))


end Artin.TwoOfThree

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_ComplexSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith CFT NumberField
open scoped Classical

namespace Artin

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K)) [ComplexTheory]

theorem complexL_spec (L) : A.IsComplexL S L ↔ L = A.complexL S :=
  (ComplexTheory.atField _).spec ..

theorem isComplexL : A.IsComplexL S (A.complexL S) :=
  (A.complexL_spec ..).mpr rfl

theorem complexL_meromorphicNFOn : MeromorphicNFOn (A.complexL S) Set.univ :=
  (A.isComplexL S).nf

theorem complexL_ne_zero {s : ℂ} (hs : 1 < s.re) : A.complexL S s ≠ 0 :=
  (ComplexTheory.atField _).ne _ _ _ hs

end

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_GalMatch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.principal_countable _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.principal_countable _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zetaTwist_diag _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching local values

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Match

open Local NumberField

variable [Reciprocity]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ)
include h

lemma isUnramified_iff (v : FinPlace K) : χ.IsUnramified v ↔ ψ.Unramified v := by
  rw [← finPlace_pointAt v, h.unramified_iff, χ.isUnramified_finPlace]
  refine ⟨fun le g hg => le ⟨_,hg,rfl⟩, ?_⟩
  rintro hh _ ⟨g,hg,rfl⟩
  exact hh g hg

lemma euler_eq_atPrime (v : FinPlace K) : ψ.euler v = χ.atPrime v := by
  classical
  rw [Char.atPrime, if_congr (h.isUnramified_iff v) rfl rfl]
  split
  · next hv =>
    have hv' : ψ.Unramified (finPlace K (pointAt v)) := by simpa
    simpa using h.euler _ hv' (arithFrobAt_spec K (pointAt v))
  · exact ite_eq_right (by assumption)

end Arith.CFT.Match

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticContinuation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Meromorphic continuation via Brauer induction

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter Set
open scoped Classical Topology

namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open Euler

lemma near_two : ∀ᶠ s : ℂ in 𝓝[≠] 2, 1 < s.re :=
  mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num)))

variable {A B S}

namespace IsComplexL

variable {f g : ℂ → ℂ}

lemma hasProd (h : A.IsComplexL S f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (factors A S s) (f s) := h.euler _ hs

lemma unique (h : A.IsComplexL S f) (h' : A.IsComplexL S g) : f = g :=
  Thesis.meroNF_ext h.nf h'.nf (near_two.mono fun _ hs => (h.hasProd hs).unique (h'.hasProd hs))

lemma congr (h : A.IsComplexL S f) (e : A.character = B.character) :
    B.IsComplexL S f where
  nf := h.nf
  euler s hs := by
    change HasProd (factors B S s) _
    rw [← (isMultiplicative_factors S s).congr e]
    exact h.hasProd hs

lemma ind (V : Artin qbar (GK L)) (e : K ≤ L) (h : V.IsComplexL (overPlaces (inc e) S) f) :
    (V.ind e).IsComplexL S f where
  nf := h.nf
  euler s hs := factors_hasProd_ind S e V s _ (h.hasProd hs)


lemma null (S : Finset (FinPlace K)) : (Artin.null qbar (GK K)).IsComplexL S 1 where
  nf := fun _ _ => analyticAt_const.meromorphicNFAt
  euler s _ := by
    change HasProd (factors _ S s) _
    rw [(isMultiplicative_factors S s).base]
    exact hasProd_one

variable (S)

lemma char [Thesis.LTheory.{0}] [CFT.Reciprocity] {χ : CFT.GalChar K} {ψ : CFT.Hecke K}
    (h : CFT.Match χ ψ) :
    χ.toArtin.IsComplexL S (ψ.L S) where
  nf := ψ.L_meromorphicNFOn S
  euler s hs := by
    simpa only [eulerDen_char, CFT.Hecke.eulerDen, h.euler_eq_atPrime] using ψ.L_hasProd S hs

end IsComplexL

namespace Euler

variable (A S)

variable {A S}

lemma analytic_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicNFAt f s) (hne : f s ≠ 0) :
    AnalyticAt ℂ f s :=
  h.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (h.meromorphicOrderAt_eq_zero_iff.mpr hne).ge

lemma continuation_of_mero (f : ℂ → ℂ) (hm : MeromorphicOn f univ)
    (hf : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ HasProd (factors A S s) (f s) ∧ f s ≠ 0) :
    HasContinuation A S := by
  let g := toMeromorphicNFOn f univ
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..

  have he (s : ℂ) (hs : 1 < s.re) : g s = f s :=
    Thesis.mero_eval (hg trivial) (hf s hs).1.meromorphicNFAt
      (hm.toMeromorphicNFOn_eq_self_on_nhdsNE trivial)
  exact ⟨g,⟨hg,fun s hs => by rw [he s hs]; exact (hf s hs).2.1⟩,
    fun s hs => by rw [he s hs]; exact (hf s hs).2.2⟩

lemma prop_continuation (S : Finset (FinPlace K)) :
    TwoOfThree (fun A => HasContinuation A S) where
  base := ⟨1,IsComplexL.null S,fun _ _ => one_ne_zero⟩
  congr e := ⟨fun ⟨f,h,h'⟩ => ⟨f,h.congr e,h'⟩, fun ⟨f,h,h'⟩ => ⟨f,h.congr e.symm,h'⟩⟩
  iff_right := by
    rintro A B ⟨f,hf,hn⟩
    constructor <;> rintro ⟨g,hg,hm⟩
    · exact continuation_of_mero (g/f) (hg.nf.meromorphicOn.div hf.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hg.nf trivial) (hm s hs)).div
          (analytic_of_ne_zero (hf.nf trivial) (hn s hs)) (hn s hs),
          hasProd_of_prod (hf.hasProd hs) (hn s hs) (hg.hasProd hs),
          div_ne_zero (hm s hs) (hn s hs)⟩)
    · exact continuation_of_mero (f*g) (hf.nf.meromorphicOn.mul hg.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hf.nf trivial) (hn s hs)).mul
          (analytic_of_ne_zero (hg.nf trivial) (hm s hs)),
          hasProd_prod (hf.hasProd hs) (hg.hasProd hs),
          mul_ne_zero (hn s hs) (hm s hs)⟩)

variable [Thesis.LTheory.{0}] [CFT.Reciprocity] (A S)

theorem continuation : A.IsComplexL S (A.complexL S) ∧ ∀ s : ℂ, 1 < s.re → A.complexL S s ≠ 0 := by
  have hc : HasContinuation A S := (prop_continuation S).brauer A fun L _ e χ =>
    ⟨_, IsComplexL.ind _ e (IsComplexL.char _ χ.match_hecke), fun _ hs => χ.hecke.L_ne_zero _ hs⟩
  obtain ⟨f,hf,hn⟩ := hc
  have h : A.IsComplexL S (A.complexL S) := Classical.epsilon_spec ⟨f,hf⟩
  rw [h.unique hf]
  exact ⟨hf,hn⟩

theorem theory : ComplexTheory where
  atField K _ := {
    frob := Arith.arithFrobAt_spec K
    poly := fun A _ _ _ _ hg => ⟨_,A.localPoly_finPlace hg⟩
    rank := fun A => A.localRank_finPlace
    spec := fun A S _ =>
      ⟨fun h => h.unique (continuation A S).1, fun e => e.symm ▸ (continuation A S).1⟩
    ne := fun A S => (continuation A S).2
    den_ne := eulerDen_ne
  }

end Euler

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticLead
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex L-function order and leading coefficient

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter Set
open scoped Classical Topology

namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open Euler

variable (s : ℂ)

variable [ComplexTheory]

lemma complexL_nf : MeromorphicNFAt (A.complexL S) s := A.complexL_meromorphicNFOn S trivial

lemma complexL_mero : MeromorphicAt (A.complexL S) s := (A.complexL_nf S s).meromorphicAt

@[simp] lemma complexL_null : (null qbar (GK K)).complexL S = 1 :=
  (isComplexL _ S).unique (IsComplexL.null S)

namespace Euler

lemma complex_congr (h : A.character = B.character) : A.complexL S = B.complexL S :=
  ((A.isComplexL S).congr h).unique (B.isComplexL S)

lemma complex_ind (V : Artin qbar (GK L)) (e : K ≤ L) :
    (V.ind e).complexL S = V.complexL (overPlaces (inc e) S) :=
  (isComplexL _ S).unique (IsComplexL.ind V e (V.isComplexL _))

lemma complex_char [CFT.Reciprocity] [Thesis.LTheory.{0}]
    {χ : CFT.GalChar K} {ψ : CFT.Hecke K} (h : CFT.Match χ ψ) :
    χ.toArtin.complexL S = ψ.L S :=
  (isComplexL _ S).unique (IsComplexL.char S h)

end Euler

lemma isMultiplicative_complexL {s : ℂ} (hs : 1 < s.re) :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.complexL S s) where
  base := by rw [complexL_null]; rfl
  congr e := by rw [complex_congr _ _ S e]
  prod A B := ((A.prod B).isComplexL S).hasProd hs |>.unique
    (hasProd_prod ((A.isComplexL S).hasProd hs) ((B.isComplexL S).hasProd hs))

lemma complexL_prod_nhds :
    (A.prod B).complexL S =ᶠ[𝓝[≠] s] A.complexL S * B.complexL S :=
  Thesis.mero_eq ((A.prod B).complexL_meromorphicNFOn S).meromorphicOn
    ((A.complexL_meromorphicNFOn S).meromorphicOn.mul (B.complexL_meromorphicNFOn S).meromorphicOn)
    (near_two.mono fun _ hs => (isMultiplicative_complexL S hs).prod A B) s

lemma order_complexL_ne_top : meromorphicOrderAt (A.complexL S) s ≠ ⊤ := by
  have h2 := (A.complexL_nf S 2).meromorphicOrderAt_eq_zero_iff.mpr
    (A.complexL_ne_zero S (by norm_num))
  exact (A.complexL_meromorphicNFOn S).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) trivial (by simp [h2])

lemma ordL_eq : meromorphicOrderAt (A.complexL S) s = (A.ordL S s : WithTop ℤ) := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (A.order_complexL_ne_top S s)
  simp [ordL, ← hn]

lemma complexL_val_ne_iff : A.complexL S s ≠ 0 ↔ A.ordL S s = 0 := by
  rw [← (A.complexL_nf S s).meromorphicOrderAt_eq_zero_iff,ordL_eq,WithTop.coe_eq_zero]

lemma isAdditive_ordL :
    IsAdditive (fun A : Artin qbar (GK K) => A.ordL S s) where
  base := by rw [← complexL_val_ne_iff, complexL_null]; exact one_ne_zero
  congr e := by rw [ordL,ordL,complex_congr _ _ S e]
  prod A B := WithTop.coe_injective (by
    rw [← ordL_eq, meromorphicOrderAt_congr (A.complexL_prod_nhds B S s),
      meromorphicOrderAt_mul (A.complexL_mero ..) (B.complexL_mero ..),ordL_eq,ordL_eq,
      WithTop.coe_add])

lemma ordL_ind (V : Artin qbar (GK L)) (e : K ≤ L) :
    (V.ind e).ordL S s = V.ordL (overPlaces (inc e) S) s := by
  rw [ordL,ordL,complex_ind]

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Orders
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Propagating the vanishing of L-function orders

Here we formalize the argument for Corollary 1.2 for L-functions.
This is done in the OAI.NumberTheory.Transcendence library's setting of fields embedded
in ℂ, finite-order Hecke characters, and Artin representations over
the algebraic numbers of absolute Galois groups.

* `heckeNonvanishing_of_trivial`. For finite-order Hecke characters we deduce
  nonvanishing at a point in the strip from nonvanishing of Dedekind
  zetas there. We use the abelian factorization (cyclic case suffices):
  via global class field theory, the Hecke character corresponds to a
  Galois character. By inducing from its cyclic field and taking orders,
  we get the zeta order as a sum of Hecke orders, nonnegative in the
  strip, including the one of interest.

* `artinNonvanishing_of_hecke`. Brauer induction gives the vanishing of the
  order for any Artin representation if this holds for all characters,
  hence if this holds for Hecke L-functions by global class field theory.
  Here we use the meromorphic continuation for Artin L-functions itself
  already obtained by Brauer induction in OAI.NumberTheory.Transcendence.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField Artin CFT

variable {K : IntermediateField ℚ ℂ} [NumberField K]

section Hecke

/-- The induced character of the trivial representation over the
cyclic field `χ.H` is the sum of the powers of `χ`. -/
private theorem cyclic_character (χ : GalChar K) :
    ((1 : GalChar χ.H).toArtin.ind χ.le_H).character =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.character := by
  simp only [Char.toArtin_character]
  refine character_ind_sum χ.le_H (fun j : Fin (orderOf χ) => χ ^ (j.val + 1)) 1 ?_ ?_ ?_
  · intro j
    apply CFT.Char.ext
    intro g
    have hg : inclusion_GK χ.le_H g ∈ χ.ker := by
      rw [← χ.GKrel_H]
      exact g.property
    change (χ ^ (j.val + 1)) (inclusion_GK χ.le_H g) = 1
    rw [Char.pow_apply, χ.mem_ker.mp hg, one_pow]
  · intro j k hjk
    change χ ^ (j.val + 1) = χ ^ (k.val + 1) at hjk
    rw [pow_succ, pow_succ] at hjk
    exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt (mul_right_cancel hjk))
  · exact (Fintype.card_fin _).trans χ.finrank_H.symm

variable [ComplexTheory]

/-- Factorization, at the level of orders. -/
private theorem cyclic_order (χ : GalChar K) (S : Finset (FinPlace K)) (s : ℂ) :
    (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.ordL S s := by
  rw [← ordL_ind]
  exact (isAdditive_ordL S s).of_sum Finset.univ
    (fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin)
    (cyclic_character χ)

variable [Thesis.LTheory.{0}] [Reciprocity]

private theorem ordL_nonneg (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL S s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt S (fun _ => hs)).meromorphicOrderAt_nonneg

/-- A single character's order is bounded by the zeta order
(with corresponding omissions). -/
private theorem ordL_le (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    χ.toArtin.ordL S s ≤
      (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s := by
  rw [cyclic_order]
  simpa using Finset.single_le_sum
    (f := fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin.ordL S s)
    (fun _ _ => ordL_nonneg _ S hs) (Finset.mem_univ ⟨0, χ.orderOf_pos⟩)

/-- The Hecke part, using class field theory and cyclic factorization. -/
theorem heckeNonvanishing_of_trivial [Existence]
    (h : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (s : ℂ),
      0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → (1 : Hecke F).L ∅ s ≠ 0) :
    HeckeNonvanishing := by
  intro K inst ψ S s hlo hhi hoff
  have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
  obtain ⟨χ, hm⟩ := Existence.exists_match ψ
  rw [← Euler.complex_char _ hm, complexL_val_ne_iff]
  apply le_antisymm ((ordL_le χ S hs).trans _) (ordL_nonneg χ S hs)
  refine le_of_eq ?_
  rw [← complexL_val_ne_iff, Euler.complex_char _ Match.one, Hecke.L_excision]
  refine mul_ne_zero (h _ _ hlo hhi hoff) ?_
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Hecke.eulerDen_ne_zero _ _ hlo.ne'

end Hecke

/-- The Artin part, by applying Brauer induction to the additive
invariant “order of the L-function”. -/
theorem artinNonvanishing_of_hecke [Thesis.LTheory.{0}] [Reciprocity] [ComplexTheory]
    (h : HeckeNonvanishing) : ArtinNonvanishing := by
  intro K inst ρ S s hlo hhi hoff
  rw [complexL_val_ne_iff]
  apply (isAdditive_ordL S s).twoOfThree.brauer
  intro F inst' e χ
  rw [ordL_ind, ← complexL_val_ne_iff, Euler.complex_char _ χ.match_hecke]
  exact h _ _ _ _ hlo hhi hoff

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Zeta_Uniqueness
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Meaning and uniqueness of the continuation

For `hg : IsContinuation K g`, we prove `g` is uniquely determined and that
`meromorphicZeta g` is the meromorphic continuation of the ideal-counting series, with
a simple pole at 1 and no other poles. Its zeros are precisely the zeros of `g`.
-/

section

open Filter Topology NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/-- Any meromorphic function agreeing on the right half-plane has the same
punctured germs as this continuation everywhere, hence also the same orders. -/
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]

end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticDedekind
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.complexL_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dedekind zeta and ideals

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Filter
open scoped Topology

namespace Artin.Dedekind

variable (K : Type) [Field K] [NumberField K]

variable {s : ℂ}

lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => count K n) s := by
  obtain ⟨x,hx,hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => count K n) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))

lemma weight_sum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => count K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]

open scoped Classical
variable {K}

lemma omitWeight_le (S : Finset (FinPlace K)) (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp

lemma weight_insert (S : Finset (FinPlace K)) {v} (hv : v ∉ S) (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul,h,false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight,Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]

lemma excise (S : Finset (FinPlace K)) (hs : 1 < s.re) :
    ∑' I, omitWeight S s I =
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv,mul_assoc,← ih,sub_mul,one_mul]
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        ite_eq_right (fun h => h v (by simp) (dvd_mul_right ..)),sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J,rfl⟩ := hd
        exact ⟨J,rfl⟩
      · simp [omitWeight,hd] at hI

variable (K)

lemma excise_tendsto (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall omitWeight_le)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [omitWeight,ite_eq_left (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      exact Eventually.of_forall fun S => by simp [omitWeight,weight,h]
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : FinPlace K := ⟨M,hM.isPrime,ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPlace K))] with S hS
    exact ite_eq_right (fun h => h v (hS (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (Ideal.dvd_iff_le.mpr hm))

theorem euler (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K => (1 - weight K s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]

end Artin.Dedekind

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Zeta_Trivial
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_irred _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instTransRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbarSamePlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompactSpaceSubtypeGQMemSubgroupGKDecompAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zetaTwist_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.complexL_null _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.localRank_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.localRank_null _root_.OAI.NumberTheory.Transcendence.Artin.localRank_prod _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trivial Hecke character

We specialize Hecke L-function theory to Dedekind zeta via equality of
Euler factors. We use the Hecke theory interface
`OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory` (discharged in `Continuation`).

For conventions see `OAI.NumberTheory.Transcendence.Arith.Thesis.L`: meromorphic continuation in
`MeromorphicNFOn` normal form; in particular both sides of
`IsContinuation.meromorphicZeta_eq_L` use value zero at the pole.
-/

section

open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Artin in
/-- Right of the pole, the trivial Hecke L-function equals the ideal-counting series. -/
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs

variable {K}

/-- The meromorphic zeta in normal form equals the trivial-character L-function. -/
theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_CriticalStrip
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Corollary 1.2 from Theorem 1.1
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith

private theorem criticalStrips_of_criticalLine (h : CriticalLine) :
    HeckeCriticalStrip ∧ ArtinCriticalStrip := by
  let := classFieldTheory_q846
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  have hH : HeckeNonvanishing := by
    refine heckeNonvanishing_of_trivial ?_
    intro F inst s hlo hhi hoff
    have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
    obtain ⟨g, hg₁, hg₂, hg₃, hline⟩ := h F
    have hg : IsContinuation F g := ⟨hg₁, hg₂, hg₃⟩
    rw [← hg.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
    exact fun hz => hoff (hline s hlo hhi hz)
  exact ⟨heckeCriticalStrip_of_nonvanishing hH,
    artinCriticalStrip_of_nonvanishing (artinNonvanishing_of_hecke hH)⟩

theorem artinCriticalStrip_of_criticalLine (h : CriticalLine) : ArtinCriticalStrip :=
  (criticalStrips_of_criticalLine h).2

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- For every finite-dimensional Artin representation, omitting any finite set of
Euler factors gives a continuation with all strip zeros and poles on the critical line. -/
theorem exists_artinLFunction_oai :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine_q846

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction_oai
