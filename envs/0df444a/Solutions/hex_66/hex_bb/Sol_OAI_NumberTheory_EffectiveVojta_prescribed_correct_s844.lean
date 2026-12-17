-- Prove2me | solution 1 for OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T12:46:01.266477+00:00
-- url     : https://prove2.me/submissions/b58669d5-13b0-4347-9924-cf8ad67b9cf1

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_fe.hex_aa.Def_OAIQ844VE355
import Definitions.hex_e9.hex_c7.Def_OAIQ844VE601
import Theorems.hex_91.hex_a6.Thm_OAI_NumberTheory_EffectiveVojta_HerbrandSearch_eff_feasible_s844
import Theorems.hex_44.hex_fa.Thm_OAI_NumberTheory_EffectiveVojta_HerbrandSearch_eff_goal_s844
import Theorems.hex_fd.hex_7d.Thm_OAI_NumberTheory_Transcendence_Effective_Tactic_unpackEnsure_s844
import Theorems.hex_e4.hex_21.Thm_OAI_NumberTheory_Transcendence_Effective_Tactic_unpackSome_s844
import Theorems.hex_f5.hex_c2.Thm_OAI_NumberTheory_Transcendence_Effective_can_enum_prod_s844
import Theorems.hex_e2.hex_98.Thm_OAI_NumberTheory_Transcendence_Effective_can_fst_s844
import Theorems.hex_b2.hex_23.Thm_OAI_NumberTheory_Transcendence_Effective_can_snd_s844
import Theorems.hex_ba.hex_28.Thm_OAI_NumberTheory_Transcendence_Effective_eff_iff_computable_s844

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

/-! ## Affine point dictionary -/

attribute [instance] AChart.finite AChart.dec

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

include h in
theorem exists_chart [LocallyOfFiniteType f] : ∃ c : AChart f, c.U = U := by
  classical
  let r := (f.pt h.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [show Spec.map (CommRingCat.ofHom r) = h.fromSpec ≫ f from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (f.pt h.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType r := HasRingHomProperty.Spec_iff.mp hmap
  let := r.toAlgebra
  obtain ⟨s, F, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType R Γ(X, U) from hf)
  rw [aeval_unique F] at surj
  let a := F ∘ MvPolynomial.X
  refine ⟨{ U := U, aff := h, I := s, z := fun i => X.rawOf U (a i)
            reg := fun _ => X.regOn_rawOf _ _
            gen := ?_ }, rfl⟩
  exact (gen_iff f h _ a (fun _ => h.generic_reads _)).mpr surj

end AChart

/-! ## Localization -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePatchCover
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine patches, covers and pullback coordinates
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}}

namespace Patch

variable {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma exists_patch (π : X ⟶ Sp R) [LocallyOfFiniteType π] {U : X.Opens} (h : IsAffineOpen U) :
    ∃ P : Patch π, P.U = U := by
  obtain ⟨c, rfl⟩ := AChart.exists_chart π h
  exact ⟨ofChart c (Fintype.equivFin _).symm, rfl⟩

lemma exists_mem_patch_le (π : X ⟶ Sp R) [LocallyOfFiniteType π]
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ P : Patch π, x ∈ P.U ∧ P.U ≤ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨P, rfl⟩ := exists_patch π hV
  exact ⟨P, hxV, hVU⟩

end Patch

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProofSearchAlgorithms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two algorithms from a single proof search

A query carries either a prescribed constant or a request for a positive bound.
The answer gives a cut and a slack bound. The wrappers implement the two output
conventions and share a criterion for correctness and termination.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

set_option synthInstance.maxSize 1000

theorem SolverSpecification.theorems {solve prescribe} (h : SolverSpecification solve prescribe) :
    UniformSolver ∧ PrescribedConstantSolver :=
  ⟨⟨_, h.solve_partrec, h.solve_spec⟩, ⟨_, h.prescribe_partrec, h.prescribe_spec⟩⟩

namespace Algorithm

attribute [local irreducible] Partrec Primrec

open Primrec in
theorem primrec_issue : Primrec₂ issue :=
  .mk (pair (fst.comp fst) (pair (pair
    (nat_mul.comp (list_length.comp (fst.comp (fst.comp fst))) (fst.comp (snd.comp fst)))
    (snd.comp (snd.comp fst))) snd))

private theorem find_map {α β : Type} (f : ℕ → Option α) (g : α → β) :
    Nat.rfindOpt (fun n => (f n).map g) = (Nat.rfindOpt f).map g := by
  simp only [Nat.rfindOpt, Part.map_bind, Option.isSome_map]
  congr 1
  funext n
  cases f n <;> simp

private theorem primrec_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp (Primrec.nat_mul.comp (.const 2) .id)

/-- Reduction of the targets to correctness of the search. -/
theorem algorithms_correct {s : Step} (hs : Partrec (run s))
    (h : ∀ (P : Problem) (α : P.K) (u : Input), P.Encoded α u →
      ∀ m, Allowed P m → ∃ a ∈ run s (issue u m), P.Solved α a.1 (budget m a.2)) :
    SolverSpecification (solve s) (prescribe s) := by
  unfold solve prescribe solveStep prescribeStep
  simp only [find_map]
  constructor
  · have hq : Primrec (fun u => issue u (1, 1)) := primrec_issue.comp .id (.const _)
    have ha : Primrec (fun a : Answer => (a.1, Int.ofNat a.2.succ)) :=
      .pair .fst (primrec_ofNat.comp (.comp .succ .snd))
    exact (hs.comp hq.to_comp).map ((ha.comp .snd).to_comp.to₂)
  · intro u P α hu
    obtain ⟨a, ha, he⟩ := h P α u hu (1, 1) (.inr rfl)
    refine ⟨a.1, a.2.succ, Part.mem_map _ ha, by positivity, ?_⟩
    simpa [budget] using he
  · have hq : Primrec (fun p : Input × ℤ => issue p.1 (0, p.2)) :=
      primrec_issue.comp .fst (.pair (.const _) .snd)
    exact (hs.comp hq.to_comp).map ((Computable.fst.comp .snd).to₂)
  · intro u P α hu hd C
    obtain ⟨a, ha, he⟩ := h P α u hu (0, C) (.inl hd)
    exact ⟨a.1, Part.mem_map _ ha, by simpa [budget] using he⟩

end Algorithm
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Steps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The eff tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `Solves A (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

/-! ### Builder lemmas -/

open EProg

universe u


theorem ensureEv (s : EEnv) (e : EProg) (p : Prop) (A : ETask)
    (h : Solves A (e.run s)) (hp : p) : Solves (ensureE p A) (e.run s) :=
  ⟨hp, h⟩

theorem someEv (s : EEnv) (e : EProg) (α : Sort u) (A : α → ETask)
    (x : α) (h : Solves (A x) (e.run s)) : Solves (eSome A) (e.run s) :=
  ⟨x, h⟩

/-! ### Expression builders -/

open Lean Meta


end OAI.NumberTheory.Transcendence.Effective.Tactic

/-! # Individual steps for eff manual proofs -/
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Logic -/

/-! ### Bool -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_bool_toNat : Eff Bool.toNat := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) fun (b : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Bool.toNat b)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Bool.toNat b)) (@id (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Bool.toNat b))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool b) algorithm)))))

/-! ### Prod -/

universe z

/-! ### Sigma -/

/-! ### Subtype -/

/-! ### Trivial types -/

/-! ### Function combinators, casts -/

end OAI.NumberTheory.Transcendence.Effective

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repLinearEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repLocalization _root_.OAI.NumberTheory.Transcendence.Effective.repModQuot _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSubmodule _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_enum_nat : Can (enumerate ℕ) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) (OAI.NumberTheory.Transcendence.Effective.Tactic.someEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (Nat → Nat → Prop) (fun (p : Nat → Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : Nat), @Exists Nat fun (n : Nat) ↦ p n x) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ p n x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (p n x) fun (x_1 : p n x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x))) (fun (n x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : Nat), @Exists Nat fun (n : Nat) ↦ @Eq Nat x n) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : Nat), @Exists Nat fun (n : Nat) ↦ @Eq Nat x n) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.ensureEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (∀ (x : Nat), @Exists Nat fun (n : Nat) ↦ @Eq Nat x n) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (OAI.NumberTheory.Transcendence.Effective.solveBoth OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists Nat fun (x : Nat) ↦ @Eq Nat x n) fun (h : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat h) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists Nat fun (x : Nat) ↦ @Eq Nat x h)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat h)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists Nat fun (x : Nat) ↦ @Eq Nat x h)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists Nat fun (x : Nat) ↦ @Eq Nat x h)) (OAI.NumberTheory.Transcendence.Effective.Tactic.trueEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Exists Nat fun (x : Nat) ↦ @Eq Nat x h) (@Exists.intro Nat (fun (x : Nat) ↦ @Eq Nat x h) h (@rfl Nat h)))))) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.eAll Nat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat x n) fun (x_1 : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n)) (x : Nat) (h : @Eq Nat x n) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n)) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n))) (@congrArg Nat Prop x n (fun (_a : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat _a)) h)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) algorithm)))))))) fun (x : Nat) ↦ @Exists.intro Nat (fun (n : Nat) ↦ @Eq Nat x n) x (@rfl Nat x)))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_enum_list_literal :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun
    (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun
    (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))))
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as))
    (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (l : List α) (hl : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem)
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token)
    (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length)
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem
    (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) (OAI.NumberTheory.Transcendence.Effective.Tactic.someEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun
    (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (Nat → α → Prop) (fun (p : Nat → α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : α), @Exists Nat fun (n : Nat) ↦ p n x) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ p n x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun
    (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (p n x) fun (x_1 : p n x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x))) (fun (n : Nat) (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α)
    (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : α), @Exists Nat fun (n : Nat) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE
    (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))))
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as))
    (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : α), @Exists Nat fun (n : Nat) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists
    (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.ensureEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i
    (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (∀ (x : α), @Exists Nat fun (n : Nat) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop)
    (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))))
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as))
    (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n
    (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1
    (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun
    (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x)) (OAI.NumberTheory.Transcendence.Effective.solveBoth (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i
    (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α
    (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n
    (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat)
    (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (n : Nat) ↦ @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i
    (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x)) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x)) (@OAI.NumberTheory.Transcendence.Effective.Tactic.viaVal (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE
    (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) Prop OAI.NumberTheory.Transcendence.Effective.repProp (@Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem
    (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@LT.lt Nat instLTNat n (@List.length α l)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat)
    (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LT.lt Nat instLTNat n (@List.length α l))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@List.length α l)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LT.lt Nat instLTNat n (@List.length α l))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun
    (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (y : Nat) ↦ @LT.lt Nat instLTNat n y) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LT.lt Nat instLTNat x y) OAI.NumberTheory.Transcendence.Effective.eff_nat_lt (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore
    (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) algorithm) (@List.length α l)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@List.length α l)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves
    (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) OAI.NumberTheory.Transcendence.Effective.can_list_length (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) α h l) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) h_1))))) (@propext (@LT.lt Nat instLTNat n (@List.length α l)) (@Exists α fun (x : α) ↦ @Exists
    (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@Iff.intro (@LT.lt Nat instLTNat n (@List.length α l)) (@Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Exists.intro α (fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) (@Exists.intro (@LT.lt Nat instLTNat n (@List.length α l)) (fun (h_2 : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h_2) (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h)) h
    (@rfl α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h)))) fun (x : @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @Exists.casesOn α (fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) (fun (x : @Exists α fun (x : α) ↦ @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @LT.lt Nat instLTNat n (@List.length α l)) x fun (w : α) (h : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) w) ↦ @Exists.casesOn (@LT.lt Nat instLTNat n (@List.length α l)) (fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem
    (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) w) (fun (x : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) w) ↦ @LT.lt Nat instLTNat n (@List.length α l)) h fun (w_1 : @LT.lt Nat instLTNat n (@List.length α l)) (h : @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n w_1) w) ↦ w_1))))) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α
    (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun
    (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x) fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun
    (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h x) fun
    (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n)) (x : α) (h_2 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α)
    (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h x) (@Exists.casesOn (@LT.lt Nat instLTNat n (@List.length α l)) (fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x)
    (fun (x_1 : @Exists (@LT.lt Nat instLTNat n (@List.length α l)) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) x) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_2 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun
    (@LT.lt Nat instLTNat x_2 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_2 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_2 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_2 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h x)) h_2 fun (w : @LT.lt Nat instLTNat n (@List.length α l)) (h_3 : @Eq α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n w) x) ↦ @Eq.ndrec α (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n w) (fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)
    (@OAI.NumberTheory.Transcendence.Effective.getE α h x)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1
    (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n w)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy (@OAI.NumberTheory.Transcendence.Effective.getE (@LT.lt Nat instLTNat n (@List.length α l)) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat n (@List.length α l))) w) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as))
    (@List.instGetElemNatLtLength α) l n w)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem
    (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE (@LT.lt Nat instLTNat n (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat n (@List.length α l)) (fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat n (@List.length α l))) fun (x : @LT.lt Nat instLTNat n (@List.length α l)) ↦ h) fun (h : @LT.lt Nat instLTNat n (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l n h) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.getE ((i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α)
    (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α l) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@LT.lt Nat instLTNat x (@List.length α l)) (fun (h : @LT.lt Nat instLTNat x (@List.length α l)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x (@List.length α l))) fun (x : @LT.lt Nat instLTNat x (@List.length α l)) ↦ h) fun (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((l : List α) → (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ (i : Nat) → @LT.lt Nat instLTNat i (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α x) → α) OAI.NumberTheory.Transcendence.Effective.repNat fun (x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun
    (@LT.lt Nat instLTNat x_1 (@List.length α x)) (fun (h : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@LT.lt Nat instLTNat x_1 (@List.length α x))) fun (x : @LT.lt Nat instLTNat x_1 (@List.length α x)) ↦ inst) fun (l : List α) (i : Nat) (h : @LT.lt Nat instLTNat i (@List.length α l)) ↦ @GetElem.getElem (List α) Nat α (fun (as : List α) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length α as)) (@List.instGetElemNatLtLength α) l i h) OAI.NumberTheory.Transcendence.Effective.can_list_getElem (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) α h l) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) h_1)) n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) algorithm) w) True.intro)) x h_3)))))) fun (x : α) ↦ @List.getElem_of_mem α x l (hl x))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_enum_of_list :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.listAll α h) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (ls : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.listAll α h)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) (OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h)) (List α) (fun (l : List α) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l)) (fun (l : List α) ↦ OAI.NumberTheory.Transcendence.Effective.Tactic.unpackEnsure_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h)) (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) fun (hl : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) (h_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α h) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (List α) fun (l : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) fun (x : ∀ (x : α), @Membership.mem α (List α) (@List.instMembership α) l x) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) l) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_list_literal (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) α h l hl) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) h_1))))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.listAll α h) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.listAll α h) ls)))))

@[reducible] private noncomputable def ec10460_18304_1_48 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec10460_18304_1_46 OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{0, 0}

@[reducible] private noncomputable def ec10460_18304_1_51 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec10460_18304_1_47 OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{0, 0}

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repLinearEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repLocalization _root_.OAI.NumberTheory.Transcendence.Effective.repModQuot _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSubmodule _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectivity with finite types

`listAll`, `finData`, finite-domain functions, equivalences; bounded
quantification and more semidecision rules.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Finite enumeration -/


set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_listAll_bool : Can (listAll Bool) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun
    (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) (OAI.NumberTheory.Transcendence.Effective.Tactic.someEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst)
    (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (List Bool) (fun (l : List Bool) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : Bool), @Membership.mem Bool (List Bool) (@List.instMembership Bool) l x) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) l)) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) (OAI.NumberTheory.Transcendence.Effective.Tactic.ensureEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun
    (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (∀ (x : Bool), @Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) x) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α)
    (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun
    (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil))) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons)
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil)) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.true (@List.nil Bool))) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool → List Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun (List Bool) (fun (tail : List Bool) ↦ List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) fun (x : List Bool) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.false)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons OAI.NumberTheory.Transcendence.Effective.envNil Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false) OAI.NumberTheory.Transcendence.Effective.eff_bool_false OAI.NumberTheory.Transcendence.Effective.envNil) (@List.cons Bool Bool.true (@List.nil Bool))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun
    (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true)) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.nil Bool)) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.true (@List.nil Bool))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) (@OAI.NumberTheory.Transcendence.Effective.getE (List Bool → List Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun (List Bool) (fun (tail : List Bool) ↦ List Bool) (@OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) fun (x : List Bool) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@List.cons Bool Bool.true)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (α → List α → List α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (head : α) ↦ List α → List α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (tail : List α) ↦ List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.cons α)) OAI.NumberTheory.Transcendence.Effective.can_list_cons OAI.NumberTheory.Transcendence.Effective.envNil Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true) OAI.NumberTheory.Transcendence.Effective.eff_bool_true OAI.NumberTheory.Transcendence.Effective.envNil) (@List.nil Bool)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) (@List.nil α)) OAI.NumberTheory.Transcendence.Effective.can_list_nil OAI.NumberTheory.Transcendence.Effective.envNil Bool OAI.NumberTheory.Transcendence.Effective.repBool))))) fun
    (x : Bool) ↦ @Bool.casesOn (fun (x : Bool) ↦ @Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) x) x (@of_eq_true (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) Bool.false) (@Eq.trans Prop (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) Bool.false) (Or (@Eq Bool Bool.false Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false)) True (@propext (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) Bool.false) (Or (@Eq Bool Bool.false Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false)) (@List.mem_cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false)) (@Eq.trans Prop (Or (@Eq Bool Bool.false Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false)) (Or True False) True (@congr Prop Prop (Or (@Eq Bool Bool.false Bool.false)) (Or True) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false) False (@congrArg Prop (Prop → Prop) (@Eq Bool Bool.false Bool.false) True Or
    (@eq_self Bool Bool.false)) (@Eq.trans Prop (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false) (Or (@Eq Bool Bool.false Bool.true) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.false)) False (@propext (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.false) (Or (@Eq Bool Bool.false Bool.true) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.false)) (@List.mem_cons Bool Bool.true (@List.nil Bool) Bool.false)) (@Eq.trans Prop (Or (@Eq Bool Bool.false Bool.true) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.false)) (Or False False) False (@congr Prop Prop (Or (@Eq Bool Bool.false Bool.true)) (Or False) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.false) False (@congrArg Prop (Prop → Prop) (@Eq Bool Bool.false Bool.true) False Or Bool.false_eq_true) (@eq_false (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.false) (@List.not_mem_nil Bool Bool.false))) (or_self False)))) (or_false True)))) (@of_eq_true (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) Bool.true) (@Eq.trans Prop (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true
    (@List.nil Bool))) Bool.true) (Or (@Eq Bool Bool.true Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true)) True (@propext (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool))) Bool.true) (Or (@Eq Bool Bool.true Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true)) (@List.mem_cons Bool Bool.false (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true)) (@Eq.trans Prop (Or (@Eq Bool Bool.true Bool.false) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true)) (Or False True) True (@congr Prop Prop (Or (@Eq Bool Bool.true Bool.false)) (Or False) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true) True (@congrArg Prop (Prop → Prop) (@Eq Bool Bool.true Bool.false) False Or Bool.true_eq_false) (@Eq.trans Prop (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true) (Or (@Eq Bool Bool.true Bool.true) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.true)) True (@propext (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.cons Bool Bool.true (@List.nil Bool)) Bool.true) (Or (@Eq Bool Bool.true Bool.true) (@Membership.mem Bool
    (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.true)) (@List.mem_cons Bool Bool.true (@List.nil Bool) Bool.true)) (@Eq.trans Prop (Or (@Eq Bool Bool.true Bool.true) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.true)) (Or True False) True (@congr Prop Prop (Or (@Eq Bool Bool.true Bool.true)) (Or True) (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.true) False (@congrArg Prop (Prop → Prop) (@Eq Bool Bool.true Bool.true) True Or (@eq_self Bool Bool.true)) (@eq_false (@Membership.mem Bool (List Bool) (@List.instMembership Bool) (@List.nil Bool) Bool.true) (@List.not_mem_nil Bool Bool.true))) (or_false True)))) (or_true False))))))))

/-! ### Quantification -/

/-! ### Semideciding equality -/

/-! ### Equivalences -/


universe z

/-! ### Equivalence with Fin -/

/-! ### Functions on a finite domain -/

/-! ### Examples -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective arithmetic

The usual arithmetic on naturals, integers, rationals; casts; rational
algebra map; integer powers; rounding.

As usual, natural numbers use `Eff`'s standard representation (partial
recursive programs producing them), integers are via positive/negative
parts and rationals via numerator and denominator.

Rational casts: `eff` knows rational casts to division rings and rational
algebra maps into division rings. See also `can_algebraMap_rat_enum`
(for enumerable ℚ-algebras; not automatic).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v

/-! ## Some more operations on naturals -/

/-! ## Integers -/

/-! ## Integer powers, casts -/

/-! ## Rationals -/

/-! ## Rational actions and casts -/

/-! ## Rounding -/

@[reducible] private noncomputable def ec23793_13752_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_13752_1_1 OAI.NumberTheory.Transcendence.Effective.can_enum_nat

/-! ## Tests -/

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finsupp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finitely supported functions

Builds on the sparse representation, including semidecidable equality
over semidecidable label and coefficient types.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open _root_.OAI.NumberTheory.Transcendence.Effective.Vector


variable {ι M : Type*} [AddCommMonoid M]

universe u_3 u_4

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_5.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_4.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_6.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_3.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_24.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_6.{ec_u_3, ec_u_4} ec91050_1404_1_18.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_25.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_5.{ec_u_3, ec_u_4} ec91050_1404_1_18.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_26.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec91050_1404_1_25.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_30.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_11.{ec_u_3, ec_u_4} ec91050_1404_1_26.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_31.{ec_u_4, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_13.{ec_u_4} ec91050_1404_1_24.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_1404_1_32.{ec_u_4, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec91050_1404_1_31.{ec_u_4, ec_u_3}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_2532_1_15 OAI.NumberTheory.Transcendence.Effective.can_enum_of_list.{0}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_2532_1_16

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_39.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_2532_1_37.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_40.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_2532_1_38.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_41.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_2532_1_40.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_2532_1_42.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_2532_1_39.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_3038_1_35.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_3038_1_33.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_3038_1_36.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_3038_1_34.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_3038_1_37.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_3038_1_36.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] private noncomputable def ec91050_3038_1_38.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_3038_1_35.{ec_u_3, ec_u_4}

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Polynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective polynomials

* Basic operations, degrees, coefficients, evaluation, differentiation.
* Compute from monomials: `can_liftAdd`, `can_induction`. Or use
  `eff_destruct!`: one case, sum of monomials in a list.
* Dense induction: `can_horner`.
* `can_bound`: find an upper bound on degree.
* Many operations also work with just semidecidable equality on coefficients;
  in particular this condition propagates to polynomials, and even monicity
  is semidecidable.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Poly

open Polynomial

@[reducible] private noncomputable def ec68089_5993_1_10.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec68089_5993_1_9.{u_1} OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{0, u_1}

@[reducible] private noncomputable def ec68089_5993_1_13.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec68089_5993_1_8.{u_1} OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{0, u_1}

@[reducible] private noncomputable def ec68089_5993_1_14.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec68089_5993_1_13.{u_1}

@[reducible] private noncomputable def ec68089_5993_1_15.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec68089_5993_1_10.{u_1}

@[reducible] private noncomputable def ec68089_5993_1_17.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec68089_5993_1_14.{u_1} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec68089_5993_1_18.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec68089_5993_1_15.{u_1} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec68089_5993_1_20.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec68089_5993_1_14.{u_1} ec68089_5993_1_2

@[reducible] private noncomputable def ec68089_5993_1_21.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec68089_5993_1_15.{u_1} ec68089_5993_1_2

@[reducible] private noncomputable def ec68089_5993_1_24.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec68089_5993_1_5 ec68089_5993_1_20.{u_1}

@[reducible] private noncomputable def ec68089_5993_1_30.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec68089_5993_1_24.{u_1} ec68089_5993_1_21.{u_1}

end OAI.NumberTheory.Transcendence.Effective.Poly
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective multivariate polynomials

* Basic operations inherited from add-monoid algebras. Does not require
  decidable equality on the variables. If the variables and coefficients
  have semidecidable equality, so do polynomials.
* `can_sparse` or `eff_destruct!`: write as a sum of monomials.
  `can_induction`: zero, constants, add and multiply-by-variable.
* `can_liftAdd` for additive functions, `can_lift` for ring homs.
* Substitution, renaming, some degree and support operations,
  and various equivalences for rearranging variables.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Mv

open MvPolynomial


universe u_1 u_2

@[reducible] private noncomputable def ec33358_5381_1_10.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_5381_1_6.{ec_u_2, ec_u_1} OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{ec_u_2, ec_u_1}

@[reducible] private noncomputable def ec33358_5381_1_11.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_5381_1_7.{ec_u_2, ec_u_1} OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{ec_u_2, ec_u_1}

@[reducible] private noncomputable def ec33358_5381_1_13.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_5381_1_11.{ec_u_2, ec_u_1}

@[reducible] private noncomputable def ec33358_5381_1_14.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_5381_1_10.{ec_u_2, ec_u_1}

@[reducible] private noncomputable def ec33358_5381_1_15.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec33358_5381_1_14.{ec_u_2, ec_u_1} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec33358_5381_1_16.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec33358_5381_1_13.{ec_u_2, ec_u_1} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec33358_5381_1_18.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec33358_5381_1_13.{ec_u_2, ec_u_1} ec33358_5381_1_0

@[reducible] private noncomputable def ec33358_5381_1_19.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec33358_5381_1_14.{ec_u_2, ec_u_1} ec33358_5381_1_0

@[reducible] private noncomputable def ec33358_5381_1_22.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_5381_1_5 ec33358_5381_1_19.{ec_u_2, ec_u_1}

@[reducible] private noncomputable def ec33358_5381_1_28.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_5381_1_22.{ec_u_2, ec_u_1} ec33358_5381_1_18.{ec_u_2, ec_u_1}

universe u_3

universe u_4

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

/-! ## Multivariate polynomials -/

open MvPolynomial

@[reducible] private noncomputable def ec23517_7827_1_27 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_7827_1_26 OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{0, 0}

@[reducible] private noncomputable def ec23517_7827_1_28 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_7827_1_25 OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{0, 0}

@[reducible] private noncomputable def ec23517_7827_1_31 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_28 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec23517_7827_1_32 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_27 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec23517_7827_1_35 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_1 ec23517_7827_1_31

@[reducible] private noncomputable def ec23517_9587_1_28 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_24 OAI.NumberTheory.Transcendence.Effective.can_fst_s844.{0, 0}

@[reducible] private noncomputable def ec23517_9587_1_29 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_9587_1_25 OAI.NumberTheory.Transcendence.Effective.can_snd_s844.{0, 0}

@[reducible] private noncomputable def ec23517_9587_1_31 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_28 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec23517_9587_1_32 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_29 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] private noncomputable def ec23517_9587_1_50 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_44 ec23517_9587_1_31

@[reducible] private noncomputable def ec23517_9587_1_55 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23517_9587_1_36 ec23517_9587_1_50

@[reducible] private noncomputable def ec23517_9587_1_56 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_9587_1_55 ec23517_9587_1_32

@[reducible] private noncomputable def ec23517_9587_1_57 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec23517_9587_1_56

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem natDegree_le (q : Coeff) : q.val.natDegree ≤ q.length := by
  induction q with
  | nil => simp [val_nil]
  | cons r q ih =>
    rw [val_cons, List.length_cons, add_comm _ 1]
    exact natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (add_le_add (by simp) ih))

variable {q : Coeff} {α : K}

namespace Represents

variable [NumberField K]

theorem finrank_le (h : q.Represents α) : Module.finrank ℚ K ≤ q.length := by
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp h.2, ← h.1]
  exact q.natDegree_le

end Represents
end Coeff

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Properness
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properness of the exceptional set

The complement of the proposed exceptional set is nonempty exactly when the
corresponding polynomial system is solvable over an algebraically closed field.
The choice of that extension field does not affect the criterion.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
  {P : Patch π} {α : K} {k : Coeff} {q : EqPatch}
  (hα : k.Represents α) (hq : q.Encodes α P) (p : Poly)

include hα hq

variable [LocallyOfFiniteType π]

lemma valid_iff : Valid k q p ↔ (P.outside α p : Set X).Nonempty :=
  exists_off_iff hα hq p _

end OAI.NumberTheory.EffectiveVojta.CutSolver
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

variable (A : Fam C)

theorem raw_std (c : C) (n : ℕ) : (std c).raw n = (n : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Quotation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.abs_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.fold_sup_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.nsmul_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sum_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sup'_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_abs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_nsmul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_smul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_nsmul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sum _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_ratCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw_eq _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quoting standard data

Represent a standard input in the model by a numeral and one fixed decoding
symbol, uniformly over the possible inputs.
-/

section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

namespace ManySortedModel

variable {C : Type u} {α : Type} [Primcodable α] [Nonempty α]

variable [Named α]

@[simp] theorem quote_std (c : C) (x : α) : (std c).quote x = x := by
  rw [quote_eq, raw_std]
  exact decodeD_encode x

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Specification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search for an exceptional equation and bound

The input specifies a number field, a list of patches and auxiliary data.
Acceptance implies validity and rules out counterexamples with sufficient
slack on the indicated principal open. A condition at a generic point of
one nonempty patch suffices to guarantee termination.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

universe u
variable {C : Type u}

namespace Ctx

variable {L G : Type} {F : Fam C} (D : Ctx L G F)

section

variable [∀ c, Field (F c)]

/-- Solver postcondition follows from no rejection. -/
theorem accepts [Nonempty C] (i : Instance L G) (a : Answer)
    (h : ∀ c, ¬D.Reject c i a) : D.Accepts i a := by
  simp only [Reject, not_not] at h
  obtain ⟨q, l, e, hv, -⟩ := h (Classical.arbitrary C)
  refine ⟨q, l, e, hv, fun c => ?_⟩
  obtain ⟨_, _, e', -, hc⟩ := h c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  exact hc

end

end Ctx

end OAI.NumberTheory.EffectiveVojta.CutSolver
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PrimitiveNormalization
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive normalization and reduction of homogeneous equations

This file proves the elementary valuation-theoretic facts for interpreting
the homogeneous contact test of the statement.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

variable {F : Type} [Field F] {ι : Type} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### Existence -/

/-! ### Independence of choices -/

variable {v : Valuation F Γ}

private lemma val_le {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a ≤ v b := by
  obtain ⟨i, hi : v (b * u i) = 1⟩ := hb.2
  calc
    v a = v a * v (b * u i) := by rw [hi, mul_one]
    _ = v b * v (a * u i) := by rw [map_mul, map_mul, mul_left_comm]
    _ ≤ v b := mul_le_of_le_one_right zero_le (ha.1 i)

private lemma val_eq {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a = v b :=
  le_antisymm (val_le ha hb) (val_le hb ha)

variable {r : K →+* F} {p : MvPolynomial ι K} {a b : F}

lemma PrimitiveScale.val_eq (ha : PrimitiveScale v r p a)
    (hb : PrimitiveScale v r p b) : v a = v b :=
  HomogContact.val_eq ha hb

lemma primitive_eval_val_eq {e : ProjectiveEmbedding π} {x : X.pt F}
    {u u' : Fin e.n → F}
    (hr : e.Rep x u) (hr' : e.Rep x u') (h : Primitive v u) (h' : Primitive v u')
    {p : MvPolynomial (Fin e.n) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    v (p.eval₂ r u) = v (p.eval₂ r u') := by
  obtain ⟨c, rfl⟩ := hr.exists_unit_smul hr'
  have hc : v c = 1 :=
    (val_eq (u := u) (b := 1) h' (by simpa using h)).trans (map_one v)
  have hs : p.eval₂ r (c • u) = (c : F) ^ d * p.eval₂ r u :=
    PSpace.hom_eval_scale hp (MvPolynomial.eval₂Hom _ _) (MvPolynomial.eval₂Hom _ _) _
      (by simp) (by simp [Units.smul_def])
  rw [hs, map_mul, map_pow, hc, one_pow, one_mul]

/-! ### Literal reduction -/

open MvPolynomial IsLocalRing

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousContact
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous contact

Contact is independent of the chosen primitive vectors. Points off
the divisor have contact at only finitely many places.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open OAI.NumberTheory.Transcendence.Arith Filter

variable [NumberField K] {F : Type} [Field F] [NumberField F] {D : Set X}
variable {c : HomogContact π D} {x : X.pt F} {w : FinPlace F}

/-- At a contact, each nonzero equation vanishes on reduction in
**any** locally primitive normalization of the coordinates and coefficients.
See `eval_reduction_eq_zero_iff` for the literal residue field reading. -/
theorem reduction_of_hit (h : c.hit x w)
    {u} (hr : c.embedding.Rep x u) (hu : Primitive (w.valuation F) u)
    {p} (hp : p ∈ c.equations) (hne : p ≠ 0) {a : F}
    (ha : PrimitiveScale (w.valuation F) (π.pt x).toRingHom p a) :
    w.valuation F (a * p.eval₂ (π.pt x).toRingHom u) < 1 := by
  obtain ⟨-, u', hr', hu', h⟩ := h
  obtain ⟨b, hb, hlt⟩ := h p hp hne
  obtain ⟨d, hd⟩ := c.cuts.1 p hp
  rw [map_mul, ha.val_eq hb, primitive_eval_val_eq hr hr' hu hu' hd, ← map_mul]
  exact hlt

private lemma eventually_val_one {a : F} (ha : a ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, w.valuation F a = 1 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one ha)] with w hw
  rw [← map_one (w.valuation F), le_antisymm_iff, ← w.abv_le_iff, ← w.abv_le_iff,
    ← le_antisymm_iff, map_one]
  exact hw

private lemma eventually_primitive_rep {n : ℕ} {u : Fin n → F}
    (h : ∃ i, u i = 1) :
    ∀ᶠ w : FinPlace F in cofinite, Primitive (w.valuation F) u := by
  have h' : ∀ᶠ w : FinPlace F in cofinite, ∀ i, w.abv (u i) ≤ 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (Place.eventually_le_one (u i))
  obtain ⟨i, hi⟩ := h
  filter_upwards [h'] with w hw
  exact ⟨fun j => (w.abv_le_one_iff _).mp (hw j), i, by rw [hi, map_one]⟩

omit [NumberField K] in
private lemma eventually_primitiveScale_one {ι : Type} {p : MvPolynomial ι K}
    (r : K →+* F) (hp : p ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, PrimitiveScale (w.valuation F) r p 1 := by
  have h' : ∀ᶠ w : FinPlace F in cofinite,
      ∀ m ∈ p.support, w.valuation F (r (p.coeff m)) = 1 :=
    p.support.finite_toSet.eventually_all.mpr fun m hm =>
      eventually_val_one ((map_ne_zero r).mpr (MvPolynomial.mem_support_iff.mp hm))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  filter_upwards [h'] with w hw
  simp only [PrimitiveScale, Primitive, one_mul]
  refine ⟨fun i => ?_, m, hw m hm⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  · exact (hw i (MvPolynomial.mem_support_iff.mpr hi)).le

theorem finite_hit (c : HomogContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | c.hit x w}.Finite := by
  obtain ⟨u, hr, hu⟩ := c.embedding.exists_rep_eq_one x
  rw [c.cuts.2 x u hr] at hx
  push Not at hx
  obtain ⟨p, hp, hne⟩ := hx
  have hp' : p ≠ 0 := by rintro rfl; simp at hne
  rw [← compl_compl {w | c.hit x w}]
  apply (eventually_cofinite (p := fun w => ¬ c.hit x w)).mp
  filter_upwards [eventually_primitive_rep hu,
    eventually_primitiveScale_one (π.pt x).toRingHom hp', eventually_val_one hne]
    with w hu' hscale hv h
  have hlt := reduction_of_hit h hr hu' hp hp' hscale
  rw [one_mul, hv] at hlt
  exact lt_irrefl _ hlt

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContact_ReductionTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting contact in a model

Reduction exists and is unique at each nonexcluded finite place. Lifting
in a patch disjoint from the closed target proves finiteness of the
contacts. When the guards pass, `Presented.test_iff` characterizes
contact by evaluating coordinates and polynomials at the original point.
This argument works for arbitrary valuations.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.ModelContact

open ContactCode

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] {R : ValuationSubring F}

section std

variable [NumberField F]

private theorem ev_integral (ys : List F) :
    ∀ᶠ (w : FinPlace F) in cofinite, Integral (· ∈ finRing w) ys := by
  induction ys with
  | nil => simp [Integral]
  | cons a ys ih =>
    have : ∀ᶠ (w : FinPlace F) in cofinite, w.abv a ≤ 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one a)
    filter_upwards [this, ih] with w hw hw'
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (mem_finRing ..).mpr hw
    · exact hw' _ ht

theorem finite_hit (m : ModelContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | m.hit x w}.Finite := by
  let U : m.Y.Opens := ⟨_, m.closed.isOpen_compl⟩
  have : (m.j.pt x).support ∈ U := by
    rw [Scheme.pt.support_pt]
    change x.support ∉ m.j ⁻¹' m.target
    rw [m.preimage]
    exact hx
  obtain ⟨q, hq, hle⟩ := Patch.exists_mem_patch_le m.model this
  suffices ∀ᶠ w in cofinite, ¬ m.hit x w by simpa [eventually_cofinite]
  filter_upwards [ev_integral (q.coord (m.j.pt x))] with w hw
  rintro ⟨_, y, hy, h⟩
  exact hle ((patch_iff q y hy).mpr ⟨hq, hw⟩) h

end std

end OAI.NumberTheory.EffectiveVojta.ModelContact
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_Ramification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two finite-place costs

* `penalty` counts at most one step when coordinates aren't all units.
* `ram` counts (ramification index minus one) steps. Summed with
  local weights, it fits under the log root discriminant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _

end -- public

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Contact_CountingFunction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The truncated counting function

The counting function satisfies `ContactReading`. Each place selected
by the test contributes once. At a finite place the product of the
weight and the step equals the normalized logarithm of the residue
field size. The valuation ring is the localization of the integers at
that place. Excluded primes are detected by contraction to the base field.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.Contact

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] [NumberField F]

theorem finite_hit (t : Contact π D) (x : X.pt F) (hD : x.support ∉ D) :
    {w | t.hit x w}.Finite := by
  cases t with
  | inl m => exact m.finite_hit x hD
  | inr m => exact m.finite_hit x hD

private theorem count_sum (t : Contact π D) (x : X.pt F) (s : Finset (FinPlace F))
    (h : ∀ w, w ∈ s ↔ t.hit x w) :
    t.count x = (∑ w ∈ s, Real.log w.asIdeal.absNorm) / Module.finrank ℚ F := by
  rw [count, finsum_eq_sum_of_support_subset _ (s := s)]
  · congr 1
    exact Finset.sum_congr rfl fun w hw => ite_eq_left ((h w).mp hw)
  · intro w hw
    exact (h w).mpr (Classical.byContradiction fun hn => hw (ite_eq_right hn))

variable {t : Contact π D} {α : k} {a : Patch π} {C : ContactCode}

theorem Presented.reading (h : t.Presented α a C) [Algebra k F]
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap k F))
    (hs : x.support ∈ a.U) (hD : x.support ∉ D) :
    ContactReading C (algebraMap k F α) (a.coord x) (t.count x) := by
  classical
  let s := (t.finite_hit x hD).toFinset
  have hs' : ∀ w, w ∈ s ↔ t.hit x w := by simp [s]
  let S := s.image Place.fin
  have hS {w} (hw : w ∈ s) : Place.fin w ∈ S := Finset.mem_image_of_mem _ hw
  let c := Finsupp.onFinset S (fun v => if v ∈ S then ArithmeticJacobian.step v else 0)
    (by intro v; contrapose!; exact fun h => ite_eq_right h)
  have hc : 0 ≤ c := fun v => ite_nonneg (ArithmeticJacobian.step_nonneg _) le_rfl
  have he {v} (hv : v ∈ S) : c v = ArithmeticJacobian.step v := ite_eq_left hv
  refine ⟨c, ?_, hc, ?_⟩
  · rw [count_sum _ _ s hs', Finset.sum_div, finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_image (fun _ _ _ _ => Place.fin.inj)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [he (hS hw)]
      exact (ArithmeticJacobian.weight_mul_step w).symm
    · intro v hv
      by_contra hn
      have : c v = 0 := ite_eq_right hn
      exact hv (by simp only [this, mul_zero])
  · rintro (v | w) ht
    · exact hc _
    · have hw := h.testCorrect.std x hs w
      rw [hx, Sp.toRingHom_pt] at hw
      exact (he (hS ((hs' w).mpr (hw ht)))).ge

end OAI.NumberTheory.EffectiveVojta.Contact
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

/-! ## Arithmetic -/

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Fibre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fibre bases that compute section values by evaluation -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pullback pullbackPushforwardAdjunction)
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.FixedRank

open Comparison
open Geometry (lineMeaning)
open Geometry.Bridge (sheaf)

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
variable {M N : X.Modules} {U : X.Opens}

variable {L : X.Line}

variable [IsLocalRing R]

open IsLocalRing

lemma has_basis (h : IsLine M) (x : X.pt R) : Nonempty (Fibre M x.hom ≃ₗ[R] R) := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  exact ⟨(exists_basis e x).choose⟩

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_InterpretingHeights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of generating systems

`Generator.valueLists_eq` identifies the possible lists of values with
unit multiples of the evaluation tuple in line bundle coordinates.
Such lists always exist and give the same height. The height is invariant
under extension of algebraic fields.
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}} (G : Generator Y) {L : Y.Line}

section
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem Generator.nonempty_valueLists (y : Y.pt R) :
    (G.valueLists y).Nonempty :=
  ⟨_, (FixedRank.has_basis G.line y).some, rfl⟩

theorem Generator.exists_ne_zero_mem (y : Y.pt R) {vs} (h : vs ∈ G.valueLists y) :
    ∃ v ∈ vs, v ≠ 0 := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨i, hi⟩ := (G.generates e).exists_isUnit y.support
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (u.isUnit.mul (hi.map y.evalOs)).ne_zero⟩

end

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem coordHeight_ofFn {n : ℕ} (v : Fin n → F) :
    coordHeight (List.ofFn v) = projectiveHeight v :=
  projectiveHeight_congr
    (Set.ext fun _ => List.mem_iff_get.symm.trans List.mem_ofFn)

namespace Generator

private theorem coordHeight_raw (e : G.L ≅ sheaf L)
    (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = projectiveHeight (fun i => y.eval (raw e (G.s i))) := by
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact (coordHeight_ofFn _).trans
    (projectiveHeight_mul (Set.finite_range _) u.ne_zero)

theorem height_raw (e : G.L ≅ sheaf L) (y : Y.pt F) :
    G.height y = projectiveHeight (fun i => y.eval (raw e (G.s i))) :=
  coordHeight_raw G e y (Classical.epsilon_spec (G.nonempty_valueLists y))

theorem coordHeight_eq (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = G.height y := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  rw [G.height_raw e]
  exact coordHeight_raw G e y h

end Generator

variable {F' : Type} [Field F'] [CharZero F'] [Algebra.IsAlgebraic ℚ F']

theorem Generator.height_map (y : Y.pt F) (i : F →+* F') :
    G.height (y.map i) = G.height y := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  rw [G.height_raw e, G.height_raw e]
  simp_rw [y.eval_map]
  exact projectiveHeight_map i _

theorem Presentation.height_map {M : Y.Modules} (P : Presentation M)
    (y : Y.pt F) (i : F →+* F') :
    P.height (y.map i) = P.height y :=
  congrArg₂ (· - ·) (P.pos.height_map y i) (P.neg.height_map y i)

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_NumberFieldHeights
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of height readings on number field points
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [NumberField F]

private lemma test_of_coordHeight {r : Recipe} {β : F} {xs vs : List F}
    (hvs : vs ∈ r.eval β xs) (hn : ∃ z ∈ vs, z ≠ 0) :
    r.HeightTest β xs (coordHeight vs) := by
  have hr := Set.finite_range vs.get
  obtain ⟨z, hz, hn⟩ := hn
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  have : Nonempty (Fin vs.length) := ⟨i⟩
  refine ⟨vs, hvs, Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_abvMax hr),
    (projectiveHeight_eq hr).trans (Place.logHeight_eq _ hr), fun v => ⟨?_, ?_⟩⟩
  · intro z hz h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hz
    exact Real.log_le_log (v.abv.pos h) (v.le_abvMax hr j)
  · obtain ⟨j, hj⟩ := v.exists_eq_abvMax hr
    refine ⟨_, List.get_mem vs j, ?_, congrArg Real.log hj⟩
    have h := (v.abv.pos hn).trans_le (v.le_abvMax hr i)
    rintro he
    rw [← hj, he, map_zero] at h
    exact lt_irrefl _ h

variable {X Y : Scheme.{0}} {K : Type} [Field K] [Algebra K F] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K}

private lemma test_of_realizes {G : Generator Y} {r : Recipe} (h : G.Realizes f a α r)
    (y : Y.pt F) (hy : π.pt (f.pt y) = Sp.pt (algebraMap K F))
    (hx : (f.pt y).support ∈ a.U) :
    r.HeightTest (algebraMap K F α) (a.coord (f.pt y)) (G.height y) := by
  obtain ⟨⟨vs, hvs⟩, hval⟩ := h y hy hx
  rw [← G.coordHeight_eq y (hval hvs)]
  exact test_of_coordHeight hvs (G.exists_ne_zero_mem y (hval hvs))

/-- Reading the actual presentation height from source patch coordinates is possible. -/
theorem Presentation.Realizes.reading {L : Y.Modules} {P : Presentation L} {c : HeightCode}
    (h : P.Realizes f a α c) (y : Y.pt F) (hy : π.pt (f.pt y) = Sp.pt (algebraMap K F))
    (hx : (f.pt y).support ∈ a.U) :
    HeightReading c (algebraMap K F α) (a.coord (f.pt y)) (P.height y) :=
  ⟨_, _, test_of_realizes h.1 y hy hx, test_of_realizes h.2 y hy hx, rfl⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Problem_LocalHeightBound
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness via lift to a patch, over number fields -/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta.Problem

attribute [local instance] FieldOfDefinition.num

/-- Criterion in terms of number-field points on the patch upstairs. -/
theorem solved_of_num (P : Problem) (α : P.K) (e : Cut) (C : ℤ)
    (p : Patch P.π) (hp : P.patches[e.1]? = some p)
    (hne : (p.outside α e.2 : Set P.X).Nonempty)
    (h : ∀ {F : Type} [Field F] [NumberField F] [Algebra P.K F],
      Module.finrank P.K F ≤ P.b →
      ∀ y : P.Y.pt F,
        P.π.pt (P.f.pt y) = Sp.pt (algebraMap P.K F) →
        (P.f.pt y).support ∈ p.U →
        e.2.eval (algebraMap P.K F α) (p.coord (P.f.pt y)) ≠ 0 →
        (P.f.pt y).support ∉ P.D.support →
        P.hKD.height y ≤
          P.contact.count (P.f.pt y) + normalizedLogDiscriminant F + (P.ε : ℝ) * P.hA.height y + C) :
    P.Solved α e C := by
  refine ⟨p, hp, (p.outside α e.2).isOpen.isClosed_compl,
    Set.compl_ne_univ.mpr hne, ?_⟩
  intro x hz hd F hb
  let i := F.F.val.toRingHom
  let xf : P.X.pt F.F := ⟨F.desc.val⟩
  let xb : P.X.pt (AlgebraicClosure P.K) := ⟨x.val⟩
  have ext : xf.map i = xb := Scheme.pt.ext F.extends_eq
  have sup : xf.support = xb.support := by
    rw [← ext, xf.support_map]
  have hz' : xb.support ∈ p.outside α e.2 := not_not.mp hz
  have hi := P.iso_over p (List.mem_of_getElem? hp)
  obtain ⟨y, hy, -⟩ := existsUnique_lift hi xf (sup ▸ hz'.1)
  have hyb : P.f.pt (y.map i) = xb := by
    rw [Scheme.pt.pt_map, hy, ext]
  have unique (z : P.Y.pt _) (hh : z.hom ≫ P.f = x.val) : z = y.map i :=
    (existsUnique_lift hi xb hz'.1).unique (Scheme.pt.ext hh) hyb
  refine ⟨⟨_, congrArg Scheme.pt.hom hyb, unique⟩, fun z hh => ?_⟩
  have := Algebra.IsAlgebraic.trans ℚ P.K (AlgebraicClosure P.K)
  rw [unique z hh, Presentation.height_map, Presentation.height_map]
  have «over» : P.π.pt xf = Sp.pt (algebraMap P.K F.F) := Scheme.pt.ext F.desc.property
  have ha := (p.mem_outside _ _ «over»).mp (sup ▸ hz')
  specialize h hb y
  rw [hy] at h
  exact h «over» ha.1 ha.2 (sup ▸ hd)

end OAI.NumberTheory.EffectiveVojta.Problem
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Problem_PatchEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The patches and their associated data in an encoding
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Problem

variable {P : Problem} {α : P.K} {u : Input}

theorem Encoded.get (h : P.Encoded α u) {i : ℕ} {r}
    (hr : u.1.2[i]? = some r) :
    ∃ p, P.patches[i]? = some p ∧ P.Row α p r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have hj : i < P.patches.length := h.rows.length_eq.symm ▸ hi
  exact ⟨_, List.getElem?_eq_getElem hj, h.rows.get hj hi⟩

end OAI.NumberTheory.EffectiveVojta.Problem
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_Correctness
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness at standard points -/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

/-- An answer to the search query (accepted by the test) solves
every problem encoded this way. -/
theorem solved {P : Problem} {α : P.K} {u : Input} (hu : P.Encoded α u)
    (m : Mode) (a : Answer) (ha : task.Accepts (issue u m) a) :
    P.Solved α a.1 (budget m a.2) := by
  have := P.proper
  obtain ⟨q, r, ha, hv, hw⟩ := ha
  obtain ⟨p, hp, hq, hk, hl, hc⟩ := hu.get ha
  refine P.solved_of_num α _ _ p hp ((CutSolver.valid_iff hu.1 hq _).mp hv) ?_
  intro F _ _ _ hb y hy hin he hd
  let w : World := {
    F := F, β := algebraMap P.K F α, xs := p.coord (P.f.pt y), slack := a.2 }
  by_contra bad
  apply hw w ⟨hu.1.eval_map _, (hq.2 _).mpr ⟨_, hy, hin, rfl⟩, he⟩ le_rfl
  rw [← hu.2.2.1] at bad
  refine ⟨?_, _, _, _, hk.reading y hy hin, hl.reading y hy hin, hc.reading _ hy hin hd, bad⟩
  rw [← hu.2.1] at hb
  exact (Module.finrank_mul_finrank ℚ P.K F).symm.le.trans (Nat.mul_le_mul hu.1.finrank_le hb)

set_option synthInstance.maxSize 1000

/-- A sound partial recursive search terminating on promised queries gives both solvers. -/
theorem verified_of_sound (s : Step) (hs : Partrec (run s))
    (h : ∀ q, Promise q → ∃ a ∈ run s q, ∀ w, ¬Reject w q a) :
    SolverSpecification (solve s) (prescribe s) := by
  apply algorithms_correct hs
  intro P α u hu m hm
  obtain ⟨a, ha, h'⟩ := h _ ⟨P, α, u, m, hu, hm, rfl⟩
  exact ⟨a, ha, solved hu m a (task.accepts _ _ h')⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch

noncomputable section

universe u

variable {C : Type u} (dict : ℕ → Label C) (c : C)

/-- Realize any standard many-sorted model in a raw model, given a dictionary. -/
theorem worldward_std :
    ∃ w, Nonempty (Worldward (dict ∘ Label.key) (std c) w) :=
  ⟨_, ⟨Dictionary.expansion dict c⟩⟩

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Extraction_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing a dictionary of symbol labels

Given a goal `ManySortedModel.Traceable trail`, `agree_dict` collects labels
from `trail id`, builds the lookup function and proves agreement by
reflexivity. It visits shared subexpressions once.
-/

namespace OAI.NumberTheory.EffectiveVojta.Extraction

open ManySortedModel

universe u

variable {C : Type u}

/-! ## Helpers used in assembled terms -/

theorem useDictionary (trail : (Label C → Label C) → Trace C)
    (dict : ℕ → Label C) (h : trail (dict ∘ Label.key) = trail id) :
    Traceable trail :=
  ⟨dict, h⟩

/-! ## The tactic -/


end OAI.NumberTheory.EffectiveVojta.Extraction
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_BooleanTests
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean constraints on ground terms
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

namespace Test

theorem options_match (v : Table) (l : List Atom) :
    ∃ u ∈ options l, ∀ i ∈ l, u i = v i := by
  induction l with
  | nil => simp [options]
  | cons i l ih =>
    obtain ⟨u, hu, hm⟩ := ih
    refine ⟨setBit i u (v i), List.mem_flatMap.mpr ⟨u, hu, ?_⟩, fun j hj => ?_⟩
    · cases v i <;> simp
    · by_cases h : j = i
      · simp [h, setBit]
      · simpa [h, setBit] using hm j ((List.mem_cons.mp hj).resolve_left h)

@[simp] theorem feasible_iff (p : Test) :
    p.feasible = true ↔ ∃ v, p.eval v = true := by
  rw [feasible, List.any_eq_true]
  constructor
  · rintro ⟨v, -, h⟩; exact ⟨v, h⟩
  · rintro ⟨v, h⟩
    obtain ⟨u, hu, hm⟩ := options_match v p.support
    exact ⟨u, hu, (p.ext _ _ hm).trans h⟩

end Test

theorem eval_laws (v : Table) (k x y z w : ℕ) :
    (laws k x y z w).eval v = true ↔
    EqR v x x ∧
    (EqR v x y → EqR v y x) ∧
    (EqR v x y → EqR v y z → EqR v x z) ∧
    (EqR v x y → EqR v (ground.un k x) (ground.un k y)) ∧
    (EqR v x y → EqR v z w → EqR v (ground.bin k x z) (ground.bin k y w)) ∧
    (EqR v x y → TruthR v x → TruthR v y) := by
  simp [laws]

theorem eval_congrTest (v : Table) (n : ℕ) :
    (congrTest n).eval v = true ↔
      ∀ k < n, ∀ x < n, ∀ y < n, ∀ z < n, ∀ w < n, (laws k x y z w).eval v = true := by
  simp [congrTest]

theorem eval_goal (v : Table) (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) :
    (goal c φ ψ p n).eval v = true ↔
      (congrTest n).eval v = true ∧
      (game n φ true [0] []).eval v = true ∧
      (game n ψ false [1] [c.num ground p.1, c.num ground p.2]).eval v = true := by
  simp [goal]

/-! ## Compatible valuation -/

namespace Link

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)
include L

theorem map_eval (t : Tm) (e : List ℕ) :
    g (t.eval ground e) = t.eval w (e.map g) := by
  induction t with
  | var i =>
    simp only [Tm.eval, List.getElem?_map]
    cases e[i]? with
    | some => rfl
    | none => exact L.con 0
  | con k => exact L.con k
  | un k t ih => rw [Tm.eval, Tm.eval, L.un, ih]
  | bin k t u ih jh => rw [Tm.eval, Tm.eval, L.bin, ih, jh]

theorem map_num (c : Clock) (n : ℕ) :
    g (c.num ground n) = c.num w n := by
  induction n with
  | zero => exact L.map_eval _ []
  | succ n ih =>
    rw [Clock.num, Clock.num, L.map_eval, List.map_cons, List.map_nil, ih]

end Link

theorem sign_bool (x b : Bool) : Sign b (x = true) ↔ x = b := by
  cases b <;> cases x <;> simp [Sign]

theorem sign_neg (b : Bool) (p : Prop) : Sign b (¬ p) ↔ Sign (!b) p := by
  cases b <;> simp [Sign]

namespace Link

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)
include L

theorem lit_eq (b : Bool) (t u : Tm) (e : List ℕ) :
    v (t.eval ground e, some (u.eval ground e)) = b ↔
      Sign b ((Fm.eq t u).eval w (e.map g)) := by
  rw [← sign_bool, Fm.eval, ← L.map_eval, ← L.map_eval, ← L.eq, EqR]

theorem lit_truth (b : Bool) (t : Tm) (e : List ℕ) :
    v (t.eval ground e, none) = b ↔
      Sign b ((Fm.truth t).eval w (e.map g)) := by
  rw [← sign_bool, Fm.eval, ← L.map_eval, ← L.truth, TruthR]

end Link

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Completeness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completeness of the validity test

Feasible tables at every stage yield an ultralimit table. Its quotient of
ground terms gives a countermodel. Existential witness terms are independent
of the stage, and each fixed universal instance eventually occurs.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Tables obeying the congruence laws give models -/

theorem Lawful.exists_link {v : Table} (h : Lawful v) :
    ∃ w g, Link v w g ∧ Surjective g := by
  have H := fun k x y z w => (eval_laws ..).mp (h k x y z w)
  have hrefl := fun x => (H 0 x 0 0 0).1
  have hsym := fun x y => (H 0 x y 0 0).2.1
  have htrans := fun x y z => (H 0 x y z 0).2.2.1
  have hun := fun k x y => (H k x y 0 0).2.2.2.1
  have hbin := fun k x y z w => (H k x y z w).2.2.2.2.1
  have htruth := fun x y => (H 0 x y 0 0).2.2.2.2.2
  let s : Setoid ℕ := ⟨EqR v, hrefl, fun {_ _} => hsym _ _, fun {_ _ _} => htrans _ _ _⟩
  let w : World := {
    D := Quotient s
    con k := Quotient.mk s (ground.con k)
    un k := Quotient.map (ground.un k) (fun _ _ => hun k _ _)
    bin k := Quotient.map₂ (ground.bin k) (fun _ _ p _ _ q => hbin k _ _ _ _ p q)
    truth := Quotient.lift (TruthR v) (fun x y p =>
      propext ⟨htruth _ _ p, htruth _ _ (hsym x y p)⟩)
  }
  refine ⟨w, Quotient.mk s, ?_, Quotient.mk_surjective⟩
  exact {
    con := fun _ => rfl
    un := fun _ _ => rfl
    bin := fun _ _ _ => rfl
    eq := fun _ _ => ⟨fun h => Quotient.sound h, Quotient.exact⟩
    truth := fun _ => .rfl
  }

/-! ## Limit table -/

open Filter
local notation "∞" => hyperfilter ℕ

theorem ev_bound (i : ℕ) : ∀ᶠ n in ∞, i < n :=
  (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop

variable {u : ℕ → Table} {v : Table}

theorem exists_tends (u : ℕ → Table) : ∃ v, Tends u v := by
  have main (i : Atom) : ∃ b, ∀ᶠ n in ∞, u n i = b := by
    have : ∀ᶠ n in ∞, u n i = true ∨ u n i = false :=
      Eventually.of_forall fun n => by cases u n i <;> simp
    rcases Ultrafilter.eventually_or.mp this with p|p <;> exact ⟨_, p⟩
  exact Classical.axiomOfChoice main

theorem Tends.bit (t : Tends u v) {i : Atom} {b : Bool}
    (h : ∀ᶠ n in ∞, u n i = b) :
    v i = b := by
  obtain ⟨_, h₁, h₂⟩ := ((t i).and h).exists
  exact h₁.symm.trans h₂

theorem Tends.pass (t : Tends u v) {p : Test}
    (h : ∀ᶠ n in ∞, p.eval (u n) = true) :
    p.eval v = true := by
  have many (l : List Atom) : ∀ᶠ n in ∞, ∀ i ∈ l, u n i = v i := by
    induction l with
    | nil => simp
    | cons i l ih => simpa using (t i).and ih
  obtain ⟨_, h₁, h₂⟩ := ((many p.support).and h).exists
  exact (p.ext _ _ h₁).symm.trans h₂

theorem Tends.lawful (t : Tends u v)
    (h : ∀ n, (congrTest n).eval (u n) = true) : Lawful v := by
  intro k x y z w
  apply t.pass
  filter_upwards [ev_bound k, ev_bound x, ev_bound y, ev_bound z, ev_bound w]
    with n hk hx hy hz hw
  exact (eval_congrTest ..).mp (h n) k hk x hx y hy z hz w hw

/-! ## Game to truth -/

theorem Tends.truth (t : Tends u v) {w : World} {g : ℕ → w.D}
    (L : Link v w g) (surj : Surjective g)
    (φ : Fm) (b : Bool) (path e : List ℕ)
    (win : ∀ᶠ n in ∞, (game n φ b path e).eval (u n) = true) :
    Sign b (φ.eval w (e.map g)) := by
  induction φ generalizing b path e with
  | eq =>
    rw [← L.lit_eq]
    apply t.bit
    simpa only [game, Test.eval_lit] using win
  | truth =>
    rw [← L.lit_truth]
    apply t.bit
    simpa only [game, Test.eval_lit] using win
  | neg ψ ih =>
    simp only [game] at win
    rw [Fm.eval, sign_neg]
    exact ih _ _ _ win
  | conj ψ χ ih jh =>
    rw [Fm.eval]
    specialize ih b (0 :: path) e
    specialize jh b (1 :: path) e
    cases b
    · simp [game, Ultrafilter.eventually_or] at win
      rw [Sign, not_and_or]
      exact win.imp ih jh
    · simp [game, eventually_and] at win
      exact ⟨ih win.1, jh win.2⟩
  | all ψ ih =>
    rw [Fm.eval]
    cases b
    · simp [game] at win
      rw [Sign, not_forall]
      exact ⟨g (witness path e), ih _ _ _ win⟩
    · simp [game] at win
      rw [Sign]
      intro x
      obtain ⟨i, rfl⟩ := surj x
      refine ih true (0 :: path) (i :: e) ?_
      filter_upwards [win, ev_bound i] with n wn hn
      exact wn i hn

theorem complete {c : Clock} {φ ψ : Fm} {p : ℕ × ℕ}
    (valid : Valid c φ ψ p) :
    ∃ n, check c φ ψ p n = true := by
  by_contra h
  simp [check, eval_goal] at h
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  obtain ⟨v, t⟩ := exists_tends u
  obtain ⟨w, g, L, surj⟩ := (t.lawful fun n => (hu n).1).exists_link
  have hφ := t.truth L surj φ true [0] [] (Eventually.of_forall fun n => (hu n).2.1)
  have hψ := t.truth L surj ψ false [1] [c.num ground p.1, c.num ground p.2]
    (Eventually.of_forall fun n => (hu n).2.2)
  simp only [List.map_cons, List.map_nil, L.map_num, Sign] at hψ
  exact hψ (valid w hφ)

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Soundness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of the validity test

Interpreting the witness terms in a countermodel gives a feasible table at
every stage.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Extending an interpretation to ground terms -/

theorem pack_inj : Injective pack := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp
  | cons x l ih =>
    intro m; cases m with
    | nil => simp
    | cons y m =>
      intro h
      obtain ⟨rfl, p⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      rw [ih p]

theorem term_inj : Injective (uncurry term) := by
  rintro ⟨k, l⟩ ⟨s, m⟩ h
  obtain ⟨hk, hl⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
  exact Prod.ext (pack_inj hk) (pack_inj hl)

theorem mem_lt_pack {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    x < pack l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le (Nat.left_le_pair ..)
    · exact Nat.lt_succ_of_le ((ih h).le.trans (Nat.right_le_pair ..))

theorem realizable {D : Type} (f : List ℕ → List D → D) :
    ∃ g : ℕ → D, ∀ key args, g (term key args) = f key (args.map g) := by
  let decode := invFun (uncurry term)
  let step (n : ℕ) (prev : ∀ m, m < n → D) : D :=
    f (decode n).1 ((decode n).2.map (fun m => if h : m < n then prev m h else f [] []))
  have wf : WellFounded (fun x y : ℕ => x < y) := Nat.lt_wfRel.wf
  let g : ℕ → D := wf.fix step
  refine ⟨g, fun k l => ?_⟩
  have hu : decode (term k l) = (k, l) := leftInverse_invFun term_inj (k, l)
  calc
    g (term k l) = step (term k l) (fun m _ => g m) := wf.fix_eq step _
    _ = _ := by
      unfold step
      rw [hu]
      refine congrArg (f k) (List.map_congr_left fun m hm => ?_)
      have hm' : m < term k l :=
        Nat.lt_succ_of_le ((mem_lt_pack hm).le.trans (Nat.right_le_pair ..))
      rw [dite_eq_left hm']

/-! ## Witness interpretations -/

theorem refuter_spec {w : World} {φ : Fm} {e : List w.D}
    (h : ¬ (Fm.all φ).eval w e) :
    ¬ φ.eval w (refuter w φ e :: e) := by
  rw [Fm.eval, not_forall] at h
  rw [refuter, dite_eq_left h]
  exact h.choose_spec

theorem exists_link (root : Fm) (w : World) :
    ∃ v g, Link v w g ∧ Witnesses root w g := by
  obtain ⟨g, hg⟩ := realizable (interp w root)
  refine ⟨tableOf w g, g, ?_, ?_⟩
  · exact {
      con := fun k => hg [0, k] []
      un := fun k x => hg [1, k] [x]
      bin := fun k x y => hg [2, k] [x, y]
      eq := by simp [EqR, tableOf]
      truth := by simp [TruthR, tableOf]
    }
  · intro path e φ h
    rw [witness, hg, interp, h]
    rfl

/-! ## Winning the game in a linking table -/

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)

include L in
theorem congrTest_win (n : ℕ) :
    (congrTest n).eval v = true := by
  rw [eval_congrTest]
  intro k _ x _ y _ z _ u _
  rw [eval_laws]
  simp only [L.eq, L.truth, L.un, L.bin]
  exact ⟨trivial, Eq.symm, Eq.trans, congrArg _, congrArg₂ _, fun h hx => h ▸ hx⟩

include L in
theorem game_win {root : Fm} (W : Witnesses root w g)
    (n : ℕ) (φ : Fm) (b : Bool) (path e : List ℕ)
    (slotEq : slot root path = φ)
    (h : Sign b (φ.eval w (e.map g))) :
    (game n φ b path e).eval v = true := by
  induction φ generalizing b path e with
  | eq =>
    rwa [game, Test.eval_lit, L.lit_eq]
  | truth =>
    rwa [game, Test.eval_lit, L.lit_truth]
  | neg ψ ih =>
    rw [Fm.eval, sign_neg] at h
    rw [game]
    exact ih _ _ _ (by rw [slot, slotEq]; rfl) h
  | conj ψ χ ih jh =>
    specialize ih b (0 :: path) e (by rw [slot, slotEq]; rfl)
    specialize jh b (1 :: path) e (by rw [slot, slotEq]; rfl)
    rw [Fm.eval] at h
    cases b
    · rw [Sign, not_and_or] at h
      rw [game, ite_eq_right Bool.false_ne_true, Test.eval_or]
      exact h.imp ih jh
    · rw [game, ite_eq_left rfl, Test.eval_and]
      exact ⟨ih h.1, jh h.2⟩
  | all ψ ih =>
    have s : slot root (0 :: path) = ψ := by rw [slot, slotEq]; rfl
    cases b
    · rw [game, ite_eq_right Bool.false_ne_true]
      apply ih _ _ _ s
      rw [List.map_cons, W slotEq]
      exact refuter_spec h
    · rw [game, ite_eq_left rfl, Test.eval_meet]
      rw [Sign, Fm.eval] at h
      intro i _
      exact ih _ _ _ s (h (g i))

theorem sound {c : Clock} {φ ψ : Fm} {p : ℕ × ℕ} {n : ℕ}
    (h : check c φ ψ p n = true) :
    Valid c φ ψ p := by
  intro w' hφ
  by_contra hψ
  have win : (goal c φ ψ p n).feasible = true := by
    obtain ⟨v, g, L, W⟩ := exists_link (.conj φ ψ) w'
    rw [Test.feasible_iff]
    refine ⟨v, (eval_goal ..).mpr ⟨congrTest_win L n, ?_, ?_⟩⟩
    · exact game_win L W _ _ _ _ _ rfl hφ
    · refine game_win L W n ψ false [1] _ rfl ?_
      simp only [List.map_cons, List.map_nil, L.map_num]
      exact hψ
  simp [check, win] at h

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.Transcendence_Effective_StandardCode
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge to Mathlib partial recursive functions

For a task with concrete I/O types (naturals, integers, lists, products, ...):
use `can_iff_computable` to pass between `Eff` algorithms and computable
functions achieving the task. See also `can_iff_partrec` (promised domain),
`eff_iff_computable`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Encodable

universe u v

namespace StandardCode


variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]
  [ERep α] [ERep β] [StandardCode α] [StandardCode β]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance stdNat : StandardCode ℕ where
  eff_encode := by exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode Nat (@Primcodable.toEncodable Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode Nat (@Primcodable.toEncodable Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)))) fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Nat (@Primcodable.toEncodable Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)) x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Nat (@Primcodable.toEncodable Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)) x)) (@id (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Nat (@Primcodable.toEncodable Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)) x))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) algorithm))))))
  can_enum := by first
                   | exact
                       (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.can_enum_nat) (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.can_enum_nat) (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.enumerate Nat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.can_enum_nat OAI.NumberTheory.Transcendence.Effective.envNil))))
                   | exact
                       (NESTED_SKIPPED)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance stdProd : StandardCode (α × β) where
  eff_encode := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (a : Prod α β) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) fun (x : Prod α β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun
    (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun
    (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))))
    (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (a : Prod α β) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) fun (x : Prod α β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)))) fun (x : Prod α β) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4))
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE
    (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)) (@id (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode (Prod α β) (@Primcodable.toEncodable (Prod α β) (@Primcodable.prod α β ec_h0 ec_h1)) x)))
    (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x)) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) (@Prod.snd α β x)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat)
    (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) (@Prod.snd α β x))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat
    (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x)) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) (@Prod.snd α β x)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (Nat.pair (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x)))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (b : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Nat.pair) OAI.NumberTheory.Transcendence.Effective.eff_nat_pair (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α ec_h2 (@Prod.fst α β x)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode α (@Primcodable.toEncodable α ec_h0) (@Prod.fst α β x))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) ec_h2 fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode α (@Primcodable.toEncodable α ec_h0))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode α ec_h0 ec_h2 ec_h4) (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Prod.fst α β x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x) (@OAI.NumberTheory.Transcendence.Effective.getE α ec_h2 (@Prod.fst α β x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun
    (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) α β ec_h2 ec_h3 x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x) algorithm))) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) (@Prod.snd α β x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE β ec_h3 (@Prod.snd α β x)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode β (@Primcodable.toEncodable β ec_h1) (@Prod.snd α β x))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (β → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ Nat) ec_h3 fun (x : β) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode β (@Primcodable.toEncodable β ec_h1))) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.eff_encode β ec_h1 ec_h3 ec_h5) (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Prod.snd α β x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv
    (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x) (@OAI.NumberTheory.Transcendence.Effective.getE β ec_h3 (@Prod.snd α β x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun
    [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) α β ec_h2 ec_h3 x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3) x) algorithm)))))))))
  can_enum := by first
                   | exact
                       (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1)))) OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum α ec_h0 ec_h2 ec_h4))) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum β ec_h1 ec_h3 ec_h5))) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1)))) OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum α ec_h0 ec_h2 ec_h4))) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum β ec_h1 ec_h3 ec_h5))) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1)))) OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum α ec_h0 ec_h2 ec_h4))) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum β ec_h1 ec_h3 ec_h5)) (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1)))) OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum α ec_h0 ec_h2 ec_h4)) (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β ec_h2 ec_h3))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1)))) OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844 OAI.NumberTheory.Transcendence.Effective.envNil α β ec_h2 ec_h3) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.enumerate α ec_h2) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum α ec_h0 ec_h2 ec_h4) OAI.NumberTheory.Transcendence.Effective.envNil)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.enumerate β ec_h3) (@OAI.NumberTheory.Transcendence.Effective.StandardCode.can_enum β ec_h1 ec_h3 ec_h5) OAI.NumberTheory.Transcendence.Effective.envNil)))))
                   | exact
                       (NESTED_SKIPPED)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance stdBool : StandardCode Bool where
  eff_encode := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (a : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (a : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool))) fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x)) (@OAI.NumberTheory.Transcendence.Effective.Tactic.viaVal (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here) Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x) (Bool.toNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Bool.toNat x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (Bool.toNat x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (b : Bool) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Bool.toNat) OAI.NumberTheory.Transcendence.Effective.eff_bool_toNat (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x) algorithm))) (@Bool.casesOn (fun (t : Bool) ↦ @Eq Bool x t → @Eq Nat (Bool.toNat x) (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x)) x (fun (h : @Eq Bool x Bool.false) ↦ @Eq.ndrec Bool Bool.false (fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x) → @Eq Nat (Bool.toNat x) (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x)) (fun (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.false)) ↦ @Eq.refl Nat (Bool.toNat Bool.false)) x (@Eq.symm Bool x Bool.false h) algorithm) (fun (h : @Eq Bool x Bool.true) ↦ @Eq.ndrec Bool Bool.true (fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool x) → @Eq Nat (Bool.toNat x) (@Encodable.encode Bool (@Primcodable.toEncodable Bool Primcodable.bool) x)) (fun (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool Bool.true)) ↦ @Eq.refl Nat (Bool.toNat Bool.true)) x (@Eq.symm Bool x Bool.true h) algorithm) (@Eq.refl Bool x))))))
  can_enum := by first
                   | exact
                       (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_of_list) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.Transcendence.Effective.can_listAll_bool)) (@OAI.NumberTheory.Transcendence.Effective.enumerate Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_of_list) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.Transcendence.Effective.can_listAll_bool)) (@OAI.NumberTheory.Transcendence.Effective.enumerate Bool OAI.NumberTheory.Transcendence.Effective.repBool) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv OAI.NumberTheory.Transcendence.Effective.envNil (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_of_list) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.Transcendence.Effective.can_listAll_bool) (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@OAI.NumberTheory.Transcendence.Effective.enumerate Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst)) OAI.NumberTheory.Transcendence.Effective.can_enum_of_list OAI.NumberTheory.Transcendence.Effective.envNil Bool OAI.NumberTheory.Transcendence.Effective.repBool) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.listAll Bool OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.Transcendence.Effective.can_listAll_bool OAI.NumberTheory.Transcendence.Effective.envNil)))))
                   | exact
                       (NESTED_SKIPPED)

end StandardCode

open StandardCode

universe w

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

theorem exists_check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) :
    (∃ n, check c φ ψ p n = true) ↔ Valid c φ ψ p :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem computable_check (c : Clock) (φ ψ : Fm) : Computable₂ (check c φ ψ) := by
  exact (@Iff.mp (@OAI.NumberTheory.Transcendence.Effective.Eff (Prod (Prod Nat Nat) Nat → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod (Prod Nat Nat) Nat) (fun (a : Prod (Prod Nat Nat) Nat) ↦ Bool) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) fun (p : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ (@Prod.fst (Prod Nat Nat) Nat p) (@Prod.snd (Prod Nat Nat) Nat p)) (@Computable (Prod (Prod Nat Nat) Nat) Bool (@Primcodable.prod (Prod Nat Nat) Nat (@Primcodable.prod Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat)) Primcodable.bool fun (p : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ (@Prod.fst (Prod Nat Nat) Nat p) (@Prod.snd (Prod Nat Nat) Nat p)) (@OAI.NumberTheory.Transcendence.Effective.eff_iff_computable_s844 (Prod (Prod Nat Nat) Nat) Bool (@Primcodable.prod (Prod Nat Nat) Nat (@Primcodable.prod Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat)) Primcodable.bool
    (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repBool (@OAI.NumberTheory.Transcendence.Effective.StandardCode.stdProd (Prod Nat Nat) Nat (@Primcodable.prod Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat (@OAI.NumberTheory.Transcendence.Effective.StandardCode.stdProd Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat) OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.StandardCode.stdNat OAI.NumberTheory.Transcendence.Effective.StandardCode.stdNat) OAI.NumberTheory.Transcendence.Effective.StandardCode.stdNat) OAI.NumberTheory.Transcendence.Effective.StandardCode.stdBool fun (p : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ (@Prod.fst (Prod Nat Nat) Nat p) (@Prod.snd (Prod Nat Nat) Nat p)) ((by (try delta OAI.NumberTheory.Transcendence.Effective.Eff OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check); exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil
    (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) OAI.NumberTheory.Transcendence.Effective.eff_bool_not) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod (Prod Nat Nat) Nat) (fun (a : Prod (Prod Nat Nat) Nat) ↦ Bool) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) fun
    (p : Prod (Prod Nat Nat) Nat) ↦ Bool.not (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat p) (@Prod.snd (Prod Nat Nat) Nat p)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) OAI.NumberTheory.Transcendence.Effective.eff_bool_not) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun
    [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (Prod (Prod Nat Nat) Nat) (fun (a : Prod (Prod Nat Nat) Nat) ↦ Bool) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) fun (p : Prod (Prod Nat Nat) Nat) ↦ Bool.not (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat p) (@Prod.snd (Prod Nat Nat) Nat p)))) fun (x : Prod (Prod Nat Nat) Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) OAI.NumberTheory.Transcendence.Effective.eff_bool_not) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test
    (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (Bool.not (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x))))) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x)) ↦ OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv
    (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) OAI.NumberTheory.Transcendence.Effective.eff_bool_not) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x)))) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (Bool.not (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ
    (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x))))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Bool → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun Bool (fun (x : Bool) ↦ Bool) OAI.NumberTheory.Transcendence.Effective.repBool fun (x : Bool) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) Bool.not) OAI.NumberTheory.Transcendence.Effective.eff_bool_not (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x)))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun
    [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
    (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x))) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x)))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → Bool) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ Bool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.repBool) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.feasible) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.snd (Prod Nat Nat) Nat x)) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
    (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x) (@Prod.snd (Prod Nat Nat) Nat x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) (@Prod.fst (Prod Nat Nat) Nat x)) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ (@Prod.fst (Prod Nat Nat) Nat x))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat → Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test)
    (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod Nat Nat) (fun (p : Prod Nat Nat) ↦ Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : Prod Nat Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal c φ ψ)) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844 c φ ψ) (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@Prod.fst (Prod Nat Nat) Nat x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    (Prod α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) (@Prod.fst (Prod Nat Nat) Nat x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → α)
    (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst) (@Prod.fst α β)) OAI.NumberTheory.Transcendence.Effective.can_fst_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x) algorithm)) (@Prod.snd (Prod Nat Nat) Nat x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.snd (Prod Nat Nat) Nat x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) OAI.NumberTheory.Transcendence.Effective.can_snd_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod (Prod Nat Nat) Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd (Prod Nat Nat) Nat (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) OAI.NumberTheory.Transcendence.Effective.repNat) x) algorithm)))))))))

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.Ultraproduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Countable saturation over a nonprincipal ultrafilter

For a sequence of domains, countably many predicates on the individual domains
have a simultaneous witness modulo the ultrafilter if every finite initial
segment has one. The length of the segment realized at index `i` can be chosen
to grow without bound along the ultrafilter.
-/

section

open Filter

namespace OAI.ModelTheory.Ultraproduct

lemma sequenceFilter_le_atTop : sequenceFilter ≤ atTop := Ultrafilter.of_le _

lemma holds_not {p : ℕ → Prop} : Holds (fun i => ¬ p i) ↔ ¬ Holds p :=
  Ultrafilter.eventually_not

lemma holds_and {p q : ℕ → Prop} : Holds (fun i => p i ∧ q i) ↔ Holds p ∧ Holds q :=
  eventually_and

variable {α : ℕ → Type*}

lemma holds_forall [∀ i, Nonempty (α i)] {p : (i : ℕ) → α i → Prop} :
    Holds (fun i => ∀ a, p i a) ↔ ∀ x : (i : ℕ) → α i, Holds (fun i => p i (x i)) := by
  constructor
  · exact fun h x => Eventually.mono h (fun i hi => hi (x i))
  · intro h
    let x i := Classical.epsilon (fun a => ¬ p i a)
    refine Eventually.mono (h x) (fun i hi a => ?_)
    by_contra ha
    exact Classical.epsilon_spec (p := fun b => ¬ p i b) ⟨a, ha⟩ hi

/-- Diagonalize the witnesses for the finite initial segments. -/
theorem saturate (p : ℕ → (i : ℕ) → α i → Prop)
    (h : ∀ m, ∃ x : (i : ℕ) → α i, ∀ n ≤ m, Holds (fun i => p n i (x i))) :
    ∃ x : (i : ℕ) → α i, ∀ n, Holds (fun i => p n i (x i)) := by
  classical
  choose x hx using h
  let good (i m : ℕ) := ∀ n : Fin (m + 1), p n i (x m i)
  have hg (m : ℕ) : ∀ᶠ i in sequenceFilter, good i m :=
    eventually_all.mpr (fun n => hx m n (Nat.lt_succ_iff.mp n.isLt))
  let k i := Nat.findGreatest (good i) i
  refine ⟨fun i => x (k i) i, fun n => ?_⟩
  filter_upwards [hg n, (eventually_ge_atTop n).filter_mono sequenceFilter_le_atTop] with i hgood hni
  have hk : good i (k i) := Nat.findGreatest_spec hni hgood
  exact hk ⟨n, Nat.lt_succ_of_le (Nat.le_findGreatest hni hgood)⟩

end OAI.ModelTheory.Ultraproduct
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SaturatedCompactness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instModTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instPowTyNatOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness with countable saturation

We prove Łoś's theorem for the one-sorted search language and use countable
saturation of the ultraproduct for its many-sorted reduct.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter
open OAI.ModelTheory.Ultraproduct (sequenceFilter Holds)

universe u

namespace Ultra

variable (v : ℕ → World)

theorem term (t : Tm) (e : List (Seq v)) :
    t.eval (prod v) (e.map (inj v)) =
      inj v (fun i => t.eval (v i) (e.map (· i))) := by
  induction t with
  | var j =>
    simp only [Tm.eval, List.getElem?_map]
    erw [List.getElem?_map]
    cases e[j]? <;> rfl
  | con => rfl
  | un k t ih => rw [Tm.eval, ih]; rfl
  | bin k t s iht ihs => rw [Tm.eval, iht, ihs]; rfl

local instance dom_ne (w : World) : Nonempty w.D := ⟨w.con 0⟩

theorem formula (φ : Fm) (e : List (Seq v)) :
    φ.eval (prod v) (e.map (inj v)) ↔ Holds (fun i => φ.eval (v i) (e.map (· i))) := by
  induction φ generalizing e with
  | eq => rw [Fm.eval, term, term]; exact Quotient.eq
  | neg ψ ih => simp only [Fm.eval, ih, OAI.ModelTheory.Ultraproduct.holds_not]
  | conj ψ χ ihψ ihχ => simp only [Fm.eval, ihψ, ihχ, OAI.ModelTheory.Ultraproduct.holds_and]
  | truth => rw [Fm.eval, term]; rfl
  | all ψ ih =>
    simp only [Fm.eval, OAI.ModelTheory.Ultraproduct.holds_forall]
    refine Iff.trans Quotient.forall (forall_congr' ?_)
    intro x
    exact ih (x :: e)

theorem num (c : Clock) (n : ℕ) :
    c.num (prod v) n = inj v (fun i => c.num (v i) n) := by
  induction n with
  | zero => exact term v c.z []
  | succ n ih =>
    rw [Clock.num, ih]
    exact term v c.tick [fun i => c.num (v i) n]

variable (C : Type u)

theorem surj (A : Fam C) : Function.Surjective (push v C A) := by
  rintro ⟨_, y, rfl⟩
  induction y using Quotient.inductionOn
  exact ⟨_, rfl⟩

theorem sat : (reduct C (prod v)).Saturated := by
  constructor
  intro A q fin
  let r (n) := (surj v C _ (q n)).choose
  let p (n) (i) (x) := test C A (v i) (r n i) x
  have h (n) (x : Seq v) :
      (q n (push v C A x)) ↔ Holds (fun i => p n i (x i)) := by
    conv => lhs; rw [← (surj v C _ (q n)).choose_spec]
    rfl
  have g (m : ℕ) : ∃ x : Seq v, ∀ n ≤ m, Holds (fun i => p n i (x i)) := by
    obtain ⟨a, ha⟩ := fin (m+1)
    obtain ⟨x, rfl⟩ := surj v C A a
    exact ⟨x, fun n hn => (h n x).mp (ha n (Nat.lt_succ_of_le hn))⟩
  obtain ⟨x, hx⟩ := OAI.ModelTheory.Ultraproduct.saturate p g
  exact ⟨push v C A x, fun n => (h n x).mpr (hx n)⟩

end Ultra
open Ultra

/-- An ultraproduct giving weak compactness for theories and query failures. -/
theorem compact (C : Type u) (s : ℕ → World) :
    ∃ w : World, (reduct C w).Saturated ∧
      (∀ φ : Fm, (∀ᶠ i in atTop, φ.eval (s i) []) → φ.eval w []) ∧
      (∀ (c : Clock) (ψ : Fm) (n m : ℕ),
        (∀ᶠ i in atTop, ¬ψ.eval (s i) [c.num (s i) n, c.num (s i) m]) →
          ¬ψ.eval w [c.num w n, c.num w m]) := by
  refine ⟨prod s, sat s C, fun φ h => ?_, fun c ψ n m h => ?_⟩
  · exact (formula s φ []).mpr (h.filter_mono OAI.ModelTheory.Ultraproduct.sequenceFilter_le_atTop)
  · rw [num, num]
    let e := [fun i => c.num (s i) n, fun i => c.num (s i) m]
    exact (formula s (.neg ψ) e).mpr (h.filter_mono OAI.ModelTheory.Ultraproduct.sequenceFilter_le_atTop)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SearchConfiguration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-order theory and query for a search request

`Request.cfg` combines the theory recorded in the event with a query excluding
failure of the proposed output. Its parameters represent the input and output
codes as numerals.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

variable {P : I → Prop} {Bad : C → I → O → Prop}

variable {k : Label C → Label C} {M : ManySortedModel C} {w : World}

namespace Configure

theorem clock_spec (g : Worldward k M w) (h : trail k = trail id) (n : ℕ) :
    g.enc .nat (M.raw n) = w.un (Fam.nat (C := C)).key ((clock C).num w n) := by
  obtain ⟨h₁, h₂⟩ := Trace.pair.inj h
  induction n with
  | zero =>
    rw [Clock.num]
    exact (z C).correct g h₁ (.nil _)
  | succ n ih =>
    rw [Clock.num]
    exact (tick C).correct g h₂ ((Match.nil _).cons ih)

theorem query_spec (g : Worldward k M w) (hc : trail k = trail id)
    (hq : (query Bad).trail k = (query Bad).trail id) (i : I) (o : O) :
    (¬M.test Bad i o) ↔ (query Bad).raw.eval w
      [(clock C).num w (encode i), (clock C).num w (encode o)] := by
  rw [test, quote_eq, quote_eq]
  exact (query Bad).correct g hq
    (((Match.nil _).cons (clock_spec g hc _)).cons (clock_spec g hc _))

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SearchCorrectness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partial recursiveness, termination and soundness of search

If no answer were certifiable for a promised input, compactness would give a
saturated model in which every candidate in the directed family fails.
Soundness follows by realizing the standard models using the dictionary.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter Encodable

universe u

variable {I O : Type} [Primcodable I] [Primcodable O]

namespace Config
variable (cfg : Config)

theorem solve_partrec : Partrec (cfg.solve : I →. O) := by
  apply Partrec.rfindOpt
  apply Computable.bind_decode_iff.mpr
  exact (Computable.cond
    ((computable_check ..).comp
      (.pair (.comp .encode .fst) (.comp .encode (.comp .fst .snd)))
      (.comp .snd .snd))
    (.comp .option_some (.comp .fst .snd))
    (.const none)).to₂

theorem halts_of_certified (i : I) (o : O) (h : cfg.Certified i o) :
    (cfg.solve (O := O) i).Dom := by
  obtain ⟨n, hn⟩ := (exists_check ..).mpr h
  refine Nat.rfindOpt_dom.mpr ⟨encode (o, n), o, ?_⟩
  simp [step, encodek, hn]

theorem certified_of_mem (i : I) (o : O) (h : o ∈ cfg.solve i) :
    cfg.Certified i o := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  obtain ⟨⟨o', m⟩, _, hm⟩ := Option.mem_bind_iff.mp hn
  cases he : check cfg.clock cfg.theory cfg.query (encode i, encode o') m with
  | false => simp [he] at hm
  | true =>
    simp [he] at hm
    subst o'
    exact (exists_check ..).mp ⟨m, he⟩

end Config

namespace Request

variable {C : Type u} [Nonempty I] [Nonempty O] [Named I] [Named O]
  {P : I → Prop} {Bad : C → I → O → Prop}
  (r : Request P Bad)

theorem bad_iff (w : World) (i : I) (o : O) :
    (reduct C w).test Bad i o ↔
      ¬r.cfg.query.eval w [r.cfg.clock.num w (encode i), r.cfg.clock.num w (encode o)] :=
  not_not.symm.trans (not_congr (Configure.query_spec (worldwardRefl C w) rfl rfl i o))

theorem some_certified (i : I) (hi : P i) : ∃ o : O, r.cfg.Certified i o := by
  classical
  obtain ⟨E, hc, hd⟩ := r.ready i hi
  refine not_forall_not.mp fun hn => ?_
  let S := {w // (reduct C w).Saturated ∧ r.cfg.theory.eval w []}
  let bad (o : O) : Set S := {w | (reduct C w.val).test Bad i o}

  -- Each test has a countermodel. We can make it saturated.
  have hb (o : O) : (bad o).Nonempty := by
    obtain ⟨w, hw⟩ := not_forall.mp (hn o)
    obtain ⟨hw, ht⟩ := Classical.not_imp.mp hw
    obtain ⟨v, hs, h, hq⟩ := compact C fun _ => w
    refine ⟨⟨v, hs, h _ (.of_forall fun _ => hw)⟩, ?_⟩
    exact (r.bad_iff v i o).mpr (hq _ _ _ _ (.of_forall fun _ => ht))

  -- A proper countably generated filter requiring all the candidate tests bad.
  have : Nonempty S := ⟨(hb (Classical.arbitrary O)).choose⟩
  have hu (w : S) : r.U (reduct C w.val) := r.evt.good _ w.property.1 w.property.2
  let F := ⨅ a : E, principal (bad a.val)
  have : F.NeBot := by
    refine iInf_neBot_of_directed ?_ fun _ => principal_neBot_iff.mpr (hb _)
    intro a b
    obtain ⟨t, ht, h⟩ := hd a a.property b b.property
    exact ⟨⟨t, ht⟩,
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).1),
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).2)⟩

  -- Converging sequence; pass to the "limit model".
  obtain ⟨s, hs⟩ := exists_seq_tendsto F
  obtain ⟨v, hsat, h, hq⟩ := compact C fun n => (s n).val
  have hφ := h _ (.of_forall fun n => (s n).property.2)
  apply hc _ (r.evt.good v hsat hφ)
  intro o ho
  have freq : ∀ᶠ w in F, w ∈ bad o :=
    le_principal_iff.mp (show F ≤ principal (bad o) from iInf_le _ (⟨o, ho⟩ : E))
  exact (r.bad_iff v i o).mpr (hq _ _ _ _ ((hs.eventually freq).mono
    (fun n => (r.bad_iff (s n).val i o).mp)))

theorem halts (i : I) (hi : P i) : (r.cfg.solve (O := O) i).Dom := by
  obtain ⟨o, ho⟩ := r.some_certified i hi
  exact r.cfg.halts_of_certified i o ho

theorem sound (check : Traceable r.trail) (i : I) (o : O)
    (h : o ∈ r.cfg.solve i) (c : C) : ¬Bad c i o := by
  obtain ⟨dict, hd⟩ := check
  obtain ⟨he, hd⟩ := Trace.pair.inj hd
  obtain ⟨hc, hq⟩ := Trace.pair.inj hd
  obtain ⟨w, ⟨g⟩⟩ := worldward_std dict c
  have cert := r.cfg.certified_of_mem i o h
  have t := (Configure.query_spec g hc hq i o).mpr
    (cert w (r.evt.valid _ he c w g))
  rw [test, quote_std, quote_std] at t
  exact t

end Request
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective truncated Vojta inequality in bounded degree

The searches `solve` and `prescribe` use a single finite configuration.
`algorithms_correct` proves partial recursiveness and termination with the
specified output on every promised input. The last three theorems package
these witnesses and the geometric foundations of Theorem A.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel

-- Large instance trees for our nested data (query, answer).
set_option synthInstance.maxSize 1000

/-! ## Algorithms -/

/-! ## Verification -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem config_eq : config = req.cfg := by exact (@Eq.refl OAI.NumberTheory.EffectiveVojta.ManySortedModel.Config OAI.NumberTheory.EffectiveVojta.config)

private theorem ec91817_1777_1_784 :
    @Eq.{2} (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec91817_1777_1_735 (@Function.comp.{2, 1, 2} (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) Nat (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec91817_1777_1_783 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.key.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))) (ec91817_1777_1_735 (@id.{2} (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Traceable.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_735 :=
  @OAI.NumberTheory.EffectiveVojta.Extraction.useDictionary.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec91817_1777_1_735 ec91817_1777_1_783

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem dictionary : Traceable req.trail := by exact (ec91817_1777_1_784 (@Eq.refl (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec91817_1777_1_735 (@id (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label OAI.NumberTheory.EffectiveVojta.Algorithm.World)))))

/-- Partial recursiveness, termination and correctness under the promises.
See `SolverSpecification`. -/
theorem algorithms_correct : SolverSpecification solve prescribe := by
  unfold solve prescribe
  rw [config_eq]
  apply Algorithm.verified_of_sound req.cfg.step req.cfg.solve_partrec
  intro q hq
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp (req.halts q hq)
  exact ⟨a, ha, req.sound dictionary q a ha⟩

/-! ## Results -/

/-- Uniform solver returning the equation of the exception
for any prescribed integer constant, for positive dimension. -/
theorem prescribed_correct_s844_oai : PrescribedConstantSolver := algorithms_correct.theorems.2

end OAI.NumberTheory.EffectiveVojta
end
end

theorem solution : type_of% @OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844_oai := @OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844_oai
