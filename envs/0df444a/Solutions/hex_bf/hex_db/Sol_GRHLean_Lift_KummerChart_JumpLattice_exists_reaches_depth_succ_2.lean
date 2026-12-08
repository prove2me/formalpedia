-- Prove2me | solution 2 for GRHLean.Lift.KummerChart.JumpLattice.exists_reaches_depth_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T07:46:31.726982+00:00
-- url     : https://prove2.me/submissions/c5f60c75-7c5e-4e8e-aa40-6868984c4ef4

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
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
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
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
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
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
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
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
import Mathlib.GroupTheory.MonoidLocalization.Finite
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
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
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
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
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Defs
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
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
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
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom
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
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Flat.Basic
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
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfection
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
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Nontrivial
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
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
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
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_9b.hex_57.Def_GRHLeanT350
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377
import Theorems.hex_0b.hex_9d.Thm_GRHLean_Lift_KummerChart_JumpLattice_zTauUnit_smul
import Theorems.hex_ff.hex_01.Thm_GRHLean_Lift_KummerChart_JumpLattice_form_gal_smul
import Theorems.hex_ed.hex_6e.Thm_GRHLean_Lift_KummerChart_phi_pow_smul_z
import Theorems.hex_d4.hex_05.Thm_GRHLean_Lift_KummerChart_not_frobE_dvd_p

-- Compact edition of the Lean proof of GRH for Dirichlet L-functions (lsernau/grh-lean @72fead1, grh-compact;
-- Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), as ported to Prove2Me by @dbenbenn.
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE
-- Readable route: the original proof with its hidden local lemmas replaced by imports of their own nodes.

section
-- module Solutions.GRHLean.Lib.PadicHodge.WachKisin.KummerChart
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHLean.Lift.KummerChart.JumpLattice.instModulePadicIntSubmoduleElemSubtypeAinfMemSubalgebraWittFqFSAmbientKisinLoc _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHLean.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHLean.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFreePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivialLocProdS _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHLean.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.PairingSide.wittFst_inclKer _root_.GRHLean.Lift.KummerChart.coord₀_one _root_.GRHLean.Lift.phiInvToBdR_eq_zero_iff _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coefEnd_tmul _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.expU_zero _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Regularity of B_max: invariant fractions lie in W[1/p], via a Kummer chart. Kisin's ring
W[[z]] in A_inf, primes φ^a E, Galois congruences, different bound. -/

noncomputable section

attribute [-simp] isUnit_map_iff map_smul

namespace Lift.KummerChart

open _root_.Polynomial _root_.GRHLean.Lift.FrobGroup _root_.ValuationRing _root_.NeZero
variable {p} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

variable {a} {b : ℕ} (g : k.galMonoid)

attribute [local simp] Chart.theta_z_ne_zero ne frobE_dvd_iff zTau coeff_derivative

/-- For a Kummer chart there is a polynomial P over Λ with E dividing P(z) in S and θ(P'(z))
dividing p^d in the integers of C_p, where d = 0 if e = 1 and d = v_p(e) + 1 otherwise. -/
lemma exists_derivative_dvd_p_pow : ∃ P : (WittFq k.f)[X], k.E ∣ aeval k.z P ∧
  theta (aeval k.z P.derivative).1 ∣ p ^ differentExp := by
  choose r h u using k.weierstrass_division 0 (one_mul _)
  obtain ⟨⟨R, D⟩, _, -⟩ :=
    k.weierstrass_division 0 rfl (k.z ^ k.e); simp [degreeLT, differentExp] at D ⊢
  use X ^ k.e - R, by simpa
  split; simp [*, (by aesop : R.derivative = 0)]
  refine (dvd_total ..).resolve_right fun e ↦ ?_
  choose x H using k.coord₀_coe _ ▸ k.exists_frobE_dvd_sub_of_dvd 0 _ (p ^ _) _ (by simpa)
  have t := u _ (p ^ _ • _) (by simpa [mul_sub] using (h x).mul_left _) ▸ u _ ⟨_, by
    simp [degreeLT]; grind⟩ (dvd_sub_comm.1 H)
  simpa [by simpa [Padic.norm_eq_zpow_neg_valuation] using PadicComplex.norm_extends' p k.e, D,
    OC.dvd_iff_norm_le, norm_p_eq_inv, NeZero.one_le, inv_le_inv₀, pos, pow_le_pow_iff_right₀,
    Fact.out] using
    (theta.comp (algebraMap ..)).map_dvd ⟨_, congr($(t).1.coeff k.e.pred).trans (nsmul_eq_mul ..)⟩

lemma smul_phi_pow_comm {X} [MulAction (FrobGroup Γ) X] (x : X) : g • φ ^ a • x = φ ^ a • g • x :=
  by erw [smul_smul, smul_smul, Commute.pow_right (.prod (.all ..) (.one_right _))]

lemma zTau_dvd_phi_pow_smul a : k.zTau ∣ φ ^ a • k.zTau := by simp [k.z_eq_teichmuller,
  phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one]

/-- For a Kummer chart and a ≥ 0, the element δ = zτ of A_inf is prime to φ^a(E), that is, not
divisible by it. -/
lemma not_frobE_dvd_zTau a : ¬↑(k.frobE a) ∣ k.zTau :=
  (·.trans (zTau_dvd_phi_pow_smul a)).mt (by simp)

/-- For a Kummer chart, g in its group Γ' and s ∈ S, the element zτE divides gs − s in A_inf. -/
lemma zTau_mul_E_dvd_smul_sub (s : k.S) : zTau * k.E ∣ g • s - s := let ⟨_, g, rfl⟩ := g
  by obtain ⟨⟨h, hg⟩, _⟩ := fixes g, k.theta_z_ne_zero
     grw [zTau, mul_rotate, mul_assoc,
       k.associated_E_mul_tau_mu.dvd]; apply k.dvd_smul_sub_of_fixesLambda _ h
     erw [← theta_smul, k.z_eq_teichmuller, smul_teichmuller] at *
     cases untilt_dvd_iff.1 (by simpa using hg.symm.dvd)
     simp_all [mu_dvd_of_theta_frobEnd, mul_dvd_mul, ← mul_sub_one]
end Lift.KummerChart
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.WachKisin.DeRhamValues
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHLean.Lift.KummerChart.JumpLattice.instModulePadicIntSubmoduleElemSubtypeAinfMemSubalgebraWittFqFSAmbientKisinLoc _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFreePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFintypeTwistGL _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHLean.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.PairingSide.wittFst_inclKer _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coefEnd_tmul _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Value fields in B_dR, filtration lemmas, S-linear retractions preserve B_dR^+
relations. -/

open _root_.Algebra _root_.GRHLean.Finset _root_.Finset _root_.Submodule _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHLean.Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p]

variable [k : Lift.KummerChart Γ] {a : ℕ} {r : Ainf} {n : ℤ} (g : k.galMonoid) {x : BdR}

attribute [-simp] LinearMap.map_smul_of_tower map_smul

namespace Lift.KummerChart

@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r =
  phiInvToBdR a (g • r) := by simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

lemma galMonoid_smul_mem_hodgeFil : x ∈ hodgeFil n → g • x ∈ hodgeFil n := smul_mem_hodgeFil _

lemma valueField_zero_le : valueField 0 ≤ valueField a := IntermediateField.gc.monotone_l fun _ ⟨s,
  e⟩ ↦ ⟨(_ * ⟨_, k.ainfToBPlus_mem_bicommutant _⟩, 1), by simpa [phiInvToBdR] using! e⟩

/-- Let x in B_dR^+ lie in the field 𝒦_a (`Lift.KummerChart.valueField`) and g, t_1, …, t_m in Γ'.
If φ^a(E) divides (g − 1)∑ t_l s for all s in S, then (g − 1)∑ t_l x lies in tB_dR^+. -/
lemma smul_sub_mem_hodgeFil_of_valueField (g : galMonoid) {m} (t : Fin m → galMonoid) (hx :
  x ∈ valueField a) (h : x ∈ hodgeFil 0) (hg : ∀ s : k.S, (k.frobE a).1 ∣ g • ∑ l, t l • s.1 - ∑ l,
  t l • s.1) : g • ∑ l, t l • x - ∑ l, t l • x ∈ hodgeFil 1 :=
  (mem_hodgeFil.1 h).rec fun y E ↦ (y.exists_Ainf_approx 1).rec fun m ⟨r, e⟩ ↦
  (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_p a) m).1 (by
  have F := sum_mem (t := univ) fun l _ ↦ galMonoid_smul_mem_hodgeFil (t l)
    (sum_map_mem_of_valueField k.coord₀ ![p ^ m • x, -1] ![1, «φ» ^ a • r] (by simp; bound)
    (by simpa [phiInvToBdR, ← E] using! algebraMap_mem_hodgeFil_iff_xi_pow_dvd.2 e))
  simpa [mul_sub, mul_sum, smul_sum, smul_sub, ← sub_eq_add_neg] using
    sub_mem (add_mem (galMonoid_smul_mem_hodgeFil g
    F) (phiInvToBdR_mem_hodgeFil_one_iff.2 (hg (k.coord₀ («φ» ^ a • r))))) F)
end Lift.KummerChart

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.WachGamma.Letters
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHLean.Lift.KummerChart.JumpLattice.instModulePadicIntSubmoduleElemSubtypeAinfMemSubalgebraWittFqFSAmbientKisinLoc _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHLean.Lift.KummerChart.PairingSide.wittFst_inclKer _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Kisin modules, with the Galois action trivial modulo the variable and the Hodge–Tate weights
read off. This is the analogue, for the Kisin module of one Kummer chart inside A_inf, of the known
statements on Wach modules. It is stated per unramified embedding of the coefficients, and for the
weights it gives only upper bounds by the multiplicity of each jump. Source: L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004), 1473–1498, §III; N. Wach, Représentations
p-adiques potentiellement cristallines, Bull. SMF 124 (1996), 375–400.

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Functoriality of Kisin modules, projectors to embeddings, pole orders of invariant
forms. -/

open _root_.GRHLean.Finset _root_.Finset _root_.Algebra _root_.Module _root_.GRHLean.Set _root_.Set _root_.Submodule _root_.WittVector _root_.GRHLean.Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {L L' :
  Lift.KummerChart.JumpLattice O} {l a b : ℕ} {i i' : Lift.KummerChart.Letter} {n : ℤ} {x :
  L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : Lift.FrobGroup Γ) {μ : L.Functional}

namespace Lift.KummerChart.JumpLattice

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule

attribute [-simp] Algebra.toRingHom_ofId map_one pow_eq_one_iff smul_right_inj

attribute [local simp] frobGroup_smul_smul Nat.cast_smul_eq_nsmul invOf_smul_eq_iff smul_pow

end Lift.KummerChart.JumpLattice

end GRHLean
end

section
-- module Solutions.GRHLean.New.Lift.ExponentLattices
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.KummerChart.JumpLattice.instModulePadicIntSubmoduleElemSubtypeAinfMemSubalgebraWittFqFSAmbientKisinLoc _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFintypeTwistGL _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivialLocProdS _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Lift.KummerChart.PairingSide.wittFst_inclKer _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Lattices with prescribed exponents at each E_a, cost of Galois steps, retraction API. -/

noncomputable section

open _root_.GRHLean.Finset _root_.Finset _root_.Algebra _root_.MulAction _root_.MulSemiringAction _root_.NeZero _root_.Pointwise _root_.Polynomial _root_.GRHLean.Set _root_.Set _root_.Submodule
  _root_.GRHLean.Lift.FrobGroup

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule SubsemiringClass.toCommSemiring

attribute [-simp] IsUnit.dvd IsUnit.dvd_mul_left IsUnit.mul_left_dvd span_coe_eq_restrictScalars map_smul pow_eq_one_iff smul_algebraMap

variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]

seal WittVector.eval

variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)

/-- For n ≠ 0 there are g in Γ', a unit ω and υ, X in A_inf with g p_a = ω p_a, p_a ∣ gs − s for
all s in S, zτX = ω^n − 1, and υX ≡ p^{cost(a,n)} modulo p_a = φ^a E. -/
lemma Lift.KummerChart.exists_depth_step (hn : n ≠ 0) : ∃ g : galMonoid, ∃ ω : _ˣ, ∃ υ X,
  g • (k.frobE a).1 = ↑ω * k.frobE a ∧ (∀ s : k.S, (k.frobE a).1 ∣ g • s - s) ∧
  (k.frobE a).1 ∣ υ * X - p ^ cost a n ∧ zTau * X = (ω ^ n).1 - 1 := by
  obtain ⟨⟨g, hg⟩, ⟨F, ⟨G, hG⟩, T⟩, ⟨t, ht⟩, u, he⟩ := exists_smul_z (p ^ a),
    exists_derivative_dvd_p_pow,
    exists_add_pow_prime_eq P.out (theta tau) 1, k.associated_E_mul_tau_mu
  obtain ⟨⟨ω, h₀⟩, D⟩ := k.associated_smul_E (toGp g.1), zTau_mul_E_dvd_smul_sub ⟨_, g, rfl⟩ k.E
  erw [← h₀, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at D
  have A : Associated (ω.1 ^ n.natAbs - 1) ((ω ^ n).1 - 1) :=
    n.rec (by simp) (⟨-ω⁻¹ ^ ·.succ, by simp [sub_mul, ← mul_pow]⟩)
  obtain ⟨⟨X, hX⟩, r, hr⟩ := (k.zTau_dvd_phi_pow_smul a).trans
    (_root_.map_dvd (toRingHom _ _ («φ» ^ a)) ((D.trans (sub_one_dvd_pow_sub_one ..)).trans A.dvd)),
    (F.map (algebraMap ..)).binomExpansion k.z.1 (toGp g • k.z - _)
  have ⟨υ, _⟩ := theta_surjective.exists.1 (?_ : thetaPhiInv a X ∣ p ^ cost a n)
  use ⟨_, g, rfl⟩, .map (toRingHom _ _ («φ» ^ a)).1 ω, «φ» ^ a • υ, X, by
    erw [frobE_eq, smul_phi_pow_comm, ← h₀]; simp [mul_comm], k.dvd_smul_sub_of_fixesLambda (hg ▸ by
    simp [frobE_dvd_iff, ← iterate_frobEnd_teichmuller, ← phi_pow_smul]) (fixes g).1, by
    simp [frobE_dvd_iff, *, mul_comm], by simp [← hX, smul_sub, ← map_zpow]
  grw [← mul_dvd_mul_iff_left (not_frobE_dvd_zTau a ∘ frobE_dvd_iff.2), ← map_mul, ← hX,
    toRingHom_apply, thetaPhiInv_phi_pow, A.dvd', lifting_the_exponent theta_surjective ω k.z
    k.chart.4 (dvd_of_mul_left_dvd D) (D.rec fun d e ↦ by
    simp [e, zTau, mul_pow]; grw [← sub_eq_of_eq_add (sub_eq_of_eq_add ht),
      ← pow_dvd_pow (theta k.z) P.out.two_le, ← dvd_pow_self (theta d) out]
    use -t; simp [tau, (map_pow _ epsRoot p).symm.trans untilt_epsTilt]; ring) (by omega)]
  erw [add_sub_cancel, eval_map_algebraMap, aeval_algHom_apply (AlgHom.mk (toRingHom ..) (fixes
    g).1), hg, ← sub_one_mul, ← mul_geom_sum, ← mu, ← he, toRingHom_apply] at hr
  simp [hG, ← h₀, k.E_ne_zero, mul_assoc, mul_left_comm _ k.E.1, ← mul_add, sq] at hr
  apply_fun theta at hr
  simp [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes g), ← sub_eq_iff_eq_add', ← sub_one_mul] at hr
  grw [map_sub, map_one, Dvd.intro _ hr, T, u.coe_dvd (a := 1), cost, padicValInt]
  cases a; simp [zTau]; ring_nf; rfl
  grw [k.theta_z_dvd_p, tau_dvd_xi_sub_p]
  simp +arith [← pow_succ, ← pow_succ', ← pow_add, pow_dvd_pow, dvd_mul_of_dvd_right]

/-- There are p^{d+3a} elements t_l of Γ', d = `Lift.KummerChart.differentExp`, such that φ^a(E)
divides g(∑ t_l s) − ∑ t_l s in A_inf for all g in Γ' and s in S. -/
lemma Lift.KummerChart.exists_depth_step_zero : ∃ t : Fin (p ^ cost a 0) → galMonoid,
  ∀ (g : galMonoid) (s : k.S), (k.frobE a).1 ∣ g • ∑ l, t l • s.1 - ∑ l, t l • s.1 := by
  choose t _ using exists_smul_z
  use (⟨_, t ·, rfl⟩), fun ⟨_, g, rfl⟩ s ↦ (k.exists_dvd_sub_sum_z_pow a rfl s).rec fun w e ↦ ?_
  simp [frobE_dvd_iff, k.dvd_iff_coe_dvd] at *
  simp_rw [e, smul_sum (r := toGp (t _).1)]; rw [sum_comm, smul_sum]; congr! with m
  obtain ⟨n, e⟩ | h := em (p ^ a ∣ m)
  simp [e, pow_mul, ← phi_pow_smul_z, smul_def', ← thetaPhiInv_smul, fixes]
  have Z := by simpa [← theta_teichmuller, ← thetaPhiInv_phi_pow a, phi_pow_smul, ne,
    ← map_pow, ← ofAdd_nsmul] using isPrimitiveRoot_untilt_epsPow (.ofAdd (p ^ a)⁻¹)
  have := (mul_geom_sum (_ ^ m.1 : OC) (p ^ cost a 0)).trans (by
    rw [pow_right_comm, (Z.pow_eq_one_iff_dvd _).2 (by simp +arith [cost, pow_dvd_pow])])
  simp_all [← mul_sum, ← sum_mul, pow_right_comm _ _ m, sum_range,
    ← Z.pow_eq_one_iff_dvd, ← thetaPhiInv_smul, mul_pow, smul_def', fixes]

namespace Lift.KummerChart.JumpLattice

variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

lemma valueAt_smul_sub (hx : x ∈ kisinLocAinf) (e : μ ∈ L.forms) : valueAt a μ (g • x - x) = g •
  valueAt a μ x - valueAt a μ x := form_gal_smul g e (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan
  hx)) ▸ (map_sub ..).trans congr(μ $(by simp [inv_smul_eq_iff, ← smul_phi_pow_comm]) - _)

seal SMul.comp.smul

lemma phi_pow_mem_kisinLoc (hx : x ∈ kisinLoc) : φ ^ l • x ∈ kisinLoc := by
  induction' l with l ih <;> simp [pow_succ', mul_smul, hx]
  exact saturateBy_induction ih.1 (fun y m b ↦ frobEUnit_zpow_smul_mem_kisinLoc (n :=
    .ofNat _).1 (.imp_left le_saturateBy (frame_theorem.2.2.2 y
    ⟨m, b.2⟩))) (fun a y H e ↦ frobEUnit_zpow_smul_mem_kisinLoc (n := 1) (a := a.succ).1
    (by simpa [frobE_eq, pow_succ', mul_smul, frobGroup_smul_smul] using H (smul_mem _ _ e))) ih

lemma valueAt_mem_valueField (hμ : μ ∈ forms) (hx : x ∈ kisinLoc) : valueAt a μ x ∈ valueField a :=
  have ⟨r, hr, e⟩ := smul_mem_fracSpan («φ» ^ a)⁻¹ (kisinLocAinf_le_fracSpan hx.1)
  have ⟨_, t, v, E⟩ := mem_span_set'.1 (span_kisinLoc.ge (le_saturateBy (frame_theorem.2.2.1 _ e)))
  (not_forall.1 · |>.elim fun i m ↦ mem_of_eq_of_mem ((eq_inv_mul_iff_mul_eq₀ (by simpa)).2 (by
  simpa [S_smul,
    neg_add_eq_zero, -LinearMap.map_smul_of_tower] using congr(valueAt a μ $(frame_theorem.1.1
   (k.adicBasis.coord i) (Option.rec _ _) («φ» ^ a • ·.elim (-(tau ^ L.jumpBound * r)) t)
    (.imp_left (kisinLocAinf_le_fracSpan ·) <| ·.rec hx (phi_pow_mem_kisinLoc <| v · |>.2))
    (by simpa [smul_sum, frobGroup_smul_smul, smul_smul, neg_add_eq_zero] using
    congr(«φ» ^ a • $E.symm)))))) (mul_mem (inv_mem (phiInvToBdR_mem_valueField _))
    (sum_mem fun l _ ↦ mul_mem (phiInvToBdR_mem_valueField _) (valueField_zero_le (by simp [valueAt,
    (v l).2.2, *]))))) (mt k.adicBasis.eq_zero_of_coord (by simp_all [smul_eq_zero_iff_eq]))

end Lift.KummerChart.JumpLattice
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Lift.HodgeExpansion
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousSMulGForall𝔸 _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFintypeTwistGL _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivialLocProdS _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.KummerChart.PairingSide.wittFst_inclKer _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.artinMap_locIdele _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.smul_eq_mat_mulVec _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: Galois operators (g-1)/zτ deepen Kisin module elements at explicit cost in p. Exponent
lattices: Frobenius shift, standard exponents give Frobenius pullbacks, exponents add under
pairings. -/

noncomputable section

attribute [-simp] map_smul smul_algebraMap_eq_algebraMap_smul

namespace Lift.KummerChart.JumpLattice

open _root_.Submodule _root_.DistribSMul _root_.algebraMap _root_.Module _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Set _root_.Set _root_.GRHLean.Lift.FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

lemma galMonoid_smul_localFieldOf (c : localFieldOf k.Γ') : ∀ g : k.galMonoid, g • (c : BdR) = c :=
  fun ⟨_, g, rfl⟩ ↦ by erw [BdR.smul_algebraMap_qpBar, mem_localFieldOf.1 c.2]; rfl

/-- For all a, n there are t_1, …, t_m in Γ' and υ in A_inf such that, for x in 𝒩 and forms μ,
if μ(φ^{−a}x) is in K' modulo t^n, then μφ^{−a} of p^c x + υΣ(t_l − 1)x/(zτ) is in K' modulo
t^{n+1}, c = v_p(n) + d + 3a. -/
lemma exists_reaches_depth_succ_oai a n : ∃ m, ∃ t : Fin m → galMonoid, ∃ υ : Ainf, ∀ x ∈ kisinLoc,
  ∀ μ ∈ L.forms, (∃ c : localFieldOf Γ', valueAt a μ x - c ∈ hodgeFil n) → ∃ c : localFieldOf Γ',
  valueAt a μ (p ^ cost a n • x + ∑ l, υ • zTauUnit⁻¹ • (t l • x - x)) - c ∈ hodgeFil (n + 1) := by
  obtain hn | rfl := ne_or_eq n 0
  · let ⟨t, ω, υ, X, hω, hg, ht, hX⟩ := exists_depth_step a hn
    use 1, ![t], -υ, fun x hx μ hμ ⟨c, e⟩ ↦ ⟨p ^ cost a n • c,
      (add_mem_cancel_right (mul_mem_hodgeFil e (phiInvToBdR_mem_hodgeFil_one_iff.2 ht))).1
      ((mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_zTau a) 1).1 ?_)⟩
    have := congr((valueAt a μ $(smul_inv_smul k.zTauUnit (t • x - x)), phiInvToBdR a $hX))
    convert mul_mem_hodgeFil (x := phiInvToBdR a (-υ)) algebraMap_mem_hodgeFil_zero
      (mul_mem_hodgeFil (galMonoid_smul_mem_hodgeFil t (frobE_zpow_mem_hodgeFil a n))
      (smul_sub_mem_hodgeFil_of_valueField t ![1] (mul_mem (zpow_mem (phiInvToBdR_mem_valueField _)
      _) (sub_mem (valueAt_mem_valueField hμ hx) (by simp))) (neg_add_cancel n ▸
      mul_mem_hodgeFil (frobE_zpow_mem_hodgeFil _ _) e) (by simp [*]))) using 1 <;> cases
      n <;> simp [↓zTauUnit_smul, ↓valueAt_smul_sub hx.1 hμ, smul_sub, hω,
      mul_pow, ↓_root_.zpow_neg, galMonoid_smul_localFieldOf, field] at this ⊢ <;> grind
  exact ⟨_, (exists_depth_step_zero a).imp fun t b ↦
    ⟨k.zTau, fun x hx μ hμ ⟨_, e⟩ ↦ BdR.exists_sub_mem_of_smul_sub_mem _ _ fun g ↦ by
    simpa [← zTauUnit_smul, ← add_eq_of_eq_sub (valueAt_smul_sub hx.1 hμ)] using!
      smul_sub_mem_hodgeFil_of_valueField ⟨_, g, rfl⟩ t
      (valueAt_mem_valueField hμ hx) ((sub_mem_iff_left _ algebraMap_mem_hodgeFil_zero).1 e) (b _)⟩⟩

end Lift.KummerChart.JumpLattice
end

end GRHLean
end

theorem solution : type_of% @GRHLean.Lift.KummerChart.JumpLattice.exists_reaches_depth_succ_oai := @GRHLean.Lift.KummerChart.JumpLattice.exists_reaches_depth_succ_oai
