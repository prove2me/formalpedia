-- Prove2me | solution 1 for GRHPack.SplitPlaces.power_residue_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T20:58:09.007744+00:00
-- url     : https://prove2.me/submissions/40bf83e7-4dc5-45d2-aee8-990edc882949

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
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
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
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
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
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
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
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
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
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
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.RingTheory.AdicCompletion.LocalRing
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
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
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
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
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
import Definitions.hex_a2.hex_0a.Def_GRHPackT171
import Definitions.hex_dc.hex_fa.Def_GRHPackT214
import Theorems.hex_75.hex_f5.Thm_GRHPack_SplitPlaces_apply_inertia_eq_zero

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.GaloisCohomology.DiscreteUnits
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGpPadicComplex _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.not_isUnit_p _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
Additive notation for the multiplicative group of the algebraic closure. -/

open _root_.Quotient _root_.AddMonoidHom _root_.GRHPack.AddSubgroup _root_.AddSubgroup _root_.Classical _root_.Function _root_.MulAction _root_.GRHPack.QZ _root_.ZMod

variable {ℓ r k : ℕ} (R Γ : Type) [CommRing R] [Group Γ] [TopologicalSpace Γ]

variable {G} [Group G] {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (M A :
  DiscreteModule R Γ)

namespace DiscreteModule

variable (U : Subgroup Γ) {M N P : DiscreteModule R Γ}

variable [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

omit [IsTopologicalGroup Γ]

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) (k : ℕ) {A B : DiscreteModule R G} {C ι} {π :
  B.Hom C} {Ω} [Field Ω] {x y : DiscreteUnits Ω} (a : Ω)

variable {X I}

lemma trivialisedCocycles.snd_mem_Z1 [Nonempty X] {p} : p ∈ C.trivialisedCocycles X I → p.2 ∈ Z1
  C.ρ := .imp_right fun a g k ↦ by grind [a.1 (g * k) ofNonempty, mul_smul, Module.End.mul_apply]

/-- Let the x_i represent the G-orbits on X, z be a 1-cocycle vanishing on I, and z(g) = g m_i −
m_i on the stabiliser of x_i. Then some φ with φ(x_i) = m_i makes (φ, z) a trivialised
cocycle. -/
lemma trivialisedCocycles.exists_mem_of_orbit_reps {V : DiscreteModule R G} {κ x} (hx :
  Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z} (hz : z ∈ Z1
  V.ρ) (hI : ∀ g ∈ I, z g = 0) (m : κ → V) (h : ∀ i g, g • x i = x i → z g = V.ρ g (m i) - m i) :
  ∃ f, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i, f (x i) = m i := by
  have := (@hx.1 · · <| sound ⟨·, ·⟩)
  choose i s e using (hx.2 ⟦·⟧ |>.imp fun _ ↦ exact ∘ symm)
  use fun y ↦ V.ρ (s y) (m (i y)) - z (s y), ⟨hz.1, fun g y ↦ by grind [mul_inv_cancel_left
    (g * s y) (s _), hz.2, mul_smul, inv_smul_smul, Module.End.mul_apply], hI⟩, by grind

/-- Corestriction: let P be open of finite index, all conjugates of I in I ∩ P, and (f, c)
trivialised for P. Then y ↦ ∑_{s ∈ G/P} s f(s⁻¹y) trivialises some z, with z(g) = ∑ s
c(s⁻¹gs) when all conjugates of g lie in P. -/
lemma trivialisedCocycles.corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸
  P.1)] (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s, s⁻¹ * g * s ∈ I) {p} : p ∈ (C.restrictTo P).trivialisedCocycles
  X ((↑) ⁻¹' I) → (fun y ↦ ∑ x : G ⧸ P.1, C.ρ x.out (p.1 (x.out⁻¹ • y)), fun g ↦ ∑ x, C.ρ x.out
  (p.2 ⟨_, QuotientGroup.leftRel_apply.1 (mk_eq_iff_out.1 (Quotient.mk_smul_out _ g⁻¹ x))⟩)) ∈
  C.trivialisedCocycles X I := .imp (by fun_prop) (.imp
  (fun a g y ↦ by simpa [← Finset.sum_add_distrib] using
  Fintype.sum_equiv (toPerm g) _ _ fun x ↦ by simp [mul_smul, subgroupIncl, ← sub_eq_of_eq_add'
  (a _ (x.out⁻¹ • y)), -ContinuousMonoidHom.coe_toMonoidHom]) fun _ g _ ↦ by simp [show ∀ x :
  G ⧸ P.1, g⁻¹ • x = x by simp_all [QuotientGroup.forall_mk, QuotientGroup.eq], *])

end DiscreteModule

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.GreenbergWiles.SelmerBasic
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_algebraMap _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.expU_zero _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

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

variable {m N I U ι} (s : SplitPlaces m N I U ι)

lemma ofBase_mem_sUnits {x} : (DiscreteUnits.ofBase G Ω (.ofMul x)).1 ∈ sUnits N ↔
  x ∈ unit {w : FinPlace K | ↑N ∈ w.1} K :=
  ⟨fun h (w : FinPlace K) ↦ w.isPlaceOver_placeOver.valuationVia_eq_one_iff.1 ∘ h _ ∘
  w.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2, fun h B b ↦ by_cases id
  (exists_isPlaceOver_of_val_ne_one K (by simp) · |>.elim fun _ o ↦
  o.valuationVia_eq_one_iff.2 (h _ (o.valuation_natCast_eq_one_iff.1 b)))⟩

include s

lemma SplitPlaces.mem_and_conj_mem g : g ∈ I → g ∈ U ∧ ∀ t, t⁻¹ * g * t ∈ I :=
  ext s.mem_inertia_iff ▸ fun ⟨w, a, b, _, c, d⟩ ↦
  ⟨s.inertiaGroup_le a c d, (⟨w, a, b, _, c.smul _, inv_inv · ▸ d.conj _⟩)⟩
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.GreenbergWiles.EquivariantUnits
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Herbrand's equivariant S-unit theorem: units plus Z span permutation module of places. -/

open _root_.Quot _root_.NumberField _root_.Pointwise _root_.MulAction _root_.NumberField.InfinitePlace _root_.Units _root_.NumberField.Units _root_.GRHPack.Matrix _root_.Matrix _root_.NeZero _root_.Function _root_.Module _root_.Matrix.Module
  _root_.GRHPack.LinearMap _root_.LinearMap _root_.Set _root_.NumberField.Set _root_.GRHPack.Ideal _root_.Ideal _root_.NumberField.Ideal

variable (G) {K : Type} [Group G] [TopologicalSpace G] [Field K] [NumberField K] (N : ℕ) [NeZero N]

variable [Algebra K Ω] [MulSemiringAction G Ω] [IsProGalois G K Ω]

/-- Given places A_v of Ω above each prime v of K, there are infinite places of Ω above those of
K which, with the A_v for v dividing N, meet every G-orbit of places above N and infinity in
exactly one index. -/
lemma PlaceAboveS.bijective_orbits {A : _ → _} (hA : ∀ v, IsPlaceOver (A v) v) :
  Bijective (Quotient.mk (orbitRel G (PlaceAboveS N)) ∘ .map (fun v : {v : FinPlace K | ↑N ∈ v.1} ↦
  ⟨_, (hA _).valuation_natCast_lt_one_iff.2 v.2⟩) (surjInv (comap_surjective (k := K)))) := ⟨by
  rintro ⟨⟩ ⟨j⟩ e <;> cases' Quotient.exact e with g <;> injections
  grind [((hA j).smul g).unique]
  grind [surjInv_eq, mem_orbit_iff.1 ⟨MulSemiringAction.toAlgEquiv K _ g, ‹_›⟩], ind (Sum.rec (fun B
    ↦ (exists_isPlaceOver_of_val_ne_one K out B.2.ne).rec fun v h ↦
  ⟨.inl ⟨v, h.valuation_natCast_lt_one_iff.1 B.2⟩, sound ((h.exists_smul
  G (hA _)).imp fun _ ↦ congrArg _ ∘ Subtype.ext)⟩) fun u ↦ ⟨.inr _, sound (((toAlgAut_surjective
  G).exists.1 (mem_orbit_iff.2 (surjInv_eq comap_surjective _).symm)).imp fun _ ↦ congrArg _)⟩)⟩

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.QuadField.instNumberFieldSubtypeComplexMemIntermediateFieldRat _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAdelic_Ô _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.G.mat_neg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_reindex _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_algebraMap _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.expU_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Power residue symbols of S-units give exactly the relations on tame ramification of
cocycles. -/

variable {G K R} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K] [MulSemiringAction
  G Ω] [IsProGalois G K Ω] [CommRing R] {m N} [NeZero m] [NeZero N] {ι U} {A : ClosurePlace} {v :
  FinPlace K} {V : DiscreteModule R G} [Module (ZMod m) V] {I : Set G} (s : SplitPlaces m N I U ι)
open _root_.NumberField _root_.GRHPack.DiscreteModule _root_.GRHPack.DiscreteModule.trivialisedCocycles _root_.GRHPack.DiscreteUnits _root_.NeZero _root_.GRHPack.Subgroup _root_.Subgroup _root_.QuotientGroup
  _root_.NumberField.InfinitePlace _root_.GRHPack.QZChar _root_.GRHPack.QZ _root_.ZModModule Fint

omit [IsProGalois G K Ω] in
lemma eq_one_or_isComplexConj [J : IsProGalois G K Ω] {g} {u : InfinitePlace Ω} (h :
  MulSemiringAction.toAlgAut G ℚ Ω g • u = u) : g = 1 ∨ IsComplexConj g := ((mem_stabilizer_mk_iff
  ..).1 (u.mk_embedding ▸ h)).imp (J.faithful.1 ∘ by simp [AlgEquiv.ext_iff]) (⟨_, ·.eq⟩)

/-- Let U fix V, mV = 0, γ_i satisfy `IsTameGeneratorFor`, and ζ^(b(y)_i) = φ_i r/r for N-units y =
r^m. Trivialised cocycles z obey ∑ b(gy)_i g⁻¹z(γ_i) = 0 and vanish on U if all z(γ_i) = 0. For
totally complex fixed field, ∑ b(gy)_i f(i,g) = 0 for all y makes (∑_g f(i,g) ga)_i some
(z(γ_i))_i. -/
lemma SplitPlaces.power_residue_reciprocity_oai (γ : ι → G) (hγ : ∀ i, IsTameGeneratorFor m (s.valRing
  i) (γ i)) [Fintype ι] (t : V.TrivialOn U.1.1) : ∃ b : _ →+ ι → _, (∀ y r, m • r = ↑y → ∀ i,
  (rootPowHom Ω m).1 (b y i) = unitsRep (s.φ i) r - r) ∧ (∀ P ∈ V.trivialisedCocycles (PlaceAboveS
  N) I, ((∀ i, P.2 (γ i) = 0) → ∀ g ∈ U, P.2 g = 0) ∧ ∀ y, ∑ θ : _ × _, b (fixedSUnitsRep N U θ.2 y)
  θ.1 • V.ρ θ.2.out⁻¹ (P.2 (γ θ.1)) = 0) ∧ (IsTotallyComplex (fixedFieldOf U.1.1) → ∀ f : _ → _,
  (∀ y, ∑ θ, b (fixedSUnitsRep N U θ.2 y) θ.1 * f θ = 0) → ∀ a, ∃ P ∈ V.trivialisedCocycles
  (PlaceAboveS N) I, ∀ i, P.2 (γ i) = ∑ δ, V.ρ δ.out (f (i, δ) • a)) := by
  let Q := U.1.1
  let S := s.liftToSubgroup _ ⟨⊤, normal_top⟩ le_rfl le_top (fun g _ ↦ s.cyc_eq_one _ g.2) _ out_eq'
  obtain ⟨⟨κ, C, Ξ⟩, c, j, A', d, hd, R⟩ := exists_kummer_chars (S.cyc_eq_one · ⟨⟩),
    (S.cyc_eq_one · ⟨⟩), (rootPowHom Ω m).2.1, @FinPlace.isPlaceOver_placeOver (fixedFieldOf Q),
    (s.decompGroup_le (s.isPlaceOver _) <| hγ · |>.1.1), s.principal_sup_idelesUnitOff _ le_rfl,
    (exists_nsmul (Ω := Ω) · (ne m) |>.choose_spec)
  have Z x q h := (map_eq_zero_iff _ j).1 (C x _ (R _) q ▸ sub_eq_zero.2 h)
  have J {B v} (h : IsPlaceOver (K := fixedFieldOf Q) B v) b x a {q} i :=
    Z x q (ext (inertia_fixes_root_of_unit i (h.valuation_natCast_eq_one_iff.2
    (b ∘ v.1.mem_of_dvd s.dvd_level.natCast)) congr($(R _).1) a congr($(x.2 _).1)))
  have n θ x : (κ (ofBase Q Ω (.ofMul x))).1 ⟨_, U.2.1 _ (d θ.1) θ.2.out⁻¹⟩ =
    cycCharMod Ω m θ.2.out⁻¹ * ↑(-((S.v θ).valuation (fixedFieldOf Q) x.1).log) := by
    have O : IsPlaceOver (S.valRing θ) _ := (s.isPlaceOver _).smul _
    obtain ⟨n, a, π, y, hπ, hy, l⟩ :=
      (O.ramification_in_tower Q (S.isPlaceOver θ)).1 (s.decompGroup_le O), hγ θ.1
    exact .trans (sub_eq_zero.1 (κ.map_sub .. ▸ J (S.isPlaceOver θ) (S.level_notMem _) _
      (O.ordRat_eq_zero_iff.1 (by simp [*, Q, O.ordRat_ofBase, (s.isPlaceOver
      _).isUniformiser_iff.1, n.2 ▸ (S.isPlaceOver θ).ordRat_ofBase x])) (a.conj _))) ((fun c : ℤ ↦
      j ((C ⟨_, ((c • ofBase G Ω (.ofMul π)).2 ·)⟩ (c • unitsRep θ.2.out⁻¹ y) (by simp [(ofBase G Ω
      _).2 _, smul_comm m, ← map_nsmul, *]) _).trans (.trans (by simp [← zsmul_one, ← l,
      smul_sub, -zsmul_eq_mul] : unitsRep (_ : G) _ - _ = _) (map_cycCharMod_mul ..).symm))) _)
  let b := AddMonoidHom.mk' (fun x i ↦ (κ ((fixedSUnits N U).inclusion inf_le_right x)).1 ⟨_,
    (s.isFrob i).2⟩) (by clear * -; aesop)
  have L x h θ := j ((C x _ (R _) (S.φ θ)).trans
    (by erw [map_cycCharMod_mul _ θ.2.out⁻¹ (b (fixedSUnitsRep N U θ.2.out ⟨_, h, x.2⟩) θ.1),
    C _ _ (R _ ▸ (map_nsmul (unitsRep _) ..).symm)]; ext; simp [S, liftToSubgroup, mul_smul]))
  refine ⟨b, by tauto, fun P p ↦ (snd_mem_Z1 p).elim fun y z ↦ ?_, fun _ f hf a ↦ by
    choose ξ v e using
      (S.isPlaceOver · |>.exists_localArtin_eq ((inv_inv _).substr (S.isFrob _).1) 1)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨hx, H⟩, E⟩ := mem_sup.1 (Ξ (finite_natCast_mem _) hd (·.1.mem_of_dvd
      s.dvd_level.natCast) (∏ θ, locIdele _ (ξ θ) ^ (cycCharMod Ω m θ.2.out * f θ).val)
      (by simp [(S.isPlaceOver _).artinAt_eq_of_localArtin_eq (e _), ofBase_mem_sUnits,
      ← toAdd_eq_zero, ← map_nsmul, ← map_sum, mul_comm (f _), mul_assoc, *]))
    cases eq_div_of_mul_eq'' E
    let X := ofBase Q Ω (.ofMul x)
    simp [idelesUnitOff, Units.ext_iff, ideleAt, field] at H
    exact ⟨_, corestrict_mem _ s.mem_and_conj_mem (trivialisedCocycles.exists_mem_of_orbit_reps
      (PlaceAboveS.bijective_orbits Q N A') ((κ X).2.imp (continuous_bot (f := (· • a))).comp fun h
      p q ↦ t _ p.2 _ ▸ by simp [h, add_smul]) (Set.ext S.mem_inertia_iff ▸ fun g ⟨u, b, k, B, h,
      i⟩ ↦ by simp [J h b X (h.valuationVia_eq_one_iff.2 (H u b ▸ by simp [Ne.symm (k ⟨_, ·⟩)])),
      i]) 0 (Sum.rec (fun u g e ↦ by simp [Z X g (ext ((A' u).smul_root_eq_of_local_pow (by
      simpa [u.2.ne_of_notMem, S.level_notMem] using mem_iInf.1 hx u) congr($(R X).1) g
      (by repeat injections) (c g)))]) fun u g e ↦ by simp [(eq_one_or_isComplexConj
      (by injections)).resolve_right (·.false_of_isTotallyComplex),
      Z])).choose_spec.1, fun i ↦ congr(∑ δ, V.ρ _ ($(.trans (by exact δ.ind' (by simp [(eq_one_iff
      _).2, d, X])) ((n (i, δ) x).trans (by rw [← H _ (S.level_notMem _),
      Finset.prod_eq_single (i, δ)] <;> simp +contextual [v, S.v_injective.ne, eq_comm]))) • a))⟩⟩
  have T y (g : Q) (e : g.1 • y = y) := by simpa [*] using p.2.1 g y
  have hc c (h : IsComplexConj c) := T (.inr _) c (congrArg _ ((mem_stabilizer_mk_iff ..).2 (.inr
    (RingHom.ext h.choose_spec).symm)))
  have hD u k := (T (.inl ⟨_, (A' u).valuation_natCast_lt_one_iff.2 k⟩) · congr(.inl ⟨$(·), _⟩))
  refine ⟨fun h ↦ (eq_zero_of_unramified_off _ hd ⟨_, by fun_prop, by simp [*]⟩ hc hD (fun u _ q e ↦
    by_cases (s.apply_inertia_eq_zero (A' u).isPlaceOver_below ·.choose_spec (hγ _) ⟨_, y,
    z⟩ t (h _) e) (p.2.2 _ <| (s.mem_inertia_iff _).2 ⟨_, by simpa, ·, _, (A' u).isPlaceOver_below,
    e⟩)) ⟨·, ·⟩), fun ⟨x, i, f⟩ ↦ eq_zero_of_forall_hom_eq_zero ((bijective_ofZMod_comp
    (char_nsmul_eq_zero m)).2.forall.2 fun u ↦ (hilbert90_unitsRep ⟨fun g : Q ↦ (rootPowHom ..).1 (u
    (P.2 g)), by fun_prop, by simp [← map_cycCharMod_mul, *]⟩).elim fun r e ↦ ?_)⟩
  obtain ⟨a, hr⟩ := ((ofBase_bijective Q).2 ⟨m • r, by simp [← add_eq_of_eq_sub (e _),
        ← map_nsmul]⟩).imp fun _ ↦ (congr($(·).1).symm)
  have E {g : Q} (k : P.2 g = 0) := by simpa [k] using (e g).symm
  have J {B v} k h := (@J B v k h ⟨_,
    f⟩ (i _ (k.valuation_natCast_eq_one_iff.2 h)) · · ▸ map_zero (ofZMod m))
  refine .trans (by simp [← map_zsmul, *, ZMod.map_smul, show u (V.ρ _ _) =
    _ from cocycle_conj_eq_smul (a :=
    V.ρ) z _ ▸ n _ a ▸ j (C _ r hr _ ▸ e _)]; ac_rfl) (sum_ord_smul_frob_eq_zero (?_ :
    m • ofZModCocycle m _ = 0) (artin_reciprocity ⟨_, IsProGalois.isOpen_stabilizer _⟩ (congr($(E <|
    hc · ·).1)) (resH2_cyclicClass_eq_zero hr (⟨ext ·.2, ?_⟩))) S.v_injective (⟨S.isPlaceOver ·,
    (S.isFrob _).1, J (S.isPlaceOver _) (S.level_notMem _)⟩) fun u k ↦ (em _).imp (fun l ↦ (A'
    _).abelianLift_artinAt_eq_one_iff.2 (resH2_cyclicClass_eq_zero hr (⟨E <|
    hD u l _ ·.2, ?_⟩))) fun l ↦ ⟨⟨r, hr ▸ by simp, (E <| p.2.2 · <| (S.mem_inertia_iff _).2 ⟨_, l,
    k, _, A' u, ·⟩)⟩, J (A' u) l⟩) <;> simp [funext_iff, ← map_nsmul]

end GRHPack
theorem solution : type_of% @GRHPack.SplitPlaces.power_residue_reciprocity_oai := @GRHPack.SplitPlaces.power_residue_reciprocity_oai
