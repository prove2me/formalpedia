-- Prove2me | solution 1 for GRHPack.Filling.exists_link_split_le_classGauge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T21:00:43.289383+00:00
-- url     : https://prove2.me/submissions/3b5d7f03-beca-4c7a-a755-80c93cbbb778

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Torsion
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
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Fintype.Card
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
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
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
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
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
import Definitions.hex_67.hex_e3.Def_GRHPackT219
import Definitions.hex_70.hex_ad.Def_GRHPackT236
import Theorems.hex_8b.hex_a5.Thm_GRHPack_Filling_HasIntegralLifts_exists_isIntMatrix
import Theorems.hex_30.hex_3d.Thm_GRHPack_Filling_exists_lifts_linkDiscSq_le
import Theorems.hex_5c.hex_1c.Thm_GRHPack_Filling_finrank_link
import Theorems.hex_1d.hex_e8.Thm_GRHPack_Filling_gram_linkForm_eq_zero_of_le_link
import Theorems.hex_a9.hex_6a.Thm_GRHPack_Filling_minorNorm_sq_le_linkDiscSq_mul
import Theorems.hex_5b.hex_bc.Thm_GRHPack_Filling_submoduleIndex_dvd_of_le
import Theorems.hex_e3.hex_d6.Thm_GRHPack_Filling_xRows_conjTranspose_mul_eq
import Theorems.hex_17.hex_7e.Thm_GRHPack_exists_isPrimitiveMatrix_mul_fromBlocks
import Theorems.hex_89.hex_45.Thm_GRHPack_submoduleIndex_colLattice_intVectors

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.Witt.FrameAction
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.not_isUnit_p _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Left invertible and primitive matrices, hermitian symmetry, quasi-reflections. Hermite
normal form over valuation-like pairs of rings; primitive bases of flags. Witt's extension theorem
for hermitian forms over a field, by quasi-reflections. Action of the unipotent subgroups on the
frame; transformation of the Gram matrix. -/

section

open _root_.IsLocalRing _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Finset _root_.Finset _root_.ValuationRing MatMul

variable {R n k} [Field R] [Fintype n] [Fintype k] {X Y : Matrix n k R}

lemma HasLeftInv.mulVec_injective : HasLeftInv X →
  X.mulVec.Injective | ⟨l, _⟩ => .of_comp (f := l.mulVec) (by aesop_cat)

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.General.Algebra.LatticeComplement
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Adeles of a number field: base change, discreteness and compact quotient, modulus.

This file: Integral finite adeles of a CM field with 5040th roots of unity: adelic-ring axioms.
Adelic index of a field element equals its absolute norm (product formula). Saturation, indices,
discriminant of an orthogonal complement in a unimodular adelic lattice. -/

open _root_.GRHPack.AddSubgroup _root_.AddSubgroup _root_.Fintype MatMul _root_.GRHPack.Matrix _root_.Matrix _root_.Submodule

variable {E} [Field E] [NumberField E] {A} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [Fintype ρ] {M D K K'} {H J : Matrix π π A}
  {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

lemma ne_zero_and_le_of_dvd {a b} : b ≠ 0 → a ∣ b → a ≠ 0 ∧ a ≤ b :=
  (⟨by aesop, Nat.le_of_dvd ·.pos ·⟩)

attribute [local grind _=_] conjTranspose_mul Matrix.mul_assoc

attribute [local simp] IsIntMatrix fromBlocks_add neg_mulVec sub_eq_add_neg

variable [Fintype σ] [Fintype τ] [StarRing A] [TopologicalSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include R in
lemma genIndex_det_conj [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A] :
    genIndex (Jᴴ * H * J).det =
  genIndex H.det * genIndex J.det ^ 2 := by simp [field]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Filling.GramLiouville
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNontrivialInfinitePlaceOfStablyUnram _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isDualFamily_ratAdeles _root_.GRHPack.isDualFamily_ratMatrices _root_.GRHPack.isProper_pi _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.stdLattice.isVacuum_finVac _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.G.mat_ofMat _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Discriminant of lattice points in a subspace; Liouville inequality for Gram
determinants. -/

open _root_.Module MatMul _root_.GRHPack.Matrix _root_.Matrix

namespace Filling

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype P]
  [Field k] {y : Matrix P τ k} {A : Matrix σ P k} (M : Matrix m n E)

lemma map_conjTranspose (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ := by aesop

lemma mul_eq_zero_of_range_le_ker [Fintype τ] : colSpan y ≤ A.mulVecLin.ker →
  A * y = 0 := by simp [LE.le, ext_iff_mulVec]

/-- If A x is invertible and a subspace L contains the columns of x, there is a matrix y with
columns in L and A y = 0 such that the columns of x and y together form a basis of L. -/
lemma exists_basis_extend_ker [Fintype σ] {x} (h : (A * x).det ≠ 0) {L} (hL : colSpan x ≤ L) :
    ∃ s y, finrank k (SubmoduleElem (L ⊓ A.mulVecLin.ker)) = s ∧ HasLeftInv (x.fromCols y) ∧ colSpan
  (x.fromCols y) = L ∧ colSpan y ≤ L ∧ A * y = 0 ∧ ∀ t : Fin s → k, y *ᵥ t ∈ colSpan x → t = 0 :=
  ⟨_, (exists_basis_matrix _).imp fun y ⟨⟨l, _⟩, e⟩ ↦ let C := (A * x)⁻¹ * A
  have ⟨p, o⟩ := (le_inf_iff.1 e.le).imp id mul_eq_zero_of_range_le_ker; ⟨rfl, ⟨C.fromRows (l - l *
    x * C), by aesop⟩, le_antisymm (by simp [LE.le, add_mem, hL _, p _]) fun v w ↦ (e.ge ⟨sub_mem w
    (hL ⟨C *ᵥ v, rfl⟩), by simp [C, mulVec_sub, ← A.mul_assoc, h]⟩).imp' (C *ᵥ v ⊕ᵥ ·) (by aesop),
    p, o, fun _ ⟨_, k⟩ ↦ by simpa [C, *, -k] using congr((l - l * x * C) *ᵥ $k).symm⟩⟩

variable [Fintype σ]

variable [StablyUnram E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)} (u : L * H = 1)
  (V : Submodule E (σ → E)) {s D K} {x : Matrix σ (Fin s) E} (Y : Matrix τ P (𝔸f E))

/-- Let n have dim V columns, adelic combinations of vectors of V, with Hn integral, D = [det
nᴴn] ≠ 0 and the columns of YHn in K. Let i be the index of K in the Ô-span of the columns of YHm,
m = `Filling.sublatticeBasis`, d = `Filling.sublatticeDisc`. Then (d·i)² ≤ D, d > 0 and i ≥ 1. -/
lemma sublatticeDisc_mul_index_sq_le (c : s = finrank E V) (e : colSpan x ≤
  V) (w : GL (Fin s) (𝔸f E)) (d : genIndex (finAdeleMat (xᴴ * x)).det * genIndex w.1.det ^ 2 =
  D) (h : D ≠ 0) : let n := H * (finAdeleMat x * w.1); IsIntMatrix (Ô E) n → (∀ j, (Y * n).col j ∈
    K) → let i := submoduleIndex K (colLattice (Ô E) (Y * (H * (sublatticeBasis u V).1)))
    (sublatticeDisc u V * i) ^ 2 ≤ D ∧ 0 < sublatticeDisc u V ∧ 1 ≤ i := by
  subst c d; rw [sublatticeDisc]; obtain ⟨b, ⟨-, l, j, o⟩, y, a, -, t, g⟩ := sublatticeBasis u V
  obtain ⟨B, rfl⟩ := exists_mul_eq_of_col_mem_range (t.ge <| e ⟨_, x.mulVec_single_one ·⟩)
  obtain ⟨A, f⟩ : ∃ A, finAdeleMat (y * B) * w.1 = b * A := ⟨a⁻¹ * finAdeleMat B * w, by simp [*]⟩
  rw [← genIndex_det_conj, show w.1ᴴ * _ * _ = Aᴴ * (bᴴ * b) *
    A by simpa [finAdeleMat_conjTranspose] using congr($fᴴ * $f), genIndex_det_conj, f] at *
  simp [← Matrix.mul_assoc]; intro i k
  obtain ⟨p, A, rfl⟩ := by simpa [genIndex.apply_eq_zero_iff, ← A.isUnit_iff_isUnit_det] using h
  rw [← submoduleIndex_colLattice_intVectors (by simpa [← Matrix.mul_assoc, o] using j.mul i)] at *
  obtain ⟨⟨z, w⟩⟩ := ne_zero_and_le_of_dvd (h <| by simp [·]) (submoduleIndex_dvd_of_le _ (K' :=
    colLattice ..) (colLattice_le k) le_sup_left), genIndex_pos p.unit
  use by grw [mul_pow, w, Real.sq_sqrt]; bound, by simpa, z.pos
end Filling

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Filling.BoxPartition
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsMulRightInvariantGfVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsStdProdHomStdSpace _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁ _root_.GRHPack.stdLattice.isVacuum_finVac _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.intDiagonal _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toRealVectors_smul _root_.GRHPack.translatePairing _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Agreeing characters force shared vectors up the flag. For a rational element under which the
Poincaré series' unipotent character agrees with its conjugate, a vector shared by the standard
frame and its image forces a normal form, and primes over g modulo which the frames meet divide a
two-by-two determinant of pairings, which sorts the terms of the unfolded second moment. Sorting
relevant double cosets by compatibility of unipotent characters is standard, also for Bessel
subgroups. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace formulae
toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values of degree
four L-functions for GSp(4), Mem. AMS 782, 2003.

Set-up for this proof: Incoherent and degenerate pairs are negligible. The second moment of the
Poincaré series expands over pairs of rational elements congruent mod g. Discriminant gains, lattice
counts and a weighted Schur test show that degenerate terms and pairs with different Levi parts are
negligible, and that the rest shrink where frames meet mod g; this isolates the main term. Related
work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman,
Local spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n),
2023.

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Positive form on links, lifts to the lattice, dimension and isotropy of links. Primes
where agreeing frames meet divide a determinant; integral Eichler lifts. Integral Eichler
transformations give elements of the level-g unipotent group of a class. Covering lemmas for
weighted sums; counting bounded integral vectors; index of a scaled lattice. Definitions of indices,
discriminants, gauges and class representatives for the crude bounds. Boxed cutoffs for the
arithmetic unipotent group and packing count of boxed frames. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

open _root_.Fin _root_.Module _root_.GRHPack.Set _root_.Set _root_.GRHPack.AddSubgroup _root_.AddSubgroup _root_.Classical _root_.ComplexOrder _root_.ENNReal _root_.Fintype _root_.Function _root_.GRHPack.IsAdelic _root_.GRHPack.Matrix _root_.Matrix
  _root_.NumberField _root_.Pointwise _root_.QuotientGroup

namespace Filling

variable {E : Type} [Field E] [CMType E] {σ τ : Type} {𝔰 : Shape} {τ' : Type} [Fintype τ']
  (S : Filling E 𝔰) (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ' E) {R : Type _} [CommRing R]
  [StarRing R] {T : 𝔰.Form R} {S' : Filling E 𝔰}

section

attribute [local simp] finAdeleMat_conjTranspose besselLatticeBasis Matrix.mul_apply
  Matrix.mul_assoc linkMatrix toBesselH

variable {σ τ : Type} {S : Filling E 𝔰} (c : S.Classes)
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E) {γ γ' : S.G E}
  {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} {c' : S.Classes}

lemma linkMetric_posDef w : (S.linkMetric.map (Φ w)).PosDef :=
  (by simp [linkMetric, middleGram, IsDiag, Pairwise] :
  S.linkMetric.IsDiag).diagonal_diag ▸ by simp [linkMetric, middleGram, map_ofNat, field, Ne.pos]

lemma det_gram_linkMetric_ne_zero [Fintype τ] : HasLeftInv v → (vᴴ * S.linkMetric * v).det ≠ 0
  | ⟨_, h⟩ => by apply_fun Φ ofNonempty; simpa [RingHom.map_det, map_conjTranspose] using
    ((linkMetric_posDef _).conjTranspose_mul_mul_same
    (HasLeftInv.mulVec_injective ⟨_, by simpa using congr(Matrix.map $h (Φ _))⟩)).det_pos.ne'

omit [CMType E] in
lemma card_eq_finrank_colSpan [Fintype σ] [Fintype τ]
    {v : Matrix σ τ E} (h : HasLeftInv v) : card τ =
  finrank E (colSpan v) := by simp [v.mulVecLin.finrank_range_of_inj h.mulVec_injective]

end

variable {S : Filling E 𝔰} [StablyUnram E] {α ι E' : Type _} [Fintype ι] {A : Set α} [Field E']
  [NumberField E']

variable [IsCMField E'] [StablyUnram E'] {c : (𝔸f E')ˣ} (j : Fin (𝔰.ϱ + 2))

variable {E : Type} [Field E] [CMType E] [StablyUnram E] {𝔰 : Shape} (S : Filling E 𝔰)
  (c : S.Classes) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (Z : Matrix _ (Fin (𝔰.ϱ + 1)) R) [CommRing R]
  (c' γ γ') (k : S.GFin)

variable (c : S.Classes) (c' : S.Classes) (γ : ↥(S.G E)) (γ₁ : ↥(S.G E)) {S₁ : Filling E 𝔰}
  {j' : Fin (𝔰.ϱ + 2)} {γ₂ : ↥(S₁.G E)}

section

omit [StablyUnram E]

lemma HasLevel.minorNorm_pos (h : S₁.HasLevel j' γ₂) : 0 < S₁.minorNorm j' γ₂ := by simp [minorNorm,
  h.2, zero_lt_iff]

end

end Filling
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Filling.LinkPairing
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsMulRightInvariantGfVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsStdProdHomStdSpace _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁ _root_.GRHPack.stdLattice.isVacuum_finVac _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.G.mat_ofMat _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.dsCoeff_neg _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.translatePairing _root_.GRHPack.twoPowDiagConj _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Bordered determinant bounds the discriminant of the lattice of lifts of a link.
Discriminant gain for congruent terms with differing links, via lattices of lifts. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.Fin _root_.Module _root_.Equiv _root_.Fintype MatMul _root_.GRHPack.Matrix _root_.Matrix _root_.Pointwise _root_.Submodule _root_.Sum

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {c c' j} {γ :
  S.G E} {τ : Type}

attribute [-simp] fromBlocks_map

variable {S : Filling E 𝔰} {c : S.Classes} {γ : S.G E} {m}

variable [StablyUnram E] [Fintype τ]

variable {c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 1 + 1)} {s x} {m : Matrix _ τ _} (hs :
  S.Agrees s)
  (h : γ ∈ S.termsOver c s c') (hc : S.HasLevel j γ) (hq : S.FixesNormAtLeast s x) {γ' : S.G E}

/-- Let m, y be rational with columns orthogonal for `Filling.linkMetric`, and let the columns of
(m | y)f be lifts of γ,
f invertible adelic. Then for some adelic z and invertible a, v, the columns of ma and mz + yv are
lifts, and the squared discriminants multiply: linkDiscSq(m,a)·linkDiscSq(y,v) = linkDiscSq((m | y),
f). -/
lemma HasIntegralLifts.exists_orthogonal_split {s} {y : Matrix _ (Fin s) E} {f} (o :
  mᴴ * S.linkMetric * y = 0) : HasIntegralLifts c γ (finAdeleMat (fromCols
  m y) * f.1) → ∃ᵉ (a) (v) (z : Matrix τ _ (𝔸f E)), HasIntegralLifts c γ (finAdeleMat m * a.1) ∧
  HasIntegralLifts c γ (finAdeleMat m * z + finAdeleMat y * v.1) ∧ S.linkDiscSq m a * S.linkDiscSq y
  v = S.linkDiscSq (fromCols m y) f := fun ⟨_, _, t, u, p, q, k⟩ ↦ by
  choose a v z h using exists_isPrimitiveMatrix_mul_fromBlocks _ ⟨_, f.3⟩
  have T {ι} g : HasIntegralLifts (τ := ι) c γ _ := ⟨_, _, t, _, p, ((Matrix.mul_assoc _ u _ ▸ q.mul
    h.1) · <| g ·), congr(submatrix $(Matrix.mul_assoc ..) _ g).symm⟩
  simp [↓k] at T
  use a, v, z, T .inl, T .inr, (isPrimitiveMatrix_iff.1 h).elim fun V ⟨i,
    e⟩ ↦ by simp [linkDiscSq, o, field, by simpa [genIndex_det_eq_one _ _ i,
    IsAdelic.exists_topology] using congr(genIndex (f * $e).det)]

include hs h hc hq

/-- Let γ have level j over an agreeing s with `Filling.FixesNormAtLeast` s x. Then link γ ∩ link γ'
has codimension i in link γ, |κ| ≤ dim T° + i + (j−ϱ)₊ (T° = `commonLink` γ γ'),
and a lifting complement (y,v) has
(`Filling.pairInvariant`·x')²·`Filling.linkDiscSq`(y,v) ≤ `Filling.classGauge`²; x' = x if j > ϱ, i
= 0, else 1. -/
lemma exists_link_split_le_classGauge_oai γ' : (0 < S.latticeDisc c (commonLink γ γ') ∧ 1 ≤
  S.frameValueIndex c (S.termPosition c c' γ) 1 (commonLink γ γ')) ∧ ∃ᵉ (i) (ρ) (_ : Fintype ρ) (m :
  Matrix _ ρ E) (y : Matrix _ (Fin i) E) (v) (z : Matrix ρ _ (𝔸f E)), let L := link γ ⊓ link γ'; i =
    𝔰.k + 1 - finrank E L ∧ 𝔰.k ≤ finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) ∧ (i = 0 → L =
    link γ) ∧ colSpan m = L ∧ colSpan y ≤ link γ ∧ (∀ t, y *ᵥ t ∈ L → t = 0) ∧ colSpan (fromCols
  m y) = link γ ∧ HasIntegralLifts c γ (finAdeleMat m * z + finAdeleMat y * v.1) ∧ (S.pairInvariant
    c c' γ γ' * ite (𝔰.ϱ < j ∧ i = 0) x 1) ^ 2 * S.linkDiscSq y v ≤ S.classGauge j c c' γ ^ 2 := by
  choose m b e using
    exists_basis_matrix (link γ ⊓ link γ' ⊓ (zFormPair (S.ratMiddle E)).mulVecLin.ker)
  choose i hl using (le_inf_iff.1 e.le).imp inf_le_left.trans' mul_eq_zero_of_range_le_ker
  let p := m.toRows₁.toRows₁
  have hQ : mᴴ * S.linkMetric * m = pᴴ * p := have := gram_linkForm_eq_zero_of_le_link i i
    by simp_all [← ext_iff, linkMetric, mul_apply, p, middleGram, add_neg_eq_zero, ← two_mul]
  rw [pairInvariant, latticeDisc, frameValueIndex, one_smul,
    (by ext; simp [commonLink, ← e]; rfl : commonLink γ γ' = colSpan p)]
  choose r u _ i k l O o using
    exists_basis_extend_ker (det_gram_linkMetric_ne_zero b) (e ▸ inf_le_left)
  choose s y _ i' k' l' O' o' using
    exists_basis_extend_ker (det_gram_linkMetric_ne_zero i) (k ▸ inf_le_left)
  choose _ P q w using exists_lifts_linkDiscSq_le h hc i' k'
  choose _ v z P p₂ q₁ using P.exists_orthogonal_split O'
  choose a g _ p₃ p₄ q₂ using P.exists_orthogonal_split O
  obtain ⟨⟨_, hn, _, h₁, e'⟩, n, n₁, n₂, _⟩ := p₃.exists_isIntMatrix c', card_eq_finrank_colSpan
    (v := p) ⟨(pᴴ * p)⁻¹ * pᴴ, by simp [hQ ▸ det_gram_linkMetric_ne_zero b]⟩,
    k ▸ card_eq_finrank_colSpan i, k' ▸ card_eq_finrank_colSpan i', finrank_link γ
  specialize e' (finAdeleMat p * a.1) (by clear * - hl; simp_all [← ext_iff, mul_apply, p,
    middleGram])
  simp at n n₁ n₂
  have L (z : s = 0) := eq_of_le_of_finrank_eq inf_le_left (n₁ ▸ z ▸ n₂)
  have ⟨B, G⟩ := minorNorm_sq_le_linkDiscSq_mul hs h hc hq u g (L · ▸ n₁) (by order) (.of_ker_le_bot
    fun t _ ↦ o t (by simp_all [l _])) p₄ (by simp [← Matrix.mul_assoc, ← Matrix.map_mul, hl])
  refine (sublatticeDisc_mul_index_sq_le _ _ _ n le_rfl a (D :=
    S.linkDiscSq m a) (by simp [← genIndex_algebraMap, RingHom.map_det, linkDiscSq,
    hQ]) (by simp [linkDiscSq, hQ ▸ det_gram_linkMetric_ne_zero b, hQ, genIndex.apply_ne_zero_iff])
    (e' ▸ by tauto) fun j ↦ e' ▸ ⟨_, fun _ ↦ hn.neg _ j, congr($(xRows_conjTranspose_mul_eq h₁
    (by simp [*, ← Matrix.mul_assoc, ← Matrix.map_mul]))ᵀ j)⟩
    ).elim fun X Y ↦ ⟨Y, s, _, _, _, y, v, z, by omega, by omega, L, k, l', k ▸ o', k', p₂, ?_⟩
  unfold linkDiscSq at *; grw [← mul_le_mul_iff_left₀ (pow_pos hc.minorNorm_pos 2), mul_pow,
    mul_right_comm (_ ^ 2), mul_assoc, G, ← q, ← q₁, ← q₂, mul_pow, X,
    classGauge]; apply le_of_eq; clear * - w; grind-linarith

end Filling

end GRHPack
theorem solution : type_of% @GRHPack.Filling.exists_link_split_le_classGauge_oai := @GRHPack.Filling.exists_link_split_le_classGauge_oai
