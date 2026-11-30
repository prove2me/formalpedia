-- Prove2me | solution 1 for GRHLean.IntegralPlace.IsStdLevel.floorZeroForm_le_main_term
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T01:15:37.752807+00:00
-- url     : https://prove2.me/submissions/3a70c343-9fe6-4813-9b4c-3794f293d59c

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
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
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
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.RootSystem.Defs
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
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntegrableOn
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
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.SetNotation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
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
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_05.hex_27.Def_GRHLeanT268
import Theorems.hex_07.hex_d5.Thm_GRHLean_IntegralPlace_IsStdLevel_enorm_integral_phase_eq_upperPairing
import Theorems.hex_f9.hex_f8.Thm_GRHLean_IntegralPlace_IsStdLevel_exists_close_of_inner_ne_zero
import Theorems.hex_5b.hex_86.Thm_GRHLean_IntegralPlace_IsStdLevel_groupMeasure_ne_top
import Theorems.hex_42.hex_22.Thm_GRHLean_IntegralPlace_IsStdLevel_lintegral_shells_le
import Theorems.hex_9b.hex_e3.Thm_GRHLean_IntegralPlace_phase_besselU_mul

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.ColumnLattices
attribute [-instance] _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProbabilityMeasure_haarU _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.measureSpaceU _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.frameGram_inv _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.omega_finHeisOp _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.U.norm_det _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.detOn_apply _root_.GRHLean.dsCoeff_neg _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.stdLattice.star_mulVec_dot_mulVec _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Known result: commutativity of the spherical Hecke algebra of GL_n and the Eichler commutation
relation. Only split places of unitary groups are treated, and commutativity is proved by Gelfand's
trick. The relation is an identity of Hecke polynomials on the unramified datum, obtained by summing
over subspaces of the residue space, without the Satake transform. Source: T. Tamagawa, On the zeta
functions of a division algebra, Ann. Math. 77 (1963); S. Rallis, Langlands' functoriality and the
Weil representation, Amer. J. Math. 104 (1982); R. Howe, Theta series and invariant theory,
Corvallis 1979.

This file: Smith normal form over rings that are valuation rings up to idempotents. Integral and
unimodular matrices, congruence subgroups of unitary groups: basic lemmas. Inverse transpose,
adjoints of spherical Hecke operators, commutativity by Gelfand's trick. Basic facts on integral
lattices, column spans and generalised index over a subring. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.Matrix.GeneralLinearGroup

open MatMul _root_.QuotientGroup _root_.Units

section

variable {A l n μ} [CommRing A] {R : Subring A} {M : Matrix l μ A} [Fintype n] {𝔰 : Shape} {k}

variable {u} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x}

/-- The integral points of U(J) normalise the principal congruence subgroup of U(J) of level u. -/
lemma unitaryLevel_one_le_normalizer {y} : y ∈ unitaryLevel R 1 J → x ∈ unitaryLevel R u J →
  y * x * y⁻¹ ∈ unitaryLevel R u J
  | ⟨h, _⟩ => .imp (by aesop) (by simpa using h.isIntMatrix.mul · |>.mul h.isIntMatrix_inv)

attribute [local simp] IsIntMatrix splitGram IsUnimodular unitaryLevel mem_intGL

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Filling.TopFloor
attribute [-instance] _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.complexPlace _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousSMulGForall𝔸 _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsUnimodularHaarBesselHaar _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.isUnimodularHaar_besselHaar₀ _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁ _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.det_paddedLeading _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.integrated_integrated _root_.GRHLean.Space.jet_jetSeries_eq_theta _root_.GRHLean.Space.omega_finHeisOp _root_.GRHLean.Space.projOn_integrated _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.blockEmb_mem_Gamma_iff _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dsCoeff_neg _root_.GRHLean.intDiagonal _root_.GRHLean.linkMatrix_mulVec _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_eq_mat_mulVec _root_.GRHLean.smul_natCast' _root_.GRHLean.submatrix_id_mul _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite Bessel function; shell, frequency and bottom-value bounds for its forms. Top
kernel of finite system: local constancy, positivity, packet energy bound, transform. -/

noncomputable section

open _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.Subgroup _root_.Subgroup _root_.ENNReal _root_.InnerProductSpace _root_.GRHLean.Level _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.IntegralPlace _root_.GRHLean.Place
  _root_.QuotientGroup _root_.GRHLean.SemilocalField _root_.GRHLean.Set _root_.Set _root_.GRHLean.Size _root_.MeasureTheory.Measure _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexOrder _root_.Function _root_.Filter

attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem

variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}

section

omit [IsHermUnit T.splitGram]

lemma IntegralPlace.exists_besselU_of_phase_ne_zero : phase g y ≠ 0 → ∃ u ∈ besselU,
  u⁻¹ * y ∈ unitaryLevel R g _ := Not.imp_symm (dite_eq_right ·)

lemma IntegralPlace.norm_phase_le_one : ‖phase g y‖ ≤ 1 := by fun_cases phase <;> simp

lemma IntegralPlace.phase_eq (hu : u ∈ besselU) (e : u⁻¹ * y ∈ unitaryLevel R g _) : phase g y =
  P.ψ (g⁻¹.1 * simpleRootSum u) := by
  rw [phase, dite_eq_left ⟨u, hu, e⟩]; generalize_proofs k; have := k.choose_spec
  rw [← mul_one (P.ψ _), ← (self_dual _).2 (inv_mul_simpleRootSum_mem (div_mem this.2 e)) 1
    (one_mem _), one_mul, ← P.ψ.map_add_eq_mul, ← mul_add, ← simpleRootSum_mul] <;> simp [*]

lemma IntegralPlace.phase_mul_of_mem_unitaryLevel (hk : k ∈ unitaryLevel R g _) : phase g (y * k) =
  phase g y := by simp [phase, ← mul_assoc, mul_mem_cancel_right hk]

@[fun_prop] lemma IntegralPlace.continuous_phase : Continuous (phase (T := T) g) :=
    (isLocallyConstant_of_eventually_mul (.mono (unitaryLevel_open_compact.1.mem_nhds (one_mem _))
  fun _ k _ ↦ phase_mul_of_mem_unitaryLevel k)).continuous

end

lemma Level.exists_of_inner_besselVector_ne_zero (Z : F.IntermediateGroup) (e : ⟪Z.besselVector x,
  Z.besselVector y⟫_ℂ ≠ 0) : ∃ u ∈ besselU, ∃ v ∈ besselU, u * x ∈ unitaryLevel R 1 _ ∧
  (u * x)⁻¹ * (v * y) ∈ F.congGroup := have ⟨c, _, f⟩ := exists_ne_zero_of_sum_ne_zero e
  have ⟨⟨v, q, f⟩, u, p, g⟩ := (mul_ne_zero_iff.1 f).imp exists_besselU_of_phase_ne_zero
    (exists_besselU_of_phase_ne_zero ∘ star_ne_zero.1)
  ⟨_, inv_mem p, _,
    inv_mem q, by simpa using mul_mem (unitaryLevel_le_unitaryLevel_one g) (Z.2.2 c.out.2),
    by simpa using unitaryLevel_one_le_normalizer (Z.2.2 c.out⁻¹.2) (mul_mem (inv_mem g) f)⟩

lemma Level.IntermediateGroup.isOpen (Z : F.IntermediateGroup) : Z.1.IsOpen :=
  isOpen_mono Z.2.1 unitaryLevel_open_compact.1

variable (Z : F.IntermediateGroup) [h : IsStdLevel F] {j K : ℕ} (r t) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ :
  Gauge F} (hj : j ≤ 𝔰.ϱ) (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

namespace IntegralPlace.IsStdLevel

lemma floorZeroForm_on_congGroup : ∫⁻ x in F.congGroup, ‖∫ y in Z, phase F.g (y * x * y⁻¹)
  ∂F.groupMeasure‖ₑ ^ 2 ∂F.groupMeasure = F.groupMeasure Z ^ 2 * F.groupMeasure F.congGroup := by
  rw [setLIntegral_congr_fun measurableSet_unitaryLevel fun x e ↦ by rw [setIntegral_congr_fun
                            Z.isOpen.measurableSet fun y a ↦
    phase_eq (one_mem _) (by simpa using unitaryLevel_one_le_normalizer (Z.2.2 a) e)]]
  simp [Measure.real, ← ofReal_norm, groupMeasure_ne_top Z.2.2]

lemma isCut_besselVector : F.IsCut Z.besselVector :=
  ⟨⟨⟨by fun_prop [IntermediateGroup.besselVector], _, fun x ↦ by
    grw [EuclideanSpace.norm_eq, IntermediateGroup.besselVector, norm_phase_le_one]⟩, by simp_all
  [IntermediateGroup.besselVector, phase_besselU_mul, PiLp.ext_iff]⟩, fun e ↦
  (exists_of_inner_besselVector_ne_zero Z (inner_self_ne_zero.2 e)).imp (by simp_all [h.box_eq])⟩

/-- For a standard level F, if the finite Bessel vector at x is not orthogonal to that at some
z, then for all a, y the set `Level.floorValues` a x y contains a unit c of A lying in R and
has volume at most md(c). -/
lemma exists_unit_mem_floorValues a {z} y (e : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0) : ∃ c :
    Aˣ, c.1 ∈ R ∧ ↑c ∈ F.floorValues a x y ∧ volume (F.floorValues a x y) ≤ P.md c := by
  let X := fromRows x⁻¹.1.1 (F.g⁻¹.1 • (x⁻¹.1.1 - (x * y)⁻¹.1.1)); let i : 𝔰.BesselIndex := eStar a
  obtain ⟨⟨u, hu, -, -, hx, -⟩, b, t, I, L, l, k⟩ := exists_of_inner_besselVector_ne_zero Z e,
    valPair.exists_isPrimitiveMatrix_mul (X := X) ⟨fromCols x.1 0, by simp [X]⟩ FI.level
  have z c (l : c < a) : b.1.col i (eStar c) = 0 := t (by simp [FI.level, i]; omega)
  have r w (z : ∀ c < a, w (eStar c) = 0) : (b⁻¹.1 *ᵥ w) i = _ :=
    Fintype.sum_eq_single i fun x n ↦ by
    by_cases l : FI.level x < FI.level i; simp [blockTriangular_inv_of_blockTriangular t l]
    obtain c | c | c := x <;> simp [FI.level, i] at l n <;> first | omega | rw [z, mul_zero]; omega
  let c := Units.mkOfMulEqOne _ _ ((r _ z).symm.trans (congr($b.inv_mul i i).trans (by simp)))
  use c⁻¹, (unitriGroup_mulVec_dual (mem_unitriGroup_of_mem_besselU hu) a.2 z).subst
    (by simpa using! (hx.1.isIntMatrix.mul (N := x⁻¹.1.1 * b.1) (I <| .inl ·) i i)), ⟨_,
    ⟨by simpa [h.box_eq, X, sub_mul, -mul_assoc] using! (I · i), z⟩, rfl⟩, md_inv c ▸
    volume_setOf_mul_mem c ▸ measure_mono fun _ ⟨w, ⟨j, n⟩, e⟩ ↦ e ▸ (r w n).subst (motive := (·
    ∈ R)) (by simpa [← inv_eq_left_inv ((L.mul_assoc ..).trans k)] using (l.mulVec (v := X *ᵥ
    w) (by simpa [h.box_eq, X] using j) i))

include ht

/-- The bottom value: for a standard level, a group Z between K(g) and the integral group, and t
+ 10¹⁰(ϱ+1)⁴ ≤ |κ|, ϰ(Z) ≤ M(Z)·M(K(g))·(M(Z) + vol(R∖R^×)^(t+1)·2^(−ϱ−1)), with ϰ =
`Level.floorZeroForm`. -/
lemma floorZeroForm_le_main_term_oai : F.floorZeroForm Z ≤ F.groupMeasure Z * F.groupMeasure
  F.congGroup * (F.groupMeasure Z + volume (P.R \ P.intUnits) ^ (t + 1) * 2⁻¹ ^ 𝔰.n) := by
  let Γ := h.gauge; have H : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have k := Γ.isPairingKernel_self (isCut_besselVector Z) 0; let e :=
    min (volume (P.R \ P.intUnits)) 2⁻¹
  have h_meas : MeasurableSet (SetLike.coe F.congGroup) := measurableSet_unitaryLevel
  grw [floorZeroForm, ← lintegral_add_compl _ h_meas,
    floorZeroForm_on_congGroup, (enorm_integral_phase_eq_upperPairing Z).le,
    k.enorm_upperPairing_le, (mul_pow ..).le]
  with_unfolding_all grw +useKAbstract [lintegral_mul_const' _ _ (by simp), ← lintegral_indicator
    h_meas.compl, (one_mul (lintegral ..)).ge.trans
    (lintegral_shells_le Z (t + 1 + (𝔰.n + 10 ^ 9 * 𝔰.n ^ 4)) bot_le (by lia) (.refl Γ) ⟨H,
    H, by simp⟩ (indicator_apply_le ?_) fun _ x hx ↦ ?_), inf_le_right, IntermediateGroup.massRatio,
    mul_right_comm (e ^ _), mul_assoc, ENNReal.div_mul_cancel (by simp)
    (by simp), pow_add e, pow_le_pow_left' inf_le_left, pow_le_pow_left' inf_le_right]
  simp [Γ, pow_add, ← mul_pow, ENNReal.inv_mul_cancel]; ring_nf; rfl
  simp [formMajorant, descConv, sq]
  by_cases n : x ∈ F.congGroup; simp_all
  have M {y} : F.IsNear 0 y := ⟨y⁻¹, by simp [h.box_eq]⟩
  have C := Γ.pivotModulus_sq_le_of_capped (g := 1) (ε := e) k hx fun _ _ a ↦ by_contra fun b ↦
    n (h.integral_data.1.mem_unitaryLevel h.integral_data.2.2.1 (by simpa [Γ] using!
    (Γ.hasMatSize_sub_one_of_floorValues Γ bot_le H H (by simp) (exists_close_of_inner_ne_zero Z
    (by simp_all)) M M fun i l ↦ (exists_unit_mem_floorValues Z i x a).imp fun u k ↦
    ⟨k.2.1, by_contra fun m ↦ b ⟨i, l, k.2.2.trans (le_min (md_le_volume fun r a ↦
    ⟨mul_mem k.1 a, fun ⟨_, v, b, e⟩ ↦ m (by simp [Γ]; grind [mul_mem a b, Units.mul_inv])⟩)
    ((exists_ideal_cardQuot_eq u k.1).elim fun I ⟨a, b, e⟩ ↦ by simpa [le_inv_iff_le_inv, ← e,
    Nat.two_le_iff, a] using (m <| by simpa [·, Γ] using congr(1 ∈ $b))))⟩⟩)))
  simp_all [descConv, Gauge.selfNormProduct, Level.selfNorm, floorWeight, ← pow_mul Γ.Λ]
  grw [C, (by lia : 10000 * _ ≤ 1500000 * 𝔰.n ^ 3)] <;> ring_nf <;> simp

end IntegralPlace.IsStdLevel

end

end GRHLean
end

theorem solution : type_of% @GRHLean.IntegralPlace.IsStdLevel.floorZeroForm_le_main_term_oai := @GRHLean.IntegralPlace.IsStdLevel.floorZeroForm_le_main_term_oai
