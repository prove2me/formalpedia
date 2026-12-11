-- Prove2me | solution 1 for GRHPack.Lift.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T20:24:38.899184+00:00
-- url     : https://prove2.me/submissions/336280ae-3fa8-4b16-a609-c68953367a17

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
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
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Semisimple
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
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Instances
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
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
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Rify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_0c.hex_53.Def_GRHPackT079
import Theorems.hex_b1.hex_b4.Thm_GRHPack_DescendsOnCoset_induce
import Theorems.hex_4f.hex_69.Thm_GRHPack_classInner_evalGL_prod
import Theorems.hex_1c.hex_4c.Thm_GRHPack_exists_isRootChoice_GL
import Theorems.hex_e0.hex_2d.Thm_GRHPack_induceClassFn_mem_virtualChars

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.General.Groups.VirtualCharacters
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of group theory (textbook or folklore).

This file: Basic properties of characters and virtual characters of finite groups. -/

open _root_.ComplexConjugate _root_.Submodule _root_.AddChar _root_.GRHPack.LinearMap _root_.LinearMap _root_.IsMulCommutative _root_.Classical _root_.GRHPack.Finset _root_.Finset Fint _root_.GRHPack.Subgroup _root_.Subgroup
variable {S} [CommSemiring S] [Algebra S ℂ] {G} [Group G] {χ ψ f : G → ℂ}

variable [Finite G] (h : IsChar χ) (v : f ∈ _root_.GRHPack.virtualChars S G) {H} [Group H]
include h

section

omit [Finite G]

lemma IsChar.comp (p : H →* G) : IsChar (χ ∘ p) := h.imp' (.of <| ·.ρ.comp p) (by aesop)

lemma IsChar.isClassFunction : IsClassFunction χ := h.rec (by aesop)

end

include v

omit h

omit [Finite G] in
lemma comp_mem_virtualChars [Finite H] (p : H →* G) : f ∘ p ∈ virtualChars S H :=
  mapsTo_span (f := funLeft ..) (fun _ ↦ (·.comp p)) v

omit [Finite G] in
lemma isClassFunction_of_mem_virtualChars : IsClassFunction f := by induction v using
  span_induction <;> simp_all [IsChar.isClassFunction]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.LocalGL.Shintani.LabelCharacters
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.IsPullbackVia _root_.GRHPack.Kf.map_apply _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Shintani descent for GL_n(F_q), with the lift named (known result; see
Lib.LocalGL.Shintani.ShintaniLifting).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Shintani norm via `IsRootChoice`: descent keeps inner products, commutes with induction;
extension. Frobenius reciprocity for parabolic induction from several diagonal blocks. Shintani
lifts for GL_n: definition, stability under parabolic induction and pointwise operations.
Torus-induced character lifts to the semidirect product; Brauer lift has a virtual lift. Green's
characters with squarefree labels are orthonormal irreducible characters of GL_r(F_q). -/

section

open _root_.GRHPack.Finset _root_.Finset _root_.Function _root_.GRHPack.Subgroup _root_.Subgroup _root_.ComplexConjugate Fint _root_.SemidirectProduct _root_.AddMonoidAlgebra _root_.ZMod
variable {E E' Γ G G'} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E] [Finite E']
  [Finite Γ] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

variable {π σ} {j : G →* E} {r ρ h g α Y} (R : IsRootChoice π σ j r)

attribute [local simp] classInner mul_sum sum_mul Fintype.sum_prod_type Semiconj mem_centralizer_iff

attribute [-simp] mk_eq_inl_mul_inr

include R

attribute [local grind] _root_.GRHPack.IsRootChoice
omit [Finite E] [Finite Γ] [Finite G] in
lemma IsRootChoice.restrict_subgroup H {H₀} (c : comap j H = H₀) (m : ∀ γ ∈ H₀, r γ ∈ H) :
  IsRootChoice (G := H₀) (π.comp H.subtype) σ (j.restrict c.ge) (⟨_, m _ ·.2⟩) := by constructor <;>
  simp [Injective, ← c, ← SetLike.coe_eq_coe, MonoidHom.restrict] <;> grind [j.mem_range]

omit R

open _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Hall _root_.Matrix.GeneralLinearGroup _root_.Fintype _root_.Equiv _root_.Submodule
variable {k m n ι} [Field k] [Fintype m] [Fintype n] [LinearOrder ι] (b : n → ι)
  (F : ι → Hall k)

lemma simClassOf_submatrix (e : m ≃ n) (M : Matrix n n k) : simClassOf (M.submatrix e e).toLin' =
  simClassOf M.toLin' := simClassOf_eq_of_equiv (.piCongrLeft' _ _ e)

variable (k k' Z : Type*) {k₀} {R : _} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} (n : _) [Fintype n]

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (F F' n)

variable {Φ Z F F' n}

/-- If (F, F') is a lift with coefficients in Z, then for every finite index set n some
Z-combination of characters of GL_n(k')⋊Gal(k'/k) descends (`DescendsTo`) to F over k and to F'
over k'. -/
lemma Lift.exists_descendsTo [Finite k']
    (h : Lift Z F F') n [Fintype n] : HasCommonLift Z F F' n := (h _).rec
  fun _ ⟨v, l⟩ ↦ ⟨_, comp_mem_virtualChars v (SemidirectProduct.map (reindexGL (equivFin
  n)).toMonoidHom (.id _) (by tauto)), by apply l.imp <;> exact fun l σ s _ γ a b ↦ .trans (l σ s _
  (reindexGL _ γ) a (by rw [← map_pow, b]; rfl)) (congrArg _ (simClassOf_submatrix ..))⟩

attribute [local simp] DescendsTo DescendsOnCoset Hall.evalGL HasCommonLift

variable [Finite k']

/-- Lifting is multiplicative: if F lifts to F' and G lifts to G' with coefficients in Z
(`Lift`), then the parabolic-induction product F * G lifts to F' * G'. -/
lemma Lift.mul_oai [Finite k]
    (h : Lift Z F F') (h' : Lift Z G G') : Lift Z (F * G) (F' * G') := fun m ↦ by
  choose Φ v e f using fun i n (_ : Fintype n) ↦
    (i.rec h' h : Lift Z (cond i F G) (cond i F' G')).exists_descendsTo n
  refine ⟨∑ a ≤ m, induceClassFn rightHom (Subgroup.subtype ⟨⟨⟨left ⁻¹' (parabolic (decide <| ·.1 <
  a)).carrier, @fun x ↦ (·.mul <| ·.map x.2)⟩, by simp⟩, @fun x ↦ .map x.2⁻¹ ∘ (parabolic _).2⟩)
  (∏ i, _ ∘ MonoidHom.mk' (fun ⟨s, h⟩ ↦ ⟨blockHom _ i ⟨_, h⟩, s.2⟩) fun x y ↦ congrArg₂ _ ((blockHom
  ..).2 ⟨_, _⟩ ⟨_, y.2.map x.1.2⟩) rfl), sum_mem fun a _ ↦
    induceClassFn_mem_virtualChars (⟨⟨inr ·, (parabolic _).1.2⟩,
  rfl⟩) (prod_mem fun i _ ↦ comp_mem_virtualChars (v i _ _) _), ?_, ?_⟩ <;> intro σ s t γ p w <;>
  rw [Finset.sum_apply, funext fun a ↦ have ⟨_, R, B⟩ := exists_isRootChoice_GL s
    DescendsOnCoset.induce R (isClassFunction_of_mem_virtualChars (prod_mem fun i _ ↦
      comp_mem_virtualChars (v i _ _) _)) _ (by tauto) (R.restrict_subgroup _ (by
  ext; simp [parabolic, BlockTriangular]) (B (blockTriangularSubalgebra ..) · ∘ .map _))
      (fun _ _ p w ↦ by simp_rw [Finset.prod_apply]; congr!; apply_rules; rw [← map_pow, w]; rfl)
      evalGL_conj (classInner_evalGL_prod
  _ _ (by grind)) t γ p w] <;> simp +contextual [mul_simClassOf, -not_lt, -mul_ite, -Nat.not_lt,
    sum_comm, card_fin_lt_of_le ∘ mem_Iic.1, finrank_quotient, (finrank_le _).trans]

end

end GRHPack
theorem solution.{u_1, u_2, u_3} : type_of% @GRHPack.Lift.mul_oai.{u_1, u_2, u_3} := @GRHPack.Lift.mul_oai.{u_1, u_2, u_3}
