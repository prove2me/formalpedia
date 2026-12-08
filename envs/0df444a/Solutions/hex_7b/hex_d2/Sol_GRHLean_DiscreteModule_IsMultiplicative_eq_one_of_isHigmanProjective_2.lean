-- Prove2me | solution 2 for GRHLean.DiscreteModule.IsMultiplicative.eq_one_of_isHigmanProjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T09:18:14.857825+00:00
-- url     : https://prove2.me/submissions/cb7c5d4d-16bb-44a4-8ffe-127039f3cdeb

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Instances.AddCircle.Defs
import Definitions.hex_7c.hex_7d.Def_GRHLeanT060
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377
import Theorems.hex_18.hex_e3.Thm_GRHLean_DiscreteModule_IsShortExact_restrictAlong
import Theorems.hex_cc.hex_b0.Thm_GRHLean_DiscreteModule_devissage_induction
import Theorems.hex_20.hex_d0.Thm_GRHLean_DiscreteModule_exists_permModule_isHigmanProjective

-- Compact edition of the Lean proof of GRH for Dirichlet L-functions (lsernau/grh-lean @72fead1, grh-compact;
-- Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), as ported to Prove2Me by @dbenbenn.
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE
-- Readable route: the original proof with its hidden local lemmas replaced by imports of their own nodes.

section
-- module Solutions.GRHLean.Lib.ClassField.GaloisCohomology.DiscreteUnits
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
Additive notation for the multiplicative group of the algebraic closure. -/

open _root_.Quotient _root_.AddMonoidHom _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.Classical _root_.Function _root_.MulAction _root_.GRHLean.QZ _root_.ZMod

variable {ℓ r k : ℕ} (R Γ : Type) [CommRing R] [Group Γ] [TopologicalSpace Γ]

variable {G} [Group G] {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (M A :
  DiscreteModule R Γ)

namespace DiscreteModule

variable (U : Subgroup Γ) {M N P : DiscreteModule R Γ}

end DiscreteModule

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Cartan.ProjectiveModules
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_decompGroup _root_.GRHLean.isClosed_inertiaGroup _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.mulActionSubgroupSelf _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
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

variable (R l U) [IsTopologicalGroup G] [CompactSpace G] (w : ∀ g, ⁅z, g⁆ ∈ U) (h : ∀ {A B D ι π}
  (s : IsShortExact ι π) c, φ B c = φ A (c.of_isShortExact s).1 * φ D (c.of_isShortExact s).2) (c :
  A.FiniteKilledFixedInj l U z 1) (k : ∀ {B} c, B.IsHigmanProjective U → φ B c = 1)

/-- Let f, from finite Δ-sets (Δ finite) to ℚ≥0, be 1 on empty sets, with f(Y) = f(Y − Δy)
f(Δ/Stab y). If X has a fixed point and f(X × Δ/K) = 1 for all subgroups K, then f(Δ/K) = 1
for all K. -/
lemma eq_one_of_prod_quotient.{u, v} (Δ : Type (max u v)) {X : Type v} [Group Δ] [Finite Δ]
  [Finite X] [MulAction Δ X] (f : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], ℚ≥0)
  (x : fixedPoints Δ X) (h : ∀ Y
  [Finite Y] [MulAction Δ Y], (IsEmpty Y → f Y = 1) ∧ ∀ y : Y, f Y = f ↥(SubMulAction.mk (orbit Δ y)
  (mem_orbit_of_mem_orbit ·))ᶜ * f (Δ ⧸ stabilizer Δ y)) (H : ∀ K : Subgroup Δ, f (X × Δ ⧸ K) = 1) :
  ∀ K : Subgroup Δ, f (Δ ⧸ K) = 1 := WellFoundedLT.fix fun K ih ↦ by
  rw [← pow_eq_one_iff_left, ← H, (h (X × Δ ⧸ K)).2 (x, ⟦1⟧), pow_succ, (by aesop :
  stabilizer Δ _ = K), ← (((measure _).2.fix fun Y r _ _ p ↦ (isEmpty_or_nonempty Y).elim
  (fun _ ↦ by simp [h]) fun ⟨y⟩ ↦ (p
  y).exists_rep.rec fun g e ↦ (h _).2 (g⁻¹ • y) ▸ mul_mem (r _ (card_subtype_lt (by tauto)) ⟨(p ·),
  by simp⟩) ((eq_or_lt_of_le (b := K) fun _ a ↦ by simpa [← e] using congr(p $a)).elim (· ▸
  mem_powers _) (by simp [ih, ·])) : ∀ Y [Finite Y] [MulAction Δ Y], (Y →[Δ] Δ ⧸ K) → f Y ∈ powers
  (f (Δ ⧸ K))) (Subtype _) ⟨(·.1.2), by simp⟩).choose_spec]; simp

include h k w

/-- Let l be prime, U open normal in the compact group G, z central modulo U, and φ, with values in
ℚ≥0, multiplicative in short exact sequences of finite l-torsion modules fixed by U on which z − 1
is injective. If φ = 1 on those with Higman's property, then φ = 1 on all.

Known result: The Cartan map has finite cokernel; Higman's criterion. -/
lemma IsMultiplicative.eq_one_of_isHigmanProjective_oai :
  φ A c = 1 := have ⟨S, _, P⟩ := exists_permModule_isHigmanProjective R l U w; by
    have I {A B a b} (u : (ρ A).Equiv (ρ B)) : φ A a = φ B b := by simp [@h (of (V := Unit)
      1) _ _ 0 _ ⟨by tauto, by aesop_cat, u.surjective⟩, k _ ⟨0, _⟩]
    let Δ := _ ⧸ S
    let Λ := AddMonoidHom.mk' _ (@sum_add_distrib Δ (ZMod l) univ _)
    let := @arrowAction Δ
    let act e := (Λ.fiberEquivKer e).symm.mulAction Δ (β := SubMulAction.mk _ fun g a ↦
      (sum_comp (.mulLeft g⁻¹) (a ·)).trans)
    let := act 0
    obtain ⟨⟨⟩, _⟩ := PSigma.mk _ (discreteTopology_bot (Perm Λ.ker)), @Unique.mk' (Δ ⧸ ⊤) _
      subsingleton_quotient_top
    let H : Subgroup (G × Perm Λ.ker) := ⟨⟨⟨{p | ∀ y z, (p.2 y).1 - p.2 z = (p.1 : Δ) • (y -
      z)}, by simp_all [-Subtype.forall]⟩, by simp⟩, (by simp [eq_inv_smul_iff, ← · _])⟩
    let s e : G →ₜ* H := .mk (.mk' (fun g ↦ ⟨(g, (act e).toPerm ↑↑g), fun _ _ ↦
      by (repeat erw [add_sub_add_left_eq_sub]); rfl⟩) (by simp [← toPermHom_apply]))
    have tw e B a : ∀ b, φ (restrictAlong B (s 0)) a = φ (restrictAlong B (s e)) b :=
      devissage_induction (z := 1) (m := 0) l.pow_one
      ((MonoidHom.fst ..).domRestrict H).ker ⊥ (fun g (a : g.1.1 = 1) ↦ ⟨1, by
      ext <;> simp [a, congr($(ext (g := .addLeft (g.1.2 0)) (by simpa [a, Subtype.ext_iff,
        sub_eq_iff_eq_add'] using (g.2 · 0))) ^ l)]⟩) (fun B _ t _ _ ↦ I (.mk 1 fun g ↦ B.ρ.eq_iff.2
      (LinearMap.ext (t.2.2.1 _ (inv_mul_cancel g))))) (fun S ↦ by simp_all [h (S.restrictAlong _),
      FiniteKilledFixedInj.of_isShortExact (S.restrictAlong _)]) B (a.imp_right (by simp; tauto)) a
    exact .trans (I (.mk (.symm (.funUnique ..)) (by tauto))) (eq_one_of_prod_quotient Δ (fun Y ↦
      φ _ (P c Y).1) ⟨0, fun _ ↦ one_smul Δ 0⟩ (fun Y ↦ ⟨fun _ ↦ k _ ⟨0, by simp [funext_iff]⟩,
      fun y ↦ let E := .funCongrLeft R A (((orbitEquivQuotientStabilizer ..).symm.sumCongr
      (.refl _)).trans (sumCompl _)) ≪≫ₗ .sumArrowLequivProdArrow ..; @h _ _ _ ⟨_, by
      intro; ext _ _ x; by_cases orbit Δ x = orbit Δ y <;> simp [← orbit_eq_iff, *]; rfl⟩ ⟨_, by
      simp [DFunLike.ext_iff, funext_iff, forall_mk]⟩
        ⟨E.symm.injective.comp LinearMap.inr_injective,
      (E.conj_symm_exact_iff_exact ..).2 .inr_fst, Prod.fst_surjective.comp E.surjective⟩ _⟩)
      (fun K ↦ have C e := @P _ (P c _).1 _ _ (act e); .trans (I (b := (C 0).1) (.mk (.curry ..)
      (by tauto))) ((tw _ ((permModule ..).restrictTo H) _ _).trans (k (C _).1 ((C (Pi.single 1
        1)).2 (·.1 1 + 1) fun ⟨_, _⟩ ↦ by (repeat erw [sum_add_distrib]); simpa [Δ])))) ⊤)

end DiscreteModule
end GRHLean
end

theorem solution : type_of% @GRHLean.DiscreteModule.IsMultiplicative.eq_one_of_isHigmanProjective_oai := @GRHLean.DiscreteModule.IsMultiplicative.eq_one_of_isHigmanProjective_oai
