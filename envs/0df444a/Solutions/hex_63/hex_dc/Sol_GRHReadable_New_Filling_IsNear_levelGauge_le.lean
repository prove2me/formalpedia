-- Prove2me | solution 1 for GRHReadable.New.Filling.IsNear.levelGauge_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:54:02.477787+00:00
-- url     : https://prove2.me/submissions/db485faf-f2d0-4f9c-ae8f-cf849020a913

import Mathlib
import Definitions.hex_f0.hex_71.Def_GRHReadableT113
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Theorems.hex_ce.hex_ba.Thm_GRHReadable_New_Filling_maxGauge_pos

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

variable [DecidableEq n]

lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M :=
  ⟨Pi.single j 1, single_mem_intVectors j, by simp⟩

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

/-!
## Units along non-unital ring maps and invertible matrices from spanning sets

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
`New.exists_GL_col_mem_of_span` picks the columns of an invertible matrix from a spanning set.
-/

/-! ## Haar pushforwards and the modulus of a matrix -/

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open _root_.Units _root_.GRHReadable.AddSubgroup _root_.AddSubgroup
open scoped _root_.Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

/-! ### The generalised index for an adelic pair -/

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

/-! ### Indices of lattices -/

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] in
/-- The lattice `colLattice R M` spanned by the columns of an invertible matrix `M` is the image
under `M` of the lattice `intVectors R n` of vectors with entries in `R`. -/
lemma toAddSubgroup_colLattice (M : GL n A) :
    (colLattice R M.val).toAddSubgroup = M • (intVectors R n).toAddSubgroup := rfl

/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open, and let `M` be invertible
over `A`. Let `L = colLattice R M` be the `R`-span of the columns of `M` and `L₀ = intVectors R n`
the lattice of vectors with entries in `R`. Then the quotient of the indices
`submoduleIndex L L₀ = [L₀ : L ∩ L₀]` and `submoduleIndex L₀ L = [L : L ∩ L₀]` is
`genIndex (det M)`, the inverse of the factor by which `det M` scales Haar measure on `A`. -/
lemma submoduleIndex_colLattice_div [hR : IsAdelic R] {M : GL n A} :
    (submoduleIndex (colLattice R M.val) (intVectors R n) : ℝ) /
        (submoduleIndex (intVectors R n) (colLattice R M.val) : ℝ) =
      genIndex M.val.det := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  rw [submoduleIndex, submoduleIndex, toAddSubgroup_colLattice,
    ← inv_distribHaarChar_GL_eq_genIndex_det h_open h_compact hR.isValuationPair]
  exact (inv_distribHaarChar_eq_relIndex_div (intVectors R n).toAddSubgroup
    (isOpen_intVectors h_open) (isCompact_pi_infinite fun _ ↦ h_compact) M).symm

end New

end GeneralisedIndex
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

omit [StarRing A] in
/-- Cramer's rule for the last basis vector: for an `(m + 1) × (m + 1)` matrix `Z` over a
commutative ring, some `y` has `Z y = det Z` times the last basis vector, and the last coordinate
of `y` is the leading `m × m` minor of `Z`. -/
lemma exists_mulVec_eq_single_det {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    ∃ y : Fin (m + 1) → A,
      Z *ᵥ y = Pi.single (last m) Z.det ∧ y (last m) = leadingMinor Z (last m).castSucc := by
  -- Take the last column of the adjugate; its last entry is the cofactor of the corner entry.
  refine ⟨Z.adjugate.col (last m), funext fun i ↦ ?_, ?_⟩
  · change (Z * Z.adjugate) i (last m) = (Pi.single (last m) Z.det : Fin (m + 1) → A) i
    simp [mul_adjugate, Matrix.one_apply, Pi.single_apply]
  · change Z.adjugate (last m) (last m) = (Z.submatrix castSucc castSucc).det
    simp [adjugate_fin_succ_eq_det_submatrix]

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.LatticeCovolumes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, if `E` contains a
  primitive 5040th root of unity.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

section LatticeComplement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

/-! ### Indices under a linear map and divisibility -/

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in
/-- If `P` maps `D` into `K` and `K'` lies in `P M + K`, then the index of `K` in `K'` divides the
index of `D` in `M` (indices in the sense of `New.submoduleIndex`). -/
lemma Filling.submoduleIndex_dvd_of_le (hD : D ≤ K.comap P) (hK' : K' ≤ M.map P ⊔ K) :
    submoduleIndex K K' ∣ submoduleIndex D M := by
  -- The index of `K` in `K'` divides the index of `K` in `M.map P ⊔ K`, which is the index of
  -- `K.comap P` in `M`; that divides the index of `D ≤ K.comap P` in `M`.
  calc submoduleIndex K K'
    _ ∣ submoduleIndex K (M.map P ⊔ K) := by
      rw [submoduleIndex, ← relIndex_addSubgroupOf (toAddSubgroup_mono hK')]
      exact relIndex_dvd_index_of_normal _ _
    _ ∣ (AddSubgroup.comap (P : (τ → A) →+ σ → A) K.toAddSubgroup).relIndex M.toAddSubgroup := by
      simp [submoduleIndex, sup_toAddSubgroup, map_toAddSubgroup, ← relIndex_comap]
    _ ∣ submoduleIndex D M := relIndex_dvd_of_le_left _ (toAddSubgroup_mono hD)

lemma ne_zero_and_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : a ≠ 0 ∧ a ≤ b :=
  ⟨ne_zero_of_dvd_ne_zero hb hab, Nat.le_of_dvd hb.pos hab⟩

/-! ### Orthogonal complements over a commutative ring -/

omit [DecidableEq π] in
/-- If `P * Q = 1`, `P * n = 0` and `l * n = 1`, then the matrix with row blocks `P` and
`l - l * Q * P` is a left inverse of the matrix with column blocks `Q` and `n`. -/
lemma fromRows_mul_fromCols_eq_one {P : Matrix σ π A} {Q : Matrix π σ A} {n : Matrix π τ A}
    {l : Matrix τ π A} (hPQ : P * Q = 1) (hPn : P * n = 0) (hln : l * n = 1) :
    fromRows P (l - l * Q * P) * fromCols Q n = 1 := by
  simp [← fromBlocks_one, hPQ, hPn, hln, Matrix.mul_assoc, sub_eq_add_neg, Matrix.add_mul]

/-- Let `J` be hermitian and invertible, and let `F` and `n` be left invertible, with the columns of
`F` orthogonal to those of `n` for `J` and as many columns in all as `J` has rows. Then a vector
orthogonal to the columns of `n` is a combination of the columns of `F`. -/
lemma exists_mulVec_eq_of_orthogonal [Fintype τ] [StarRing A] {J : GL π A} {F : Matrix π σ A}
    {n : Matrix π τ A} (h_herm : J.valᴴ = J.val) (hF : HasLeftInv F) (hn : HasLeftInv n)
    (hFn : Fᴴ * J.val * n = 0) (hπ : card π = card σ + card τ) {v : π → A}
    (hv : nᴴ *ᵥ J.val *ᵥ v = 0) :
    ∃ w : σ → A, F *ᵥ w = v := by
  -- With `r * F = 1`, `P = Fᴴ * J` and `Q = J⁻¹ * rᴴ`, the square matrix `B = (Q | n)` has a left,
  -- hence two-sided, inverse `B'` with upper block `P`.
  obtain ⟨r, hrF⟩ := hF
  obtain ⟨l, hln⟩ := hn
  let P : Matrix σ π A := Fᴴ * J.val
  let Q : Matrix π σ A := J⁻¹.val * rᴴ
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrF
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_right : B * B' = 1 := (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2
    (fromRows_mul_fromCols_eq_one hPQ hFn hln)
  -- Apply the adjoint of `h_right` for `J` to `v`: the terms through `nᴴ * J` vanish.
  have h_apply : (J⁻¹.val * (B * B')ᴴ * J.val) *ᵥ v = v := by simp [h_right]
  refine ⟨Qᴴ *ᵥ J.val *ᵥ v, ?_⟩
  simpa [← mulVec_mulVec, B, B', P, Q, h_herm, hv, Matrix.mul_assoc, fromCols_mul_fromRows,
    Matrix.mul_add, add_mulVec, neg_mulVec, sub_eq_add_neg] using h_apply

variable [Fintype τ]

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include ad

/-! ### Determinants, saturation and orthogonal complements -/

/-- Replacing the form `H` by `Jᴴ * H * J` multiplies the generalised index of its determinant by
the square of that of `det J` (`genIndex` is the inverse Haar modulus on units, `0` elsewhere). -/
lemma genIndex_det_conj [PolishSpace A] :
    genIndex (Jᴴ * H * J).det = genIndex H.det * genIndex J.det ^ 2 := by
  simp [field]

/-- If `n` and `l` are integral and inverse to each other, the Gram matrix `nᴴ * H * n` of `H` in
the basis `n` has a determinant of the same generalised index as `det H`. -/
lemma genIndex_det_conj_of_isIntMatrix [PolishSpace A] (hn : IsIntMatrix R n) (hl : IsIntMatrix R l)
    (hln : l * n = 1) (hnl : n * l = 1) :
    genIndex H.det = genIndex (nᴴ * H * n).det := by
  -- `n * nᴴ` is integral with the integral inverse `lᴴ * l`, so its determinant has `genIndex = 1`.
  have h_inv : lᴴ * l * (n * nᴴ) = 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc l n, hln, ← conjTranspose_mul, hnl]
  obtain ⟨u, hu, hu_eq⟩ : ∃ u ∈ intGL π R, u.val = n * nᴴ := isPrimitiveMatrix_iff.1
    ⟨hn.mul hn.conjTranspose, lᴴ * l, hl.conjTranspose.mul hl, h_inv⟩
  have h_det : (nᴴ * H * n).det = u.1.det * H.det := by
    rw [← det_comm' hnl hln, ← Matrix.mul_assoc, ← hu_eq, det_mul]
  simp [h_det, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- A left invertible matrix whose columns fall into two blocks becomes primitive after
multiplication by a block upper triangular matrix with invertible diagonal blocks. -/
lemma exists_isPrimitiveMatrix_mul_fromBlocks (m : Matrix π (σ ⊕ τ) A) (hm : HasLeftInv m) :
    ∃ᵉ (a : GL σ A) (e : GL τ A) (z : Matrix σ τ A),
      IsPrimitiveMatrix R (m * fromBlocks a.val z 0 e.val) := by
  -- Some `b`, block triangular for the weight 0 on `σ` and 1 on `τ`, makes `m * b` primitive.
  obtain ⟨b, hb_tri, hb_prim⟩ := ad.isValuationPair.exists_isPrimitiveMatrix_mul hm (0 ⊕ᵥ 1)
  have h_lower : b.1.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ hb_tri zero_lt_one
  have h_blocks : fromBlocks b.1.toBlocks₁₁ b.1.toBlocks₁₂ 0 b.1.toBlocks₂₂ = b.1 := by
    rw [← h_lower, fromBlocks_toBlocks]
  -- The diagonal blocks of an invertible block triangular matrix are invertible.
  obtain ⟨h₁, h₂⟩ : IsUnit b.1.toBlocks₁₁ ∧ IsUnit b.1.toBlocks₂₂ := by
    rw [← isUnit_fromBlocks_zero₂₁ (B := b.1.toBlocks₁₂), h_blocks]
    exact b.isUnit
  exact ⟨h₁.unit, h₂.unit, b.1.toBlocks₁₂, by simpa [h_blocks]⟩

omit [DecidableEq π] ad in
/-- If the Gram matrix of the columns `(F | p)` for the form `J`, with `c` added on the diagonal of
the `p` block, has a determinant of nonzero generalised index (that is, a unit determinant), then
`F` has a left inverse over `A`. -/
lemma hasLeftInv_of_genIndex_det_ne_zero [DecidableEq ρ] {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    {p : Matrix π ρ A} {c : Aˣ}
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (h_det : genIndex N.det ≠ 0) : HasLeftInv F := by
  refine ⟨toRows₁ (N⁻¹ * (fromCols F p)ᴴ * J), ?_⟩
  let e : Matrix (σ ⊕ ρ) σ A := fromRows (1 : Matrix σ σ A) (0 : Matrix ρ σ A)
  -- The first block column of `N` is `(F | p)ᴴ * J * F`.
  have h_col : N * e = (fromCols F p)ᴴ * J * F := by
    simp [e, hN, Matrix.add_mul, Matrix.mul_assoc, fromCols_mul_fromRows, fromBlocks_mul_fromRows]
  have h_cancel : N⁻¹ * ((fromCols F p)ᴴ * J * F) = e := by
    rw [← h_col, N.nonsing_inv_mul_cancel_left e (genIndex.apply_ne_zero_iff.1 h_det)]
  -- the definition of `toRows₁` has to unfold, hence `using!`
  simpa [e, ← Matrix.mul_assoc, -fromRows_mul] using! congrArg toRows₁ h_cancel

omit [Fintype π] [DecidableEq π] in
/-- If `F` is integral and the columns of the invertible `a` span `{y | F y integral}`, the index of
`R^σ` in this lattice is the inverse of the generalised index of `det a`. -/
lemma submoduleIndex_intVectors_mul_genIndex_det [PolishSpace A] {a : GL σ A} (hF : IsIntMatrix R F)
    (h_sat : preimageLattice R F = colLattice R a.val) :
    submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.val.det = 1 := by
  have h_le : intVectors R σ ≤ colLattice R a.1 :=
    le_of_le_of_eq (fun v hv ↦ hF.mulVec hv) h_sat
  have h_one : submoduleIndex (colLattice R a.1) (intVectors R σ) = 1 :=
    relIndex_eq_one.2 (toAddSubgroup_mono h_le)
  have h_quot :
      1 / (submoduleIndex (intVectors R σ) (preimageLattice R F) : ℝ) = genIndex a.1.det := by
    simpa [h_one, h_sat] using submoduleIndex_colLattice_div (R := R) (M := a)
  -- the index is nonzero because `genIndex (det a)` is
  have h_pos : 0 < genIndex a.1.det := by simpa using genIndex_pos a.det
  grind

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] ad in
/-- Let `P = (F * a)ᴴ * u` with `u` hermitian and `P * Q = 1`, and let `N` be the Gram matrix of the
columns `(F | p)` for `u` with `c` added on the diagonal of the `p` block. Then the displayed
matrix, one plus a product of a block column and a block row, is `N` between two block triangular
matrices. -/
lemma one_add_fromRows_mul_fromCols_eq [DecidableEq ρ] {u : GL π A} {a : GL σ A}
    {Q : Matrix π σ A} {p : Matrix π ρ A} {c : Aˣ} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    (h_herm : u.1ᴴ = u.1) (hPQ : (F * a.1)ᴴ * u.1 * Q = 1)
    (hN : N = (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)) :
    1 + fromRows ((F * a.1)ᴴ * u.1) (pᴴ * u.1 * (1 - Q * ((F * a.1)ᴴ * u.1))) *
        fromCols (u⁻¹.1 * ((F * a.1)ᴴ * u.1)ᴴ - Q) (c⁻¹ • p) =
      fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) := by
  -- Write both sides as block matrices and compare the four blocks.
  set P : Matrix σ π A := (F * a.1)ᴴ * u.1
  set C : Matrix ρ σ A := -pᴴ * u.1 * Q * a.1ᴴ
  have hN_blocks : N = fromBlocks (Fᴴ * u.1 * F) (Fᴴ * u.1 * p) (pᴴ * u.1 * F)
      (pᴴ * u.1 * p + c • 1) := by
    simp [hN, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromBlocks_add]
  have hPu : u⁻¹.1 * Pᴴ = F * a.1 := by simp [P, h_herm, ← Matrix.mul_assoc]
  have h₁₁ : 1 + P * (u⁻¹.1 * Pᴴ - Q) = a.1ᴴ * (Fᴴ * u.1 * F) * a.1 := by
    rw [hPu, Matrix.mul_sub, hPQ]
    simp [P, Matrix.mul_assoc]
  have h₂₁ : pᴴ * u.1 * (1 - Q * P) * (u⁻¹.1 * Pᴴ - Q) =
      (C * (Fᴴ * u.1 * F) + pᴴ * u.1 * F) * a.1 := by
    have hQ : (1 - Q * P) * Q = 0 := by simp [Matrix.sub_mul, Matrix.mul_assoc, hPQ]
    rw [Matrix.mul_sub, Matrix.mul_assoc _ (1 - Q * P) Q, hQ, hPu]
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_neg_add]
  have h₂₂ : 1 + pᴴ * u.1 * (1 - Q * P) * (c⁻¹ • p) =
      (C * (Fᴴ * u.1 * p) + (pᴴ * u.1 * p + c • 1)) * (c⁻¹ • (1 : Matrix ρ ρ A)) := by
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg, add_assoc,
      add_comm, add_left_comm]
  rw [hN_blocks, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply,
    fromBlocks_multiply, h₁₁, h₂₂, h₂₁]
  simp [P, Matrix.mul_assoc]

variable [PolishSpace A]

/-- Jacobi's identity between the discriminants of a lattice and of its orthogonal complement. Let
`J` be unimodular hermitian, `F` integral and left invertible over `A`, and `n` primitive, with the
columns of `F` orthogonal to those of `n` and as many columns in all as `J` has rows. Take the Gram
matrix of the columns `(F | p)` and add the unit `c` on the diagonal of the `p` block. The
generalised index of its determinant is the product of the generalised index of the determinant on
`n` of the form `J + c⁻¹ J p pᴴ J`, of the square of the index of `R^σ` in `{y | F y integral}`,
and of `genIndex c ^ card ρ`. -/
lemma genIndex_det_orthogonal_mul_submoduleIndex_sq [DecidableEq ρ] {J : Matrix π π A}
    {F : Matrix π σ A} {n : Matrix π τ A} (hJ : IsUnimodular R J) (hF : IsIntMatrix R F)
    (hF_inv : HasLeftInv F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ) :
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1)).det := by
  -- Saturate `F` to a primitive `F * a` with left inverse `r`. With `P = (F * a)ᴴ * J` and
  -- `Q = J⁻¹ * rᴴ`, the integral matrix `B = (Q | n)` has an integral inverse `B'`. Compute the
  -- determinant of one matrix `H` twice: in the basis `B`, and by
  -- `det (1 + X * Y) = det (1 + Y * X)`.
  obtain ⟨a, h_sat, hFa, r, hr, hrFa⟩ := exists_preimageLattice_eq_colLattice (R := R) hF_inv
  obtain ⟨hn_int, l, hl, hln⟩ := hn
  obtain ⟨h_herm, u, hu, rfl⟩ := hJ
  let N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A :=
    (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)
  let P : Matrix σ π A := (F * a.1)ᴴ * u.1
  let Q : Matrix π σ A := u⁻¹.1 * rᴴ
  have hP : IsIntMatrix R P := hFa.conjTranspose.mul hu.isIntMatrix
  have hQ : IsIntMatrix R Q := hu.isIntMatrix_inv.mul hr.conjTranspose
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrFa
  have hPn : P * n = 0 := by simpa [P, Matrix.mul_assoc] using congrArg (a.1ᴴ * ·) hFn
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_left : B' * B = 1 := fromRows_mul_fromCols_eq_one hPQ hPn hln
  have h_right : B * B' = 1 :=
    (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2 h_left
  have hB : IsIntMatrix R B := fun i ↦ Sum.rec (hQ i) (hn_int i)
  have hB' : IsIntMatrix R B' := Sum.rec hP (hl.sub ((hl.mul hQ).mul hP))
  let X : Matrix π (σ ⊕ ρ) A := fromCols (u⁻¹.1 * Pᴴ - Q) (c⁻¹ • p)
  let Y : Matrix (σ ⊕ ρ) π A := fromRows P (pᴴ * u.1 * (1 - Q * P))
  let H : Matrix π π A := u.1 * (1 + X * Y)
  -- In the basis `B`, `H` is block triangular with diagonal blocks `1` and the form on `n`.
  have h_tri : (Bᴴ * H * B).det = (nᴴ * (u.1 + c⁻¹ • (u.1 * p * pᴴ * u.1)) * n).det := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
    simp [B, H, X, Y, hPQ, hPn, ← conjTranspose_mul, Units.smul_def, Matrix.mul_add, sub_eq_add_neg,
      Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.add_mul]
  -- `1 + Y * X` is `N` up to two block triangular factors, of determinants `det aᴴ` and
  -- `det a * c⁻¹ ^ card ρ`.
  have h_swap :
      1 + Y * X = fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) :=
    one_add_fromRows_mul_fromCols_eq h_herm hPQ rfl
  have h_factor : genIndex H.det =
      genIndex N.det * genIndex a.1.det ^ 2 * genIndex c⁻¹.1 ^ card ρ := by
    rw [det_mul, det_one_add_mul_comm, h_swap]
    simp [Units.smul_def, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]
    ring
  -- Equate the two computations of `genIndex H.det` and cancel the factors of `a` and of `c`.
  calc _ = genIndex N.det *
        (submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.1.det) ^ 2 *
          (genIndex c.1 * genIndex c⁻¹.1) ^ card ρ := by
        rw [← h_tri, ← genIndex_det_conj_of_isIntMatrix hB hB' h_left h_right, h_factor]
        ring
    _ = genIndex N.det := by
        rw [submoduleIndex_intVectors_mul_genIndex_det hF h_sat, ← map_mul]
        simp

/-- Jacobi's identity, over `R ⊂ A` modelled on `Ô ⊂ 𝔸_f` (`IsAdelic R`). Let `J` be unimodular
hermitian, `F` integral and `n` primitive, with `Fᴴ J n = 0` and `card π = card σ + card τ`; let `N`
be `(F | p)ᴴ J (F | p)` plus the unit `c` on the diagonal of the `p` block, and let `F` be left
invertible or `genIndex N.det ≠ 0`, where `genIndex a` is the inverse of the Haar-measure scaling
factor of multiplication by `a` (`0` for a non-unit). Then (a) every `u` with `nᴴ J u = 0` equals
`F v` for some `v` over `A`, and (b) `genIndex N.det` is the product of
`genIndex det (nᴴ (J + c⁻¹ J p pᴴ J) n)`, the square of the index of `R^σ` in `{y | F y integral}`,
and `genIndex c ^ card ρ`. -/
lemma Filling.jacobi_perp_discriminant [DecidableEq ρ] {J : Matrix π π A} {F : Matrix π σ A}
    {n : Matrix π τ A} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A} (hJ : IsUnimodular R J)
    (hF : IsIntMatrix R F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ)
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (hFN : HasLeftInv F ∨ genIndex N.det ≠ 0) :
    -- (a)
    (∀ u : π → A, nᴴ *ᵥ J *ᵥ u = 0 → ∃ v : σ → A, F *ᵥ v = u) ∧
    -- (b)
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex N.det := by
  have hF_inv : HasLeftInv F := hFN.elim id (hasLeftInv_of_genIndex_det_ne_zero hN)
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨h_herm, J, -, rfl⟩ := hJ
    obtain ⟨-, l, -, hln⟩ := hn
    exact exists_mulVec_eq_of_orthogonal h_herm hF_inv ⟨l, hln⟩ hFn hπ hu
  · simpa only [hN] using genIndex_det_orthogonal_mul_submoduleIndex_sq hJ hF hF_inv hn hFn hπ p c

end LatticeComplement

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

section Quotient

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Sum

variable {A : Type*} {π σ μ : Type} [CommRing A] [StarRing A] {R : Subring A} [Fintype π]
  [Fintype σ] [Fintype μ] [DecidableEq π] [DecidableEq σ] [DecidableEq μ]

omit [DecidableEq π] in
/-- Orthogonality for a hermitian form `J` is symmetric. -/
lemma orthogonal_symm {J : Matrix π π A} (hJ : Jᴴ = J) {ρ ρ' : Type} {x : Matrix π ρ A}
    {y : Matrix π ρ' A} (h : xᴴ * J * y = 0) : yᴴ * J * x = 0 := by
  rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hJ, ← Matrix.mul_assoc, h]

namespace IsQuotientBasis

variable {J : Matrix π π A} {ι : Matrix π σ A} {B : Matrix π μ A} {q : Matrix μ π A}
  {ρ ρ' : Type} {x : Matrix π ρ A} {y : Matrix π ρ' A}

omit [DecidableEq π] [DecidableEq σ] in
/-- The product of two vectors of `I^⊥` depends only on the class of the second. -/
lemma mul_basis_mul_coord (h : IsQuotientBasis R J ι B q) (hx : xᴴ * J * ι = 0)
    (hy : ιᴴ * J * y = 0) : xᴴ * J * B * (q * y) = xᴴ * J * y := by
  obtain ⟨l, -, hl⟩ := h.exists_eq_add
  conv_rhs => rw [hl hy]
  rw [Matrix.mul_add, ← Matrix.mul_assoc _ ι, hx, Matrix.zero_mul, zero_add, Matrix.mul_assoc _ B]

omit [DecidableEq π] [DecidableEq σ] in
/-- The form `Bᴴ J B` on the quotient is induced by `J`: on the coordinates of the classes of two
vectors of `I^⊥` it takes the value of `J` on the vectors themselves, for hermitian `J`. -/
lemma gram_coord (h : IsQuotientBasis R J ι B q) (hJ : Jᴴ = J) (hx : ιᴴ * J * x = 0)
    (hy : ιᴴ * J * y = 0) : (q * x)ᴴ * (Bᴴ * J * B) * (q * y) = xᴴ * J * y := by
  have h_swap {τ τ' : Type} (s : Matrix π τ A) (t : Matrix π τ' A) :
      (sᴴ * J * t)ᴴ = tᴴ * J * s := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ, Matrix.mul_assoc]
  have hy' : yᴴ * J * ι = 0 := orthogonal_symm hJ hy
  have hB : Bᴴ * J * ι = 0 := orthogonal_symm hJ h.basis_orthogonal
  -- Replace the class of `y` by `y`, transpose, and then replace the class of `x` by `x`.
  calc (q * x)ᴴ * (Bᴴ * J * B) * (q * y)
    _ = (q * x)ᴴ * (Bᴴ * J * y) := by rw [Matrix.mul_assoc, h.mul_basis_mul_coord hB hy]
    _ = (yᴴ * J * B * (q * x))ᴴ := by
      rw [conjTranspose_mul (yᴴ * J * B), h_swap y B]
    _ = (yᴴ * J * x)ᴴ := by rw [h.mul_basis_mul_coord hy' hx]
    _ = xᴴ * J * y := h_swap y x

omit [DecidableEq σ] in
/-- Let `Λ = R^π` carry the form `J`, let the columns of `ι` be a basis of `Λ ∩ I` for an isotropic
space `I`, and let `B` represent a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` (`IsQuotientBasis`). If `R` is
stable under `star` and `J` is unimodular over `R` (hermitian and in GL(R)), then so is the Gram
matrix `Bᴴ J B`. -/
lemma isUnimodular [IsStarStable R] (h : IsQuotientBasis R J ι B q) (hJ : IsUnimodular R J) :
    IsUnimodular R (Bᴴ * J * B) := by
  -- The columns of `D = J⁻¹ qᴴ` are integral, orthogonal to `I` and dual to those of `B`.
  have hJ_int : IsIntMatrix R J := hJ.isIntMatrix
  obtain ⟨h_herm, U, hU, rfl⟩ := hJ
  let D := U⁻¹.val * qᴴ
  have h_products {τ : Type} (s : Matrix π τ A) : sᴴ * U.val * D = (q * s)ᴴ := by
    simp [D, Matrix.mul_assoc]
  have h_dual : ιᴴ * U.val * D = 0 := by rw [h_products, h.coord_mul_isotropic, conjTranspose_zero]
  have h_inv : Bᴴ * U.val * B * (q * D) = 1 := by
    rw [h.mul_basis_mul_coord (orthogonal_symm h_herm h.basis_orthogonal) h_dual, h_products,
      h.coord_mul_basis, conjTranspose_one]
  refine ⟨by simp [h_herm, Matrix.mul_assoc], isPrimitiveMatrix_iff.1 ⟨?_, q * D, ?_, ?_⟩⟩
  · exact (h.isIntMatrix_basis.conjTranspose.mul hJ_int).mul h.isIntMatrix_basis
  · exact h.isIntMatrix_coord.mul
      (IsIntMatrix.mul (mem_intGL.1 hU).2 h.isIntMatrix_coord.conjTranspose)
  · exact mul_eq_one_comm.1 h_inv

end IsQuotientBasis

/-- Let `R` be an adelic ring and `Λ = R ^ π` unimodular for `J`. Let the columns of `ι₀` span an
isotropic space `I`, and let those of `(ι₀ | y)` be a basis of `I^⊥`: they have a left inverse, are
orthogonal to `I` and are as many as the rank of `I^⊥`. Then for some invertible `a` the columns of
`ι₀ a` lie in `Λ`, and the quotient `(Λ ∩ I^⊥)/(Λ ∩ I)` has a basis `B` with coordinates `q`. -/
lemma exists_isQuotientBasis [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
    [PolishSpace A] [IsAdelic R] {J : Matrix π π A} (hJ : IsUnimodular R J) {ι₀ : Matrix π σ A}
    {y : Matrix π μ A} (h_inv : HasLeftInv (fromCols ι₀ y)) (h_orth : ι₀ᴴ * J * fromCols ι₀ y = 0)
    (h_card : card π = card (σ ⊕ μ) + card σ) :
    ∃ (a : GL σ A) (B : Matrix π μ A) (q : Matrix μ π A),
      IsIntMatrix R (ι₀ * a.val) ∧ IsQuotientBasis R J (ι₀ * a.val) B q := by
  -- A block triangular change of basis makes `(ι₀ | y)` a basis `(ι | B)` of `Λ ∩ I^⊥`.
  obtain ⟨a, e, z, h_int, l, hl_int, hl⟩ :=
    exists_isPrimitiveMatrix_mul_fromBlocks (R := R) _ h_inv
  have h_orth' : (ι₀ * a.val)ᴴ * J * (fromCols ι₀ y * fromBlocks a.val z 0 e.val) = 0 := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc a.valᴴ, Matrix.mul_assoc a.valᴴ,
      h_orth, Matrix.mul_zero, Matrix.zero_mul]
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero] at h_int hl h_orth'
  have hι_int : IsIntMatrix R (ι₀ * a.val) := fun i k ↦ h_int i (inl k)
  have hB_int : IsIntMatrix R (ι₀ * z + y * e.val) := fun i k ↦ h_int i (inr k)
  refine ⟨a, ι₀ * z + y * e.val, l.toRows₂, hι_int, ?_⟩
  generalize ι₀ * a.val = ι, ι₀ * z + y * e.val = B at hB_int hl h_orth' ⊢
  -- The row blocks of the left inverse `l` give the coordinates with respect to `ι` and `B`.
  have h_blocks : fromBlocks (l.toRows₁ * ι) (l.toRows₁ * B) (l.toRows₂ * ι) (l.toRows₂ * B) =
      fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, fromRows_toRows, hl, fromBlocks_one]
  obtain ⟨h_left, -, h_zero, h_one⟩ := fromBlocks_inj.1 h_blocks
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at h_orth'
  obtain ⟨h_isotropic, hB_orth⟩ : ιᴴ * J * ι = 0 ∧ ιᴴ * J * B = 0 := h_orth'
  -- The columns of `(ι | B)` span all of `I^⊥`, as they are orthogonal to `ι` and left invertible.
  have h_decomp {ρ : Type} {x : Matrix π ρ A} (hx : ιᴴ * J * x = 0) :
      x = ι * (l.toRows₁ * x) + B * (l.toRows₂ * x) := by
    obtain ⟨h_herm, U, -, rfl⟩ := hJ
    have h_cols : (fromCols ι B)ᴴ * U.val * ι = 0 :=
      orthogonal_symm h_herm (by rw [mul_fromCols, h_isotropic, hB_orth, fromCols_zero])
    have h_col (k : ρ) : ιᴴ *ᵥ U.val *ᵥ x.col k = 0 := by
      rw [mulVec_mulVec]
      exact funext fun i : σ ↦ congrFun₂ hx i k
    have h_span (k : ρ) : ∃ w : σ ⊕ μ → A, fromCols ι B *ᵥ w = x.col k :=
      exists_mulVec_eq_of_orthogonal h_herm ⟨l, hl⟩ ⟨l.toRows₁, h_left⟩ h_cols h_card (h_col k)
    choose w hw using h_span
    have h_eq : fromCols ι B * (of w)ᵀ = x := ext_col hw
    -- As `l` is a left inverse of `(ι | B)`, the coefficients `w` of `x` are given by `l * x`.
    have h_coeff : (of w)ᵀ = l * x := by rw [← h_eq, ← Matrix.mul_assoc, hl, Matrix.one_mul]
    calc x = fromCols ι B * (l * x) := by rw [← h_coeff, h_eq]
      _ = ι * (l.toRows₁ * x) + B * (l.toRows₂ * x) := by
        rw [← fromCols_mul_fromRows, ← fromRows_mul, fromRows_toRows]
  exact {
    isIntMatrix_basis := hB_int
    isIntMatrix_coord := fun i k ↦ hl_int (inr i) k
    coord_mul_isotropic := h_zero
    coord_mul_basis := h_one
    basis_orthogonal := hB_orth
    exists_eq_add := ⟨l.toRows₁, fun i k ↦ hl_int (inl i) k, h_decomp⟩ }

end Quotient

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

/-! ## Lattices with an integral Gram matrix -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems at a real place: length and norm bounds, lattice basis, discriminant

The file sets up the objects that connect the analysis at one real place with the filling argument.
`New.Shape.G₁` is the unitary group of a hermitian form made of ϱ hyperbolic planes, a positive
space X₀ with basis κ and a vector z with h(z, z) = −1. The frame is (e₁, …, e_ϱ, z). The Bessel
subgroup `New.Shape.Form.besselS` is generated by the unipotent group 𝖴 = `New.Shape.Form.besselU`
and by `New.Shape.Form.besselH` = U(X₀). `New.frameVector y a` is the image under `y⁻¹` of the
`a`-th frame vector. The file first proves elementary bounds on the length `New.besselLength y`, the
infimum of `‖s * y‖ + 1` over `s` in `besselS`. It then defines the lattice basis, the discriminant
𝗀 and the link, and the structure `New.BesselSystem` listing what is used of a Bessel function W and
its cut W♭. Norms on G₁ are those of the Euclidean norm for which the basis e_a, x_i, z, e*_a is
orthonormal. The frame has n = ϱ + 1 vectors.

## Main definitions and results

* `New.norm_add_one_le_of_mem_frameBox`: `‖y‖` is bounded by the lengths of `y⁻¹ e_a`, `y⁻¹ z` and
  `y⁻¹ e*_a`.
* `New.orthoFrame`, `New.gramSchmidtMatrix`: Gram–Schmidt for the frame. The orthogonal vectors are
  left invariant under `besselS` (`New.orthoFrame_besselS_mul`), and the Bessel length bounds their
  lengths on both sides (`New.norm_orthoFrame_mem_Icc`). The triangular matrix depends continuously
  on the point (`New.continuous_gramSchmidtMatrix`).
* `New.besselLength_le_of_norm_orthoFrame`: conversely, these lengths bound `besselLength y`; the
  proof corrects `y` on the left until the first bound applies. `New.besselLength_le_of_dual` is the
  case of a frame with a bounded triangular dual system.
* `New.besselLatticeBasis`: the basis of the lattice, in which `x_{k₀}` is replaced by
  `v = x_{k₀} / p̄ + z / N`. `New.gram_besselLatticeBasis` gives its Gram matrix, with middle block
  `New.latticeMiddleGram`.
* `New.frameDisc`: the quantity `|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `New.leadingMinor`,
  written `𝗀`. Up to sign it is the Gram determinant of the frame and its image under an isometry
  (`New.det_gram_framePair`).
* `New.IsCutPair`: the L² bounds of W and W♭, the support of W♭, and decay below a common integrable
  majorant (`New.IsDecayMajorant`).

Notions from other files:
* `New.Shape.besselFrame`: The indices of the frame (e₁, …, e_ϱ, z) among the basis indices.
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.

## Relation to the literature

References on Bessel functions and kernels are in `New.Spanning.Bessel.FillingData`; references on
the decay of discrete series coefficients are in `New.Spanning.Bessel.CutTailBound`.
-/

noncomputable section

/-!
## Frame vectors and the Bessel length

Norms of matrices are `L²` operator norms.
-/

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.WithLp _root_.GRHReadable.Subgroup _root_.Subgroup _root_.CStarRing _root_.InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

/-- The entry `realFrameGram γ a b` = h(f_a, γ f_b) has norm at most the product of the lengths of
`frameVector y a` = y⁻¹ f_a and `frameVector (γ⁻¹ * y) b` = y⁻¹ γ f_b. -/
lemma norm_realFrameGram_le_mul :
    ‖realFrameGram γ a b‖ ≤ ‖frameVector y a‖ * ‖frameVector (γ⁻¹ * y) b‖ := by
  grw [realFrameGram_eq_inner, norm_inner_J₁_le]

/-! ### Gram–Schmidt for the frame -/

end New

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

section LinkDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Filling

variable {R : Type*} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ) (N : R)

variable {𝔰} {T : 𝔰.Form R} (γ : T.G)

/-! ### The Gram determinant of two frames -/

/-- Let `N` be self-adjoint in the commutative star ring `R`, let h be the form of ϱ hyperbolic
planes and the middle block diag(1, …, 1, −N), and let `γ` be an isometry of h. The Gram matrix of
the frame f = (e₁, …, e_ϱ, z) and its image γf, side by side in `framePair γ`, has both diagonal
blocks zero except for the entry −N at `𝔰.top`, the position of z. The other two blocks are the
matrix `frameGram γ` of the products h(f_a, γ f_b) and its adjoint. -/
lemma gram_framePair (N : R) (hN : star N = N) (γ : (𝔰.middleGram N).G) :
    (framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ =
      fromBlocks (single 𝔰.top 𝔰.top (-N)) ((𝔰.middleGram N).frameGram γ)
        ((𝔰.middleGram N).frameGram γ)ᴴ (single 𝔰.top 𝔰.top (-N)) := by
  have h_frame : (𝔰.middleGram N).splitGram.submatrix 𝔰.besselFrame 𝔰.besselFrame =
      single 𝔰.top 𝔰.top (-N) := by
    ext a b
    cases a using lastCases <;> cases b using lastCases <;>
      simp [Shape.besselFrame, Shape.Form.splitGram, Shape.middleGram,
        (castSucc_ne_last _).symm]
  have h_herm : (𝔰.middleGram N).splitGramᴴ = (𝔰.middleGram N).splitGram := by
    simp [Shape.Form.splitGram, Shape.middleGram, ← Matrix.ext_iff, hN, one_apply, apply_ite star,
      eq_comm]
  have h_block (x y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
      (frameImage x)ᴴ * (𝔰.middleGram N).splitGram * frameImage y =
        (xᴴ * (𝔰.middleGram N).splitGram * y).submatrix 𝔰.besselFrame 𝔰.besselFrame := rfl
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    h_block, h_block, h_block, h_block, mem_U.1 γ.property]
  simp [h_frame, h_herm, Shape.Form.frameGram]

/-! ### The map to pairs of middle coordinates, and the link -/

end LinkDefs

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

/-! ### Constants -/

/-! ### The scaled length and the bounds at a real place -/

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Box
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The box

Let `S : Filling E 𝔰` be admissible data for a CM field `E` and a shape `𝔰`, with `M = S.M` the
level and `b = S.b`. Consider the tuples of complex numbers, one for each infinite place, modulo
`M 𝓞_E`, and fix a measurable set `D` of representatives, each coordinate of each point of `D`
having modulus at most `b ^ 26`.

An archimedean point `y` is reduced if the entries above the diagonal of its triangular matrix
`S.ratTriangle y` lie in `D`. It is boxed if it is reduced and lies in the cut at every place `v`,
that is, `besselLength (y v) ≤ b ^ (6 n + 2)`, where `n = 𝔰.n = 𝔰.ϱ + 1`.

Notions from other files:
* `frameVector z a`: for `z` in `𝔰.G₁`, the image of the `a`-th frame vector under `z⁻¹`;
  `orthoFrame z` is the result of the Gram–Schmidt process on these vectors.
* `gramSchmidtMatrix z`: the unitriangular matrix of the coefficients of `frameVector z` in
  `orthoFrame z`; `S.ratTriangle` reads it in the rational frame.
* `besselLength z`: the infimum of `‖s * z‖ + 1` over `s` in the Bessel subgroup.
* `frameBox r`: the points at which all frame vectors have length at most `r`.

## Main definitions and results

* `New.Filling.exists_isResidueDomain`: such a set `D` exists.
* `New.Filling.boxedPoints`: the boxed points.
* `New.Filling.mul_mem_boxedPoints_iff`: invariance under the unipotent elements fixing the frame.
* `New.Filling.mem_frameBox_of_mem_boxedPoints`: at a boxed point the frame vectors have length at
  most `b ^ (37 n)`.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : Set (InfinitePlace E → ℂ)}

/-- A boxed point `y` lies in the cut at every infinite place `v`, that is,
`besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)`. -/
lemma inCut_of_mem_boxedPoints {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints)
    (v : InfinitePlace E) : InCut (y v) S.b :=
  hy.2 v

/-- Let `S` be admissible, that is, satisfy the standing hypotheses `New.Filling.IsAdmissible`,
`n = 𝔰.n`, and let `y` be boxed: the entries above the diagonal of `S.ratTriangle y` lie in the set
of representatives modulo `S.M 𝓞_E` chosen in `S.boxedPoints`, and
`besselLength (y v) ≤ S.b ^ (6 n + 2)` at every infinite place `v`, where `besselLength g` is the
infimum of `‖s * g‖ + 1` over `s` in the Bessel subgroup `besselS` of `𝔰.G₁`. Then `y v` lies in the
`frameBox` of radius `S.frameBoxRadius = S.b ^ (37 n)`. -/
lemma mem_frameBox_of_mem_boxedPoints [S.IsAdmissible] {y : InfinitePlace E → 𝔰.G₁}
    (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) : y v ∈ frameBox S.frameBoxRadius := by
  have hy_reduced : y ∈ S.reducedPoints (Classical.epsilon S.IsResidueDomain) := hy.left
  have hy_cut : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) := inCut_of_mem_boxedPoints hy v
  intro (a : Fin (𝔰.ϱ + 1))
  show ‖frameVector (y v) a‖ ≤ S.frameBoxRadius
  have hb : 1 ≤ S.b := S.one_le_b
  have hD : S.IsResidueDomain (Classical.epsilon S.IsResidueDomain) :=
    Classical.epsilon_spec S.exists_isResidueDomain
  -- The norm is at most `b ^ 27 * b ^ (6 n + 2) ≤ b ^ (37 n)`.
  grw [hD.mem_frameBox hy_reduced v a, hy_cut, frameBoxRadius, ← pow_add]
  exact pow_le_pow_right₀ hb (by lia)

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SiegelLemma
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`New.HasPrimitiveRoot5040`: `E` contains a primitive `5040`-th root of unity). A subspace is cut
out by lattice vectors; a power of the product of their norms is bounded by an explicit constant,
depending on the degree, the codimension and the root discriminant, times its discriminant. Source:
E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
-/

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

/-! ### Splitting along a kernel -/

omit [Fintype σ] [DecidableEq σ] in
/-- If the column span of `y` lies in the kernel of `A`, then `A * y = 0`. -/
lemma mul_eq_zero_of_colSpan_le_ker [Fintype τ] {y : Matrix P τ k} {A : Matrix σ P k}
    (h_le : colSpan y ≤ A.mulVecLin.ker) : A * y = 0 := by
  simpa [SetLike.le_def, ext_iff_mulVec] using h_le

/-- If `A * x` is invertible and a subspace `L` contains the columns of `x`, then these columns
extend to a basis of `L` by the columns of a matrix `y`, a basis of `L ⊓ ker A`. -/
lemma exists_isKernelExtension {A : Matrix σ P k} {x : Matrix P σ k} (h_det : (A * x).det ≠ 0)
    {L : Submodule k (P → k)} (hL : colSpan x ≤ L) :
    ∃ᵉ (s : ℕ) (y : Matrix P (Fin s) k), IsKernelExtension A x L y := by
  classical
  -- Take for `y` a basis of `L ⊓ ker A`, with left inverse `l`. As `A * y = 0`, the matrix
  -- `C = (A * x)⁻¹ * A` reads off the `x`-coordinates of a combination of the columns of `x` and
  -- `y`, and `l - l * x * C` its `y`-coordinates.
  obtain ⟨y, ⟨l, hl⟩, hy⟩ := exists_hasLeftInv_colSpan_eq (L ⊓ A.mulVecLin.ker)
  have hyL : colSpan y ≤ L := hy.le.trans inf_le_left
  have hAy : A * y = 0 := mul_eq_zero_of_colSpan_le_ker (hy.le.trans inf_le_right)
  let C : Matrix σ P k := (A * x)⁻¹ * A
  have hCx : C * x = 1 := by simp [C, Matrix.mul_assoc, h_det]
  have hCy : C * y = 0 := by simp [C, Matrix.mul_assoc, hAy]
  have hDx : (l - l * x * C) * x = 0 := by simp [Matrix.sub_mul, Matrix.mul_assoc, hCx]
  have hDy : (l - l * x * C) * y = 1 := by simp [Matrix.sub_mul, Matrix.mul_assoc, hCy, hl]
  have h_left : fromRows C (l - l * x * C) * fromCols x y = 1 := by
    simp [*]
  refine ⟨_, y, {
    finrank_eq := rfl
    hasLeftInv := ⟨_, h_left⟩
    colSpan_fromCols := le_antisymm ?_ fun v hv ↦ ?_
    colSpan_le := hyL
    mul_eq_zero := hAy
    eq_zero_of_mulVec_mem := ?_ }⟩
  · rintro _ ⟨c, rfl⟩
    rw [mulVecLin_apply, fromCols_mulVec]
    exact add_mem (hL ⟨c ∘ Sum.inl, rfl⟩) (hyL ⟨c ∘ Sum.inr, rfl⟩)
  · have h_ker : A *ᵥ (v - x *ᵥ C *ᵥ v) = 0 := by simp [C, mulVec_sub, ← A.mul_assoc, h_det]
    obtain ⟨d, hd⟩ : v - x *ᵥ C *ᵥ v ∈ colSpan y :=
      hy.ge ⟨sub_mem hv (hL ⟨C *ᵥ v, rfl⟩), h_ker⟩
    have h_sum : x *ᵥ C *ᵥ v + y *ᵥ d = v := add_eq_of_eq_sub' hd
    exact ⟨C *ᵥ v ⊕ᵥ d, by rw [mulVecLin_apply, fromCols_mulVec_sumElim, h_sum]⟩
  · rintro t ⟨r, hr : x *ᵥ r = y *ᵥ t⟩
    calc t = (l - l * x * C) *ᵥ y *ᵥ t := by rw [mulVec_mulVec, hDy, one_mulVec]
      _ = 0 := by rw [← hr, mulVec_mulVec, hDx, zero_mulVec]

/-! ### The discriminant of the integral points of a subspace -/

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.New.Floors _root_.GRHReadable.Finset _root_.Finset

-- `Type _`: the universe is `0` in the statements about `simpleRootSum`, arbitrary in the others.
variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

/-- The combination of the frame vectors e₁, …, e_ϱ, z with coefficients `x` has `e`-coordinates
`init x`, `z`-coordinate the last coefficient, and all other coordinates zero. -/
lemma frameImage_one_mulVec {x : Fin (𝔰.ϱ + 1) → A} :
    frameImage (R := A) (𝔰 := 𝔰) 1 *ᵥ x = init x ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ x 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc, Matrix.one_apply])

/-- The combination of the columns of `γ` at the frame indices with coefficients `x` is the image
under `γ` of the same combination of the frame vectors. -/
lemma frameImage_mulVec (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (x : Fin (𝔰.ϱ + 1) → A) :
    frameImage (R := A) (𝔰 := 𝔰) γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

end New

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.norm_sq_middle_part_eq`, `New.Filling.map_termDisc_eq_norm`: a norm identity, which
  makes `S.termDisc γ` real and nonnegative at every infinite place. So `S.termDisc γ` is totally
  positive or zero (`New.Filling.termDisc_pos_or_eq_zero`).
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

noncomputable section

namespace New.Filling

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

/-! ### Frames and the Bessel subgroup -/

/-- A unitary γ preserves the form on combinations of frame vectors: γf · y has the same product
with itself as f · y. -/
lemma form_frameImage_mulVec (γ : S.G E) (y : Fin (𝔰.ϱ + 1) → E) :
    star (frameImage γ.val.val *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage γ.val.val *ᵥ y =
      star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y := by
  rw [frameImage_mulVec γ.val.val, U.form_mulVec_mulVec γ]

/-! ### Vectors shared by two frames and the norm identity -/

/-- If `f · x = γ f · y`, then the `z`-coefficients of `x` and `y` have the same norm. -/
lemma star_mul_last_eq_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by
  -- `γ` is unitary, so `frameImage 1 *ᵥ x` and `frameImage 1 *ᵥ y` have the same norm
  have h_norm := form_frameImage_mulVec γ y
  rw [← hxy] at h_norm
  -- on the span of the frame only the `z`-coordinate contributes, with the factor `-N`
  have h_scaled :
      (S.N : E) * (star (x 𝔰.top) * x 𝔰.top) = S.N * (star (y 𝔰.top) * y 𝔰.top) := by
    simpa [↓frameImage_one_mulVec, middleGram, dotProduct, mulVec, splitGram, mul_left_comm,
      mul_assoc] using h_norm
  exact mul_left_cancel₀ (by simp [Nat.Prime.ne_zero]) h_scaled

/-- If `γ f · y = f · x`, then its products with the frame vanish except the one with `z`, which
is `-N` times the `z`-coefficient of `x`. -/
lemma frameProducts_mulVec_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  -- the products of `γ f · y = f · x` with the frame are read off from the Gram matrix
  simp only [frameGram_eq_frameImage, ← mulVec_mulVec, ← hxy]
  simp [middleGram, splitGram, frameImage_one_mulVec, funext_iff, mulVec, dotProduct,
    Matrix.one_apply, forall_fin_succ', -mulVec_mulVec]

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then it has no
`e*`-part. -/
lemma frameImage_mulVec_eStar_eq_zero {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (a : Fin 𝔰.ϱ) :
    (frameImage γ.val.val *ᵥ y) (eStar a) = 0 := by
  -- the product with the isotropic vector `e_a` reads off the dual coordinate
  have h_row : (S.frameProducts γ *ᵥ y) a.castSucc = 0 := by simp [h_prod, castSucc_ne_last]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [splitGram, mulVec, dotProduct, Matrix.one_apply, apply_ite star] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then `-N` times
its `z`-coordinate is `D`. -/
lemma neg_mul_frameImage_mulVec_z_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) :
    -(S.N * (frameImage γ.val.val *ᵥ y) 𝔰.z) = D := by
  -- the product with `z` reads off the `z`-coordinate, with the factor `-N`
  have h_row : (S.frameProducts γ *ᵥ y) 𝔰.top = D := by simp [h_prod]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [middleGram, splitGram, mulVec, dotProduct, Matrix.one_apply] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then at each
infinite place `N` times the squared length of its `X₀`-part is `|D|² - N² |y_z|²`. -/
lemma mul_sum_norm_sq_frameImage_mulVec_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (v : InfinitePlace E) :
    S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by
  set t : 𝔰.BesselIndex → E := frameImage γ.val.val *ᵥ y
  have h_dual : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0 := frameImage_mulVec_eStar_eq_zero h_prod
  -- `γ` is unitary, so `t` has the same norm as `frameImage 1 *ᵥ y`. Write this out at the place
  -- `v`; the hyperbolic terms vanish by `h_dual`.
  have h_norm : ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 - S.N * ‖Φ v (t 𝔰.z)‖ ^ 2 =
      -(S.N * ‖Φ v (y 𝔰.top)‖ ^ 2) := by
    have h_unitary : star t ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ t =
        star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y :=
      form_frameImage_mulVec γ y
    rw [frameImage_one_mulVec] at h_unitary
    simpa [middleGram, h_dual, ← ofReal_inj, conj_mul', mul_left_comm _ (S.N : ℂ), sub_eq_add_neg,
      dotProduct, mulVec, splitGram, Matrix.one_apply] using congrArg (Φ v) h_unitary
  have h_D : ‖Φ v D‖ = S.N * ‖Φ v (t 𝔰.z)‖ := by simp [← neg_mul_frameImage_mulVec_z_eq h_prod, t]
  rw [h_D]
  linear_combination (S.N : ℝ) * h_norm

/-- Let γ be any rational element of the unitary group, and let D_l be the leading minors of the
matrix `S.frameProducts γ` of products of the frame (e₁, …, e_ϱ, z) with its image under γ. At every
infinite place v the image of `S.termDisc γ` = |D_{ϱ+1}|² − N²|D_ϱ|², where |x|² means x x̄, equals
its absolute value: it is real and nonnegative. -/
lemma map_termDisc_eq_norm {γ : S.G E} (v : InfinitePlace E) :
    Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := by
  -- Cramer's rule gives `y` with `S.frameProducts γ *ᵥ y = (0, …, 0, det (S.frameProducts γ))` and
  -- last coordinate the leading `ϱ × ϱ` minor; then the norm identity writes
  -- `Φ v (S.termDisc γ)` as `N` times a sum of squares.
  obtain ⟨y, hy, h_last⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
      S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
      y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    exists_mulVec_eq_single_det (S.frameProducts γ)
  set q : ℝ := ‖Φ v (S.frameProducts γ).det‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 with hq
  have h_eq : S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 = q :=
    mul_sum_norm_sq_frameImage_mulVec_eq hy v
  have h_nonneg : 0 ≤ q := h_eq.le.trans' (by positivity)
  have h_disc : Φ v (S.termDisc γ) = (q : ℂ) := by
    simp [hq, h_last, mul_pow, frameDisc, mul_conj']
  exact eq_coe_norm_of_nonneg (by rwa [h_disc, zero_le_real])

/-- If `S.termDisc γ` is nonzero, then `γ` has cell rank `ϱ + 1` (`S.HasCellRank` at
`last (𝔰.ϱ + 1)`). First, `NormOnePairOccursFrom (ϱ + 1)` holds vacuously, since no frame index lies
beyond it. Second, the determinant of `S.frameProducts γ` is nonzero. -/
lemma hasCellRank_last (h_disc_ne : S.termDisc γ ≠ 0) : S.HasCellRank (last (𝔰.ϱ + 1)) γ := by
  have h_form : NormOnePairOccursFrom (last (𝔰.ϱ + 1)).val γ :=
    ⟨1, by simp, fun a ha ↦ absurd ha (by simp [a.is_le])⟩
  refine ⟨h_form, fun (h_det : (S.frameProducts γ).det = 0) ↦ ?_, by simp [h_disc_ne]⟩
  -- If `det (S.frameProducts γ) = 0`, then `S.termDisc γ = -N² |D_ϱ|²`, while
  -- `map_termDisc_eq_norm` makes it nonnegative at an infinite place; so it vanishes.
  let v₀ : InfinitePlace E := Classical.ofNonempty
  have h_eval : ‖Φ v₀ (S.termDisc γ)‖ =
      -(S.N * ‖Φ v₀ (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖) ^ 2 := by
    rw [← ofReal_inj, ← map_termDisc_eq_norm]
    simp [frameDisc, h_det, mul_pow, mul_conj']
  have h_zero : ‖Φ v₀ (S.termDisc γ)‖ = 0 := by nlinarith [norm_nonneg (Φ v₀ (S.termDisc γ))]
  exact h_disc_ne (by simpa using h_zero)

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

lemma b_pos : 0 < S.b := by linarith [S.thousand_le_b]

/-- For a natural number `C ≤ 10 ^ 5`, `C * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3`. This holds because the filling data
`S` forces `𝔰.n ≥ 10 ^ 5`. -/
lemma mul_sq_le_cube (S : Filling E 𝔰) {C : ℕ} (hC : C ≤ 10 ^ 5) : C * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := by
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (hC.trans (S.ten_pow_five_le_varrho.trans 𝔰.ϱ.le_succ))

/-- Let the data be admissible, with size parameter `b = S.b`, and let `γ` be near: some archimedean
point `y` has both `y` and `γ⁻¹ y` in `boxedPoints`. Then the products of the frame vectors with
their images under `γ`, the entries of `S.frameProducts γ`, have absolute value at most
`b ^ (134 n)`, `n = ϱ + 1`, at every infinite place `w`. -/
lemma IsNear.norm_frameProducts_le [S.IsAdmissible] (w : InfinitePlace E)
    (i j : Fin (𝔰.ϱ + 1)) (h_near : S.IsNear γ) :
    ‖Φ w (S.frameProducts γ i j)‖ ≤ S.b ^ (134 * 𝔰.n) := by
  obtain ⟨y, hy, hy'⟩ := h_near
  have h_box : ‖frameVector (y w) i‖ ≤ S.frameBoxRadius := mem_frameBox_of_mem_boxedPoints hy w i
  have h_box' : ‖frameVector (((S.ratToInf γ)⁻¹ * y) w) j‖ ≤ S.frameBoxRadius :=
    mem_frameBox_of_mem_boxedPoints hy' w j
  have hb : 0 < S.b := b_pos
  have hN : 0 < S.N := S.N_prime.pos
  -- The entry `(i, j)` of `realFrameGram (S.ratToInf γ w)` is that of `S.frameProducts γ` times
  -- `|S.realM w| ^ ((ϱ - i) + (ϱ - j)) / N`, and it is bounded by the product of the norms of the
  -- frame vectors `i` of `y` and `j` of `γ⁻¹ y`.
  have h_entry : |S.realM w| ^ (𝔰.ϱ - i + (𝔰.ϱ - j)) * ‖Φ w (S.frameProducts γ i j)‖ ≤
      S.N * ‖frameVector (y w) i‖ * ‖frameVector (((S.ratToInf γ)⁻¹ * y) w) j‖ := by
    simpa [field, ← pow_add] using norm_realFrameGram_le_mul (S.ratToInf γ w) (y w) i j
  -- Both norms are at most `frameBoxRadius = b ^ (37 n)`, and `N ≤ b ^ (60 n)`.
  grw [← one_le_abs_realM, one_pow, one_mul, h_box, frameBoxRadius, h_box', frameBoxRadius, N_le,
    ← pow_add, ← pow_add] at h_entry
  exact h_entry.trans_eq (by ring)

/-- For admissible data with size parameter `b = S.b` and a near term `γ` (see `IsNear`), the
leading minors of the matrix `S.frameProducts γ` of products of the frame with its image under `γ`
have squared absolute value at most `b ^ (270 n²)`, `n = ϱ + 1`, at every infinite place `w`. -/
lemma IsNear.norm_map_leadingMinor_sq_le [S.IsAdmissible] (l : Fin (𝔰.ϱ + 1 + 1))
    (w : InfinitePlace E) (h_near : S.IsNear γ) :
    ‖Φ w (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2) := by
  have hb : 0 < S.b := b_pos
  -- the minor is a sum of at most `l ^ l` products of `l` entries, each bounded by
  -- `norm_frameProducts_le`
  have h_det : ‖Φ w (leadingMinor (S.frameProducts γ) l)‖ ≤
      (l : ℝ) ^ l.val * S.b ^ (134 * 𝔰.n * l.val) := by
    grw [← place_apply, leadingMinor, det_le (by bound [h_near.norm_frameProducts_le w]),
      Nat.factorial_le_pow]
    simp [← pow_mul]
  -- by `l ≤ ϱ + 1 ≤ b` the left side is at most a power of `b`; compare the exponents
  have hl : (l : ℝ) ≤ S.b := by grw [l.is_le, S.succ_le_b]
  have h_exponent : (l.val + 134 * 𝔰.n * l.val) * 2 ≤ 270 * 𝔰.n ^ 2 := by
    nlinarith [S.ten_pow_five_le_varrho, l.is_le]
  grw [h_det, hl, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ S.one_le_b h_exponent

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Link
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links of isometries, the link isometry Υ_γ, and invariance under `besselU`

Let `γ` be an isometry of the form `T.splitGram`, which is made of `ϱ` hyperbolic planes and a
middle space with Gram matrix `T`. Let `A` be the span of the first `ϱ` basis vectors, and let
`New.frameImage γ` be the image of the frame `(e₁, …, e_ϱ, z)`. The link of `γ` is the set of pairs
of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and `γ A`.

A filling `S` over a CM field `E` provides a prime `N = S.N`. Its middle space is `X₀ ⊥ E z_N`,
where `X₀` has an orthonormal basis indexed by `𝔰.κ` and `z = z_N` has the norm `-N`. The positive
space `X₀ ⊥ E z⁺` has the same coordinates, and `z⁺` has the norm `N`. After an exchange of the
`z_N`-coordinates of the two members of each pair (`linkSource`, `linkTarget`), the link is the
graph of an isometry `Υ_γ` (`linkIsometry`) of the positive space. The quantity `termDisc γ`
vanishes if and only if the spans of the frame and of its image under `γ` share a nonzero vector.

## Main definitions and results

* `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`: the link and `New.frameDisc` are
  unchanged under `γ ↦ u⁻¹ γ u'` with `u`, `u'` in `besselU`.
* `New.NormOnePairOccursFrom.besselU_mul`, `New.NormOnePairOccursFrom.inv`: the norm-one pair
  condition is preserved by left multiplication by `besselU` and by inversion. With the invariance
  of the minors and of `termDisc`, this makes the cells stable (`New.Filling.isStable_hasCellRank`).
* `New.Filling.frameDisc_weylElem_mul`, `New.Filling.link_weylElem_mul_eq_iff`: values on the big
  cell, at `weylElem 𝔰.ϱ p * σ` with `σ` an isometry of the middle space. There the link determines
  `σ`.
* `New.Filling.linkIsometry`, `New.Filling.mem_link_iff_linkIsometry`: the isometry `Υ_γ`, and the
  link as its graph.
* `New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`:
  the link on combinations of the second frame, and the norm identity that follows.
* `New.Filling.termDisc_eq_zero_iff`: the criterion for the vanishing of `termDisc γ`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `ϱ` hyperbolic planes and a middle space with Gram
  matrix `T`. The basis is `e₁, …, e_ϱ`, the middle vectors, `e*₁, …, e*_ϱ` (indices `New.eStar`).
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for this basis.
* `New.Shape.Form.frameGram`: the `(ϱ + 1) × (ϱ + 1)` matrix of the products `h(f_j, γ f_l)` of the
  frame `f` with its image under `γ`, where `h` is the form `T.splitGram`.
* `New.Filling`: arithmetic data over a CM field `E`, among them the prime `S.N`. The matrix
  `S.ratMiddle E` is the Gram matrix of `X₀ ⊥ E z_N`, `S.ratGram` is its `splitGram`, `S.G E` is the
  group of isometries of `S.ratGram`, and `S.frameProducts γ` is the frame Gram matrix of `γ`.
* `New.frameDisc`: for a matrix of size `ϱ + 1` with leading minors `D_l`, the quantity
  `|D_{ϱ+1}|² - N² |D_ϱ|²`. Its value at `S.N` and the frame Gram matrix of `γ` is
  `New.Filling.termDisc γ`.
* `New.NormOnePairOccursFrom j γ`, the condition that a norm-one pair occurs from `j`: there is a
  `c` with `c c̄ = 1` such that, for every frame index `a ≥ j` (counted from `0`), the flags of `f`
  and `γ f` share a vector with leading coefficients `c` and `1` at `a`.
-/

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

section StableCells
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The condition `NormOnePairOccursFrom j γ` says that, for
some `c` with `c c̄ = 1` and every index `a ≥ j`, there are combinations of `f` and of `γ f` that
are equal, have no coefficients above `a`, and have the coefficients `c` and `1` at `a`. If it holds
for `γ`, then it holds for `γ⁻¹`. -/
lemma NormOnePairOccursFrom.inv {j : ℕ} {γ : T.G} (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j γ⁻¹ := by
  -- Apply `γ⁻¹` to the shared vector, exchange the two sides and scale by `star c = c⁻¹`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨star c, by simpa [mul_comm] using hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ := h_shared a ha
  have hyx : frameImage 1 *ᵥ y = frameImage γ⁻¹.val.val *ᵥ x := by
    simp [frameImage_mulVec γ.val.val⁻¹, hxy, frameImage_mulVec γ.val.val]
  refine ⟨star c • y, star c • x, ?_, by simp [hy_lead], ?_, fun b hb ↦ by simp [h_above b hb]⟩
  · rw [mulVec_smul, mulVec_smul, hyx]
  · simp [hx_lead, mul_comm, hc]

/-- Let `f = frameImage 1` be the frame `(e₁, …, e_ϱ, z)`, and let `frameImage γ` be its image
`γ f`. Suppose `PairOccursAt γ c 1 a` holds for each index `a ≥ j`: some combination of `f` equals
some combination of `γ f`, with no coefficients above `a` and with coefficients `c` and `1` at `a`.
Then for every `y` there are `x` and `y'` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y'` and
`y' a = y a` for all `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_pairOccursAt {γ : T.G} {j : Fin (𝔰.ϱ + 2)} {c : F}
    (h_shared : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ c 1 a) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by
  -- Descending induction on `j`: the coefficients `Y` of a vector shared at `j` are `1` at `j` and
  -- `0` above, so a multiple of them corrects the entry at `j` and leaves the later ones alone.
  induction j using reverseInduction with
  | last => exact ⟨0, 0, fun a ha ↦ absurd a.is_lt (not_lt.2 ha), by simp⟩
  | cast j ih =>
    obtain ⟨x, z, hzy, hxz⟩ : ∃ x z : Fin (𝔰.ϱ + 1) → F,
        (∀ a : Fin (𝔰.ϱ + 1), j.succ.val ≤ a.val → z a = y a) ∧
        frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ z :=
      ih fun a ha ↦ h_shared a (le_of_lt ha)
    obtain ⟨X, Y, hXY, -, hY_one, h_above⟩ : ∃ X Y : Fin (𝔰.ϱ + 1) → F,
        frameImage 1 *ᵥ X = frameImage γ.val.val *ᵥ Y ∧ X j = c ∧ Y j = 1 ∧
          ∀ b > j, X b = 0 ∧ Y b = 0 := h_shared j le_rfl
    refine ⟨x + (y - z) j • X, z + (y - z) j • Y, fun a ha ↦ ?_, ?_⟩
    · obtain rfl | hlt : j = a ∨ j < a := eq_or_lt_of_le ha
      · simp [hY_one]
      · simp [h_above a hlt, hzy a hlt]
    · simp [mulVec_add, mulVec_smul, hxz, hXY]

/-- Let `γ` satisfy the norm-one pair condition from some `j ≤ ϱ + 1` (for some `c` of norm `1`, the
flags of the frame `f = (e₁, …, e_ϱ, z)` and of `γ f` share a vector with leading coefficients `c`
and `1` at each index `a ≥ j`). Then for every `y` the spans of `f` and `γ f` share a vector whose
coefficients `y'` in `γ f` agree with `y` at the indices `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_normOnePairOccursFrom {γ : T.G} {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j γ) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' :=
  let ⟨_, _, h_shared⟩ := h_occurs
  exists_frameImage_eq_of_pairOccursAt h_shared y

/-! ### The big cell -/

end New

end StableCells

/-!
## The link as an isometry

The middle form is that of `X₀ ⊥ E z_N`, where `z_N` has the norm `-N`.

A vector `y` orthogonal to `A` and `γ A` gives two classes in `A^⊥ / A = X₀ ⊥ E z_N`, those of `y`
and of `γ⁻¹ y`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.BorderedDeterminant
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links, lifts and gauges of a term

The data are `S : New.Filling`, and terms are rational elements `γ` of the unitary group
`New.Filling.G`. The frame is `f = (e₁, …, e_ϱ, z)`, `A` is the span of the `e_a` and `X₀` that of
the `x_i`. `S.frameProducts γ` is the matrix of products of `f` with `γ f`, and `S.HasCellRank j γ`
says that `γ` has cell rank `j`. `New.Filling.minorNorm j γ` is the absolute norm of the leading
`j × j` minor of `S.frameProducts γ`, scaled by a power of `N` when `j = ϱ + 1`.

## Main definitions and results

* `New.Filling.gram_linkForm_eq_zero_of_le_link`: the link is isotropic for `S.linkForm`.
* `New.Filling.linkMetric` is a totally positive form (`New.Filling.linkMetric_posDef`), and
  `New.Filling.linkDiscSq` is the squared discriminant of a lattice for it.
* `New.Filling.HasIntegralLifts`: the predicate that the columns of an adelic matrix are images
  under `New.linkMatrix γ` of vectors of `h_c Λ₀` that are adelic combinations of rational vectors
  orthogonal to `A` and `γ A`.
* `New.Filling.paddedLeading`: the first `j` rows of a matrix, completed by rows of `1`; its
  determinant is the leading minor of order `j` (`New.Filling.det_paddedLeading`). For the matrix
  `S.frameProducts γ` its inverse gives the vectors that `f` and `γ f` share
  (`New.Filling.HasCellRank.exists_shared_frame_vector`).
* `New.Filling.latticeDisc`, `New.Filling.isotropicRowsIndex`, `New.Filling.torsionIndex`: a
  discriminant and two lattice indices. `New.submoduleIndex M M'` is the index of `M ⊓ M'` in `M'`,
  `New.colLattice` a column span.
* `New.Filling.subframeMinor`: the minor `δ_*(γ)`, nonzero for a term with a cell rank
  (`New.Filling.HasCellRank.subframeMinor_ne_zero`).
* `New.Filling.minorGauge`, `New.Filling.maxGauge`: the gauges of a term.
  `New.Filling.IsNearRepresentative` marks the kept terms, and `New.Filling.IsNearTermAt` selects
  the terms that are counted.

Notions from other files:
* `New.link`: the pairs of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and
  `γ A`; `New.linkMatrix γ` is the matrix of the map that sends `t` to this pair.
* `New.framePair γ`: the matrix `(f | γ f)` of the two frames; `New.isotropicFramePair γ` is its
  part `(A | γ A)`.
* `New.Filling.Classes`: the classes `c` of a finite double coset space of `U(X₀)`; `h_c` is the
  representative of `c`, and `S.translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`.
* `New.Filling.classCoord`: `S.classCoord c` takes rational coordinates to coordinates in the
  basis of `h_c Λ₀`, in which the middle Gram matrix is `S.latticeMiddle`; in rational coordinates
  it is `S.ratMiddle = diag(1, -N)`, and `S.linkForm` is the form `diag(T, -T)` for this matrix `T`.
* `New.genIndex`: the generalised index `[a]` of an adele `a`; it is `0` for a non-unit.
-/

noncomputable section

/-!
## Forms on pairs of middle coordinates, lifts, and isotropy of the link

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (`New.Shape.BesselIndex`) and Gram matrix
`New.Filling.ratGram`: `ϱ` hyperbolic pairs around the middle block
`T = S.ratMiddle E = diag(1, -N)`.

* `New.Filling.dotProduct_linkMetric_mulVec`: `linkMetric` is the mean of the products of the two
  images in `X₀ ⊥ E z⁺`, where `z⁺` has norm `N`. On the link it is the form of `X₀ ⊥ E z⁺` on the
  first image, that under `linkSource` (`New.Filling.linkMetric_form_of_mem_link`).
* `New.linkMatrix` is the map to pairs; `New.Filling.gram_linkMatrix_mul` expresses forms on pairs
  through `New.Filling.ratGram`.
-/

section LinkLifts

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.ComplexOrder _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Algebra

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {σ τ : Type}

/-- Write `h` for the form `S.ratGram` and `T` for its middle block `S.ratMiddle E`. Let the columns
of `t` be orthogonal to `A` and `γ A`, and those of `t'` to `A` and `γ' A`. Then the pairs
`linkMatrix γ * t` and `linkMatrix γ' * t'` have, for the form `diag(a T, -b T)`, the product
`a h(t, t') - b h(t, γ γ'⁻¹ t')`. -/
lemma gram_linkMatrix_mul {S : Filling E 𝔰} {γ γ' : S.G E} {t : Matrix 𝔰.BesselIndex σ E}
    {t' : Matrix 𝔰.BesselIndex τ E} (ht : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (ht' : (isotropicFramePair γ')ᴴ * S.ratGram * t' = 0) (a b : E) :
    (linkMatrix γ * t)ᴴ * (a • S.ratMiddle E).fromBlocks 0 0 (-b • S.ratMiddle E) *
        (linkMatrix γ' * t') =
      a • (tᴴ * S.ratGram * t') - b • (tᴴ * S.ratGram * ((γ * γ'⁻¹).val.val * t')) := by
  -- Entry by entry. The columns `x` of `t` and `y` of `t'` have vanishing `eStar` coordinates, as
  -- do `γ⁻¹ x` and `γ'⁻¹ y`; on such vectors the form `S.ratGram` is `S.ratMiddle E` on the middle
  -- coordinates.
  ext i j
  let x : 𝔰.BesselIndex → E := t.col i
  let y : 𝔰.BesselIndex → E := t'.col j
  obtain ⟨hx, hγx⟩ :
      (∀ l : Fin 𝔰.ϱ, x (eStar l) = 0) ∧ ∀ l : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ x) (eStar l) = 0 :=
    orthogonal_isotropicFramePair_iff.1 (congrFun (congrArg transpose ht) i)
  obtain ⟨hy, hγy⟩ :
      (∀ l : Fin 𝔰.ϱ, y (eStar l) = 0) ∧ ∀ l : Fin 𝔰.ϱ, (γ'⁻¹.val.val *ᵥ y) (eStar l) = 0 :=
    orthogonal_isotropicFramePair_iff.1 (congrFun (congrArg transpose ht') j)
  change star (linkMatrix γ *ᵥ x) ᵥ* (a • S.ratMiddle E).fromBlocks 0 0 (-b • S.ratMiddle E) ⬝ᵥ
      linkMatrix γ' *ᵥ y =
    a * star x ᵥ* S.ratGram ⬝ᵥ y - b * star x ᵥ* S.ratGram ⬝ᵥ (γ * γ'⁻¹).val.val *ᵥ y
  -- in the last term apply the isometry `γ⁻¹` to both vectors first
  have h_move : γ⁻¹.val.val *ᵥ ((γ * γ'⁻¹).val.val *ᵥ y) = γ'⁻¹.val.val *ᵥ y := by
    simp [mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
    ← U.form_mulVec_mulVec γ⁻¹ x ((γ * γ'⁻¹).val.val *ᵥ y), h_move,
    ratGram_form_of_eStar_eq_zero hx hy, ratGram_form_of_eStar_eq_zero hγx hγy]
  simp [linkMatrix_mulVec, fromBlocks_mulVec, smul_mulVec, neg_mulVec, dotProduct, mul_sum,
    sub_eq_add_neg, mul_add, mul_left_comm]

variable [Fintype τ] [DecidableEq τ] (S : Filling E 𝔰) (c : S.Classes) {c' : S.Classes} {γ : S.G E}
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E)
  (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)

variable {S} (γ) {R : Type*} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G)

/-- Let `T` be a Gram matrix on the middle coordinates and `k` an isometry of `T.splitGram`, the
form made of `ϱ` hyperbolic pairs around `T`. For every vector `t`, its products with `z` and with
`k z` are obtained from its image under `linkMatrix k` by `zRowBlockDiagonal T`, the block diagonal
matrix with two copies of the `z`-row of `T`. -/
lemma framePair_last_eq_zRowBlockDiagonal_mul :
    ((framePair k).submatrix id
        (Sum.map (fun _ : Unit ↦ 𝔰.top) fun _ : Unit ↦ 𝔰.top))ᴴ * T.splitGram =
      zRowBlockDiagonal T * linkMatrix k := by
  -- The `z`-row of `T.splitGram * g` only sees the middle rows of `g`. The first row of the claim
  -- is the case `g = 1`, the second the case `g = k⁻¹`, by unitarity.
  have h_row (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (l : 𝔰.BesselIndex) :
      (T.splitGram * g) (𝔰.besselFrame 𝔰.top) l = (T.toRows₂ * g.toRows₂.toRows₁) () l := by
    simp [splitGram, Matrix.mul_apply]
  ext (i | i) l
  · simpa [Matrix.mul_apply, Matrix.one_apply, linkMatrix] using h_row 1 l
  · have h_inv := h_row k⁻¹.val.val l
    rw [U.form_mul_inv_eq k] at h_inv
    simpa [Matrix.mul_apply, linkMatrix] using h_inv

/-! ### Products in the coordinates of the lattice -/

omit [Fintype τ] [DecidableEq τ] in
/-- The products of rational vectors `t`, `t'` for the form `S.ratGram` can be computed in the
lattice coordinates `S.classCoord c` of a class `c`, with the Gram matrix of `S.latticeMiddle`. -/
lemma classCoord_gram :
    (S.classCoord c * finAdeleMatrix t)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
        (S.classCoord c * finAdeleMatrix t') =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by
  simp [map_splitGram_ratMiddle, ← classCoord_conj_splitGram c, Matrix.mul_assoc,
    finAdeleMatrix_conjTranspose]

variable [Fintype σ] {c γ v t t' k}

omit [CMType E] in
/-- If `v` has a left inverse, the number of its columns is the dimension of their span. -/
lemma card_eq_finrank_colSpan {v : Matrix σ τ E} (h : HasLeftInv v) :
    Fintype.card τ = Module.finrank E (colSpan v) := by
  classical
  simp [v.mulVecLin.finrank_range_of_inj h.injective_mulVec]

/-- In the lattice coordinates `S.classCoord c`, the frame pair `framePair γ` (entries embedded in
the finite adeles) is `framePair` of `S.translateByClassReps c c' γ`, namely h_c⁻¹ γ h_c'. -/
lemma classCoord_mul_framePair :
    S.classCoord c * finAdeleMatrix (framePair γ) = framePair (S.translateByClassReps c c' γ) := by
  rw [framePair, framePair, frameImage_translateByClassReps]
  simp [← ext_iff, classCoord_eq_fromBlocks, Fin.forall_fin_succ', Matrix.mul_apply,
    Matrix.one_apply]

/-- In the lattice coordinates `S.classCoord c`, the pair `isotropicFramePair γ` = (A | γ A) of
isotropic frames (entries embedded in the finite adeles) is `isotropicFramePair` of
`S.translateByClassReps c c' γ`, namely h_c⁻¹ γ h_c'. -/
lemma classCoord_mul_isotropicFramePair :
    S.classCoord c * finAdeleMatrix (isotropicFramePair γ) =
      isotropicFramePair (S.translateByClassReps c c' γ) :=
  -- both sides are the columns of index `castSucc a` of `classCoord_mul_framePair`
  congrArg (submatrix · id (Sum.map Fin.castSucc Fin.castSucc)) classCoord_mul_framePair

/-- If the matrix of `k` has entries in a subring `O`, so has the pair `(f | k f)` of frames. -/
lemma isIntMatrix_framePair {O : Subring R} (hk : IsIntMatrix O k.val.val) :
    IsIntMatrix O (framePair k) := by
  simp [IsIntMatrix, ite_mem, hk _, Matrix.one_apply]

end New.Filling

end LinkLifts

/-!
## Lattice indices, gauges and the selection of counted terms

A term `γ` is taken with two classes `c`, `c'`; its adelic form is
`S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`.
-/

section GaugeDefs

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section

variable (S : Filling E 𝔰) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (c : S.Classes)
  (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) (k : S.GFin)

/-! ### Rows of the matrix of products -/

/-! ### Discriminants and indices -/

omit [HasPrimitiveRoot5040 E] in
/-- At the top rank `j = ϱ + 1` all isotropic vectors of the frame are counted, so the index
`isotropicRowsIndex` is `1`. -/
lemma isotropicRowsIndex_top : S.isotropicRowsIndex ⊤ k = 1 :=
  AddSubgroup.relIndex_eq_one.2
    (colLattice_le fun a : Fin 𝔰.ϱ ↦ col_mem_colLattice (⟨a, by simp⟩ : IndexBelow ⊤))

end

/-! ### Terms of cell rank `j` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), then `S.minorNorm j γ`, the absolute norm of the
leading minor of order `j` of `S.frameProducts γ` (divided by a power of `N` when `j = ϱ + 1`), is
positive. -/
lemma HasCellRank.minorNorm_pos {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : 0 < S.minorNorm j γ := by
  simp [minorNorm, h.leadingMinor_ne_zero, zero_lt_iff, Nat.Prime.ne_zero]

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), then `paddedLeading j (S.frameProducts γ)`, the
first `j` rows of `S.frameProducts γ` completed by identity rows, is invertible: its product with
its inverse is `1`. -/
lemma HasCellRank.paddedLeading_mul_inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) :
    paddedLeading j (S.frameProducts γ) * (paddedLeading j (S.frameProducts γ))⁻¹ = 1 := by
  simp [h.leadingMinor_ne_zero]

/-- Let `γ` have cell rank `j`: the flags of the frame `f` and of `γ f` share a vector at each index
from `j` on, and the leading minor `D_j` of the matrix `Z = S.frameProducts γ` of products of `f`
with `γ f` is nonzero. The matrix `paddedLeading j Z` keeps the rows `a < j` of `Z` and has rows of
the identity elsewhere; its determinant is `D_j`, so it is invertible. For `b ≥ j`, the combination
of the columns `frameImage γ` of `γ f` whose coefficients form column `b` of its inverse is
`frameImage 1 *ᵥ w` for some `w`, so it lies in the span of `f`. -/
lemma HasCellRank.exists_shared_frame_vector {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {b : Fin (𝔰.ϱ + 1)} (hjb : j.val ≤ b.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ w =
      frameImage γ.val.val *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ b := by
  -- The norm-one pairs occurring from `j` on give `x` equal to the `b`-th basis vector from index
  -- `j` on, such that the combination `x` of `γ f` lies in the span of `f`; this `x` is the `b`-th
  -- column of the inverse.
  obtain ⟨w, x, hx, hwx⟩ : ∃ w x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = col 1 b a) ∧
      frameImage 1 *ᵥ w = frameImage γ.val.val *ᵥ x :=
    exists_frameImage_eq_of_normOnePairOccursFrom h.normOnePairOccursFrom (col 1 b)
  have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top (-↑S.N * w 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hwx
  have h_col : paddedLeading j (S.frameProducts γ) *ᵥ x = Pi.single b 1 := by
    ext a
    by_cases ha : a.val < j.val
    · -- A row of index `< j ≤ b` is a row of the products, and it is not the last one.
      have ha_top : a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
      have hab : a ≠ b := Fin.ne_of_val_ne (by lia)
      calc (paddedLeading j (S.frameProducts γ) *ᵥ x) a = (S.frameProducts γ *ᵥ x) a := by
            simp [paddedLeading, mulVec, dotProduct, ha]
        _ = (Pi.single b 1 : Fin (𝔰.ϱ + 1) → E) a := by simp [hZ, ha_top, hab]
    · -- The rows from `j` on are rows of `1`.
      simp [paddedLeading, mulVec, dotProduct, ha, hx a (not_lt.1 ha), Matrix.one_apply,
        Pi.single_apply]
  -- The padded matrix is invertible, its determinant being a nonzero leading minor.
  have hx_col : col (paddedLeading j (S.frameProducts γ))⁻¹ b = x := by
    simp [← mulVec_single_one, ← h_col, h.leadingMinor_ne_zero]
  exact ⟨w, by rw [hx_col, hwx]⟩

/-- A term has at most one cell rank: if `γ` has the cell ranks `j` and `j'`, then `j = j'`. With
`D_l` the leading minors of `S.frameProducts γ`, cell rank `j` means that norm-one pairs occur from
the index `j` on (`New.NormOnePairOccursFrom`), `D_j ≠ 0`, and that `𝗀(γ) = |D_{ϱ+1}|² - N² |D_ϱ|²`
is nonzero exactly when `j = ϱ + 1`. -/
lemma HasCellRank.unique {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {j' : Fin (𝔰.ϱ + 2)} (h' : S.HasCellRank j' γ) : j = j' := by
  -- Let `j < j'`. Then `j' ≤ ϱ`, as the top rank is decided by `𝗀 ≠ 0`. The shared vector at the
  -- index `j' - 1` gives a relation between the columns of the leading block of order `j'`, whose
  -- determinant is not zero.
  wlog h_lt : j < j' generalizing j j' with h_symm
  · obtain h_eq | h_gt := (not_lt.1 h_lt).eq_or_lt
    exacts [h_eq.symm, (h_symm h' h h_gt).symm]
  obtain ⟨ζ, -, h_flag⟩ : ∃ ζ : E, ζ * star ζ = 1 ∧
      ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ ζ 1 a := h.normOnePairOccursFrom
  have h_low : j'.val ≤ 𝔰.ϱ := by
    by_contra! h_top
    have hj_high : 𝔰.ϱ < j.val := h.lt_iff_termDisc_ne_zero.2 (h'.lt_iff_termDisc_ne_zero.1 h_top)
    lia
  obtain ⟨i, hi⟩ : ∃ i : Fin (𝔰.ϱ + 1), i.val + 1 = j'.val := ⟨⟨j'.val - 1, by lia⟩, by lia⟩
  have hji : j.val ≤ i.val := by lia
  obtain ⟨x, y, hxy, -, hy_lead, h_above⟩ : PairOccursAt γ ζ 1 i := h_flag i hji
  have hZ : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-↑S.N * x 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hxy
  let y' : Fin j'.val → E := y ∘ castLE j'.is_le
  have hy'_ne : y' ≠ 0 := by
    intro h_zero
    have hy_zero : y i = 0 := congrFun h_zero ⟨i.val, by lia⟩
    simp [hy_lead] at hy_zero
  have h_kernel :
      (S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y' = 0 := by
    ext a
    have ha_top : castLE j'.is_le a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
    -- `y` vanishes outside the first `j'` indices, so the sum extends over all indices.
    have hy_vanish (b : Fin (𝔰.ϱ + 1)) (hb : b ∉ Set.range (castLE j'.is_le)) : y b = 0 := by
      have h_ge : j'.val ≤ b.val := by simpa using hb
      have hib : i < b := by lia
      exact (h_above b hib).2
    calc ((S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y') a
      _ = (S.frameProducts γ *ᵥ y) (castLE j'.is_le a) :=
        Fintype.sum_of_injective _ (castLE_injective j'.is_le) _ _
          (fun b hb ↦ by rw [hy_vanish b hb, mul_zero]) fun _ ↦ rfl
      _ = 0 := by simp [hZ, ha_top]
  have h_minor : leadingMinor (S.frameProducts γ) j' = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨y', hy'_ne, h_kernel⟩
  exact absurd h_minor h'.leadingMinor_ne_zero

end

end New.Filling

end GaugeDefs

/-!
## The hermitian form against a moved frame

Let `k` be an isometry and `n` a vector orthogonal to `f` and `k f`.
`New.Filling.isotropicRows_conjTranspose_mul_eq` expresses the conjugate transpose of the first `ϱ`
rows of the frame Gram matrix of `k`, applied to the `e`-coordinates of `n`, through the form `T` on
the middle parts.
-/

section FrameForm

open _root_.GRHReadable.Matrix _root_.Matrix

/-- Let `T` be a Gram matrix on the middle coordinates and `k` an isometry of `T.splitGram`, the
form made of `ϱ` hyperbolic pairs `e_a`, `e*_a` around `T`. Let the columns of `n` be orthogonal to
both frames `f` and `k f`: to `A` and `k A`, and to `z` and `k z`. Then the adjoint of the first `ϱ`
rows of the matrix `T.frameGram k` of products of `f` with `k f`, times minus the `e_a`-coordinates
`n.toRows₁` of `n`, is the matrix of `T`-products of the middle coordinates `frameMiddle k` of `k f`
with the middle coordinates `n.toRows₂.toRows₁` of `n`. -/
lemma New.Filling.isotropicRows_conjTranspose_mul_eq {R σ : Type*} [CommRing R] [StarRing R]
    {𝔰 : Shape} {T : 𝔰.Form R} {k : T.G} {n : Matrix 𝔰.BesselIndex σ R}
    (h_isotropic : (isotropicFramePair k)ᴴ * T.splitGram * n = 0)
    (h_z : zRowBlockDiagonal T * linkMatrix k * n = 0) :
    (isotropicRows (T.frameGram k))ᴴ * -n.toRows₁ =
      (frameMiddle k.val.val)ᴴ * T * n.toRows₂.toRows₁ := by
  rw [← framePair_last_eq_zRowBlockDiagonal_mul] at h_z
  ext l i
  -- The products with the `e_a` are the `e*`-coordinates of the column `i`, which therefore vanish.
  have h_eStar (a : Fin 𝔰.ϱ) : n (Sum.inr (Sum.inr a)) i = 0 := by
    simpa [mul_apply, splitGram, Matrix.one_apply, apply_ite star] using
      congrFun (congrFun h_isotropic (Sum.inl a)) i
  -- The entry is the product of the column `i` with the vector of index `l` of `k f`.
  have h_frame : ((framePair k)ᴴ * T.splitGram * n) (Sum.inr l) i = 0 := by
    induction l using Fin.lastCases with
    | last => exact congrFun (congrFun h_z (Sum.inr ())) i
    | cast a => exact congrFun (congrFun h_isotropic (Sum.inr a)) i
  simpa [mul_apply, splitGram, frameGram, h_eStar, neg_eq_iff_add_eq_zero,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.one_apply,
    fromBlocks_conjTranspose] using h_frame

end FrameForm

/-!
## The padded matrix with the last row of the products

For `γ` of cell rank `j`, keep the first `j` rows and the last row of the matrix of products, and
complete them by rows of the identity matrix. The determinant is the minor `S.subframeMinor j γ`,
and its norm is `minorNorm j γ` times a power of `N`. This expresses the gauges through `minorNorm`.
-/

section LastRow

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin

/-- If `B y` is the `i`-th basis vector, then putting `r` for the `i`-th row of `B` multiplies the
determinant by `r ⬝ᵥ y`. -/
lemma New.det_updateRow_of_mulVec_eq_single {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : Matrix n n R} {i : n} {y : n → R} (hy : B *ᵥ y = Pi.single i 1) (r : n → R) :
    (B.updateRow i r).det = r ⬝ᵥ y * B.det := by
  have h_col : B.adjugate *ᵥ Pi.single i 1 = B.det • y := by
    rw [← hy, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  calc (B.updateRow i r).det = (r ᵥ* B.adjugate) ⬝ᵥ Pi.single i 1 := by
        rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
          mulVec_transpose, dotProduct_single, mul_one]
    _ = r ⬝ᵥ y * B.det := by
        rw [← dotProduct_mulVec, h_col, dotProduct_smul, smul_eq_mul, mul_comm]

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-- Let the CM field `E` have `r = numInfPlaces E` infinite places and contain a primitive `5040`-th
root of unity. Let `N = S.N` be the prime of the data `S`. Let `γ` have cell rank `j`
(`S.HasCellRank j γ`); in particular the leading minor of order `j` of `Z` is nonzero. Here
`Z = S.frameProducts γ` is the matrix of hermitian products of the frame `f = (e₁,…,e_ϱ,z)` with
`γ f`. Keep the rows `a < j` and the last row (index `𝔰.top`) of `Z`, and put rows of the identity
matrix for the others. The absolute value of the norm to `ℚ` of the determinant is
`N ^ (2 r) * S.minorNorm j γ`. -/
lemma HasCellRank.abs_norm_det_updateRow_paddedLeading {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)}
    {γ : S.G E} [HasPrimitiveRoot5040 E] (h : S.HasCellRank j γ) :
    |(Algebra.norm ℚ ((paddedLeading j (S.frameProducts γ)).updateRow 𝔰.top
        (S.frameProducts γ 𝔰.top)).det : ℝ)| =
      S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ := by
  by_cases hj : 𝔰.ϱ < j.val
  · have h_row : S.frameProducts γ 𝔰.top = paddedLeading j (S.frameProducts γ) 𝔰.top := by
      ext b
      simp [paddedLeading, hj]
    rw [h_row, updateRow_eq_self, det_paddedLeading, minorNorm, show j.val - 𝔰.ϱ = 1 by omega,
      mul_one, mul_div_cancel₀ _ (by simp [S.N_prime.ne_zero])]
  -- Below the top rank, the last column `y` of the inverse of the padded matrix gives a shared
  -- vector `γ z + … = ζ z + …` with `ζ ζ̄ = 1`, and the last row of `Z` sends `y` to `-N ζ`.
  let y : Fin (𝔰.ϱ + 1) → E := col (paddedLeading j (S.frameProducts γ))⁻¹ 𝔰.top
  obtain ⟨x, hxy⟩ : ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y :=
    h.exists_shared_frame_vector (not_lt.1 hj)
  have h_padded : paddedLeading j (S.frameProducts γ) *ᵥ y = Pi.single 𝔰.top 1 := by
    simp only [y, ← mulVec_single_one, mulVec_mulVec, h.paddedLeading_mul_inv, one_mulVec]
  have hy_top : y 𝔰.top = 1 := by
    simpa [paddedLeading, mulVec, dotProduct, hj] using congrFun h_padded 𝔰.top
  have h_last : S.frameProducts γ 𝔰.top ⬝ᵥ y = -S.N * x 𝔰.top := by
    simpa [mulVec] using congrFun (frameProducts_mulVec_of_frameImage_eq hxy) 𝔰.top
  have h_unit (v : NumberField.InfinitePlace E) : ‖Φ v (x 𝔰.top)‖ ^ 2 = 1 := by
    simpa [hy_top, sq] using
      congrArg (fun t : E ↦ ‖Φ v t‖) (star_mul_last_eq_of_frameImage_eq hxy)
  rw [det_updateRow_of_mulVec_eq_single h_padded, det_paddedLeading, h_last, minorNorm,
    show j.val - 𝔰.ϱ = 0 by omega, abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
  simp [mul_pow, h_unit, Finset.prod_mul_distrib, ← pow_mul]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity.
Let `Z = S.frameProducts γ` be the matrix of products of the frame `f = (e₁, …, e_ϱ, z)` with `γ f`,
and let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of `f` and
`γ f` share a vector with leading coefficients `ζ` and `1` (one `ζ` with `ζ ζ̄ = 1`), the leading
minor `D_j` of order `j` of `Z` is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then
the absolute norm of `S.subframeMinor j γ`, the minor of `Z` on the first `j` rows and columns and
the last one, is `N ^ (2 r) * S.minorNorm j γ`. Here `N = S.N` is the prime of the data `S`, and
`S.minorNorm j γ` is the absolute norm of `D_j`, divided by `N ^ (2 r)` when `j = ϱ + 1`. -/
lemma HasCellRank.abs_norm_subframeMinor {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) :
    |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| = S.N ^ (2 * numInfPlaces E) * S.minorNorm j
      γ := by
  -- Completing the rows of the subframe by rows of the identity matrix keeps the determinant.
  have h_rows : of ((subframeIndices j).piecewise (S.frameProducts γ).row
      (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E).row) =
      (paddedLeading j (S.frameProducts γ)).updateRow 𝔰.top (S.frameProducts γ 𝔰.top) := by
    ext a b
    by_cases ha : a = 𝔰.top <;>
      simp [Finset.piecewise, row, paddedLeading, ha, ite_apply, Matrix.one_apply]
  rw [subframeMinor, ← det_piecewise_one_eq_submatrix_det, h_rows,
    hγ.abs_norm_det_updateRow_paddedLeading]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.isotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then the gauge
`𝗀♯ = S.minorGauge j c c' γ` is `N ^ r * S.minorNorm j γ` divided by the product of these indices at
`k` and at `k⁻¹`. -/
lemma HasCellRank.minorGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.minorGauge j c c' γ = S.N ^ numInfPlaces E * S.minorNorm j γ /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  have hN : (S.N : ℝ) ^ numInfPlaces E ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 S.N_prime.ne_zero)
  -- The norm of the minor has the factor `N ^ (2 r)`, and one `N ^ r` cancels.
  have h_norm : |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| =
      S.N ^ numInfPlaces E * S.minorNorm j γ * S.N ^ numInfPlaces E := by
    rw [hγ.abs_norm_subframeMinor]
    ring
  rw [minorGauge, h_norm, mul_div_mul_right _ _ hN]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Let `m` be the
larger of `N ^ r * S.minorNorm j γ` and `S.termDiscNorm γ`, the product of the absolute values of
`𝗀(γ) = S.termDisc γ` at the infinite places. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.isotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then
`S.maxGauge j c c' γ` is `m` divided by the product of these indices at `k` and at `k⁻¹`. -/
lemma HasCellRank.maxGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.maxGauge j c c' γ = (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  rw [maxGauge, hγ.minorGauge_eq, ← max_div_div_right (by positivity), max_comm]
  by_cases h_disc : S.termDisc γ = 0
  · simp [termDiscNorm, h_disc]
  · -- At the top rank both indices are `1`.
    obtain rfl : j = ⊤ := hγ.unique (hasCellRank_last h_disc)
    simp [isotropicRowsIndex_top]

end New.Filling

end LastRow

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.OrthogonalLifts
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonal lifts and the two isotropic lists of a link

Let `γ` have cell rank `j`, let `Λ` be the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, and let `z` be the last vector of the frame, of norm `-N`. This file defines
orthogonal lifts of a basis `v` of the link of `γ`. These are vectors orthogonal to `A` and `γ A`
over the columns of `(0 | v)`, whose first columns form a basis of `I`. It proves that such lifts
exist and that they are isometric to `v` for `S.linkMetric` after a correction by their products
with `z` and `γ z`. It then adjoins two vectors `z'`, `z''` of norm `N` and computes the
discriminant of the isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`. It also
shows that `torsionIndex k` divides the index of the classes of the `e_a` and `k e_a` in the
integral vectors of their span, for finite-adelic `k`.

Notions from other files:
* `framePair γ` has the columns `e₁, …, e_ϱ, z` and their images under `γ`;
  `isotropicFramePair γ` leaves out `z` and `γ z`.
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `NormOnePairOccursFrom j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `isotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `torsionIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.

## Main definitions and results

* `New.Filling.IsOrthogonalLift`, `New.Filling.exists_orthogonal_lift`: orthogonal lifts of a basis
  of the link, and their existence for `γ` of cell rank `j`.
* `New.Filling.abs_norm_det_gram_eq_abs_norm_subframeMinor_sq`,
  `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex`: the discriminant of the two lists, and
  a divisor of the index attached to the classes of the `e_a` and `k e_a`, `a < j`.
-/

namespace New.Filling

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Equiv _root_.Fin _root_.Matrix.Fin _root_.Algebra _root_.Sum _root_.Submodule _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### A basis of `I` and lifts of a basis of the link -/

/-- Let `γ` have cell rank `j`. For any `d`, some vector of `A ∩ γ A`, where `A` is the span of the
isotropic `e_a`, has the coordinates `d a` at the indices `a ≥ j`. It is given by its coefficients
`x` in the frame `e₁, …, e_ϱ, z` (the columns of `frameImage 1`, `z` at the index `𝔰.top`), those of
its image under `γ⁻¹` being `y`. -/
lemma HasCellRank.exists_isotropic_inter_vector (hj : S.HasCellRank j γ) (d : Fin 𝔰.ϱ → E) :
    ∃ x y : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
      (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a) ∧
      γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y := by
  by_cases h_low : j.val ≤ 𝔰.ϱ
  · obtain ⟨h_form, -, -⟩ := hj
    obtain ⟨y, x, hx, hxy⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_form.inv (snoc d 0)
    have hx_top : x 𝔰.top = 0 := (hx 𝔰.top h_low).trans (snoc_last ..)
    have h_last : star (y 𝔰.top) * y 𝔰.top = star (x 𝔰.top) * x 𝔰.top :=
      star_mul_last_eq_of_frameImage_eq hxy
    have hy_top : y 𝔰.top = 0 := by simpa [hx_top] using h_last
    have h_frame : γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
      (frameImage_mulVec _ x).symm.trans hxy.symm
    refine ⟨x, y, hx_top, hy_top, fun a ha ↦ ?_, h_frame⟩
    simpa using hx a.castSucc ha
  · exact ⟨0, 0, rfl, rfl, fun a ha ↦ by omega, by simp⟩

/-- Let `A` be the span of the isotropic basis vectors `e₁, …, e_ϱ`, and let `e*_b` be the isotropic
basis vector dual to `e_b`. If `γ` has cell rank `j` and the columns of `v` span its link, then `v`
has an orthogonal lift `u`: its columns are orthogonal to `A` and `γ A`, their images in the link
are the columns of `(0 | v)`, and their products with the `e*_b`, `b ≥ j`, form the matrix
`(1 | 0)`. -/
lemma exists_orthogonal_lift [Fintype τ] [DecidableEq τ] (hj : S.HasCellRank j γ)
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hL : colSpan v = link γ) :
    ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E, IsOrthogonalLift j γ v u := by
  let r : IndexBelow j ⊕ IndexNotBelow j ≃ Fin 𝔰.ϱ := sumCompl fun a : Fin 𝔰.ϱ ↦ a.1 < j
  let m : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) E := isotropicFramePair γ
  let s : Matrix 𝔰.BesselIndex (IndexNotBelow j) E := eStarCols E j
  -- The three conditions form one linear system, solved column by column.
  have hcol (b : IndexNotBelow j ⊕ τ) :
      ((fromRows 0 (fromCols 0 v)).fromRows (fromCols (diagonal 1) 0)).col b ∈
        colSpan (((mᴴ * S.ratGram).fromRows (linkMatrix γ)).fromRows (sᴴ * S.ratGram)) := by
    have hv_col : (fromCols 0 v).col b ∈ colSpan v := by
      rcases b with b | b
      · exact zero_mem (colSpan v)
      · exact ⟨Pi.single b 1, v.mulVec_single_one b⟩
    -- A vector `t` meets the first two conditions, as the column of `(0 | v)` lies in the link.
    obtain ⟨t, ht, ht_link⟩ : ∃ t : 𝔰.BesselIndex → E,
        t ∈ ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker ∧
          linkMatrix γ *ᵥ t = (fromCols 0 v).col b :=
      mem_map.1 (hL.le hv_col)
    obtain ⟨ht_eStar, ht_inv_eStar⟩ := orthogonal_isotropicFramePair_iff.1 ht
    let target : Fin 𝔰.ϱ → E := fun a ↦
      fromRows (0 : Matrix (IndexBelow j) (IndexNotBelow j ⊕ τ) E) (fromCols 1 0) (r.symm a) b
    -- A vector of `A ∩ γ A` corrects the coordinates at the indices `≥ j`.
    obtain ⟨x, y, hx_top, hy_top, hx, hframe⟩ : ∃ x y : Fin (𝔰.ϱ + 1) → E,
        x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
          (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = target a - t (inl a)) ∧
          γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
      hj.exists_isotropic_inter_vector (target - t ∘ inl)
    use t + frameImage 1 *ᵥ x
    have h_orth : (mᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) = 0 := by
      refine LinearMap.mem_ker.1 (orthogonal_isotropicFramePair_iff.2 ?_)
      rw [mulVec_add, hframe]
      simpa [frameImage_one_mulVec, ht_eStar] using ht_inv_eStar
    have h_link_zero : linkMatrix γ *ᵥ (frameImage 1 *ᵥ x) = 0 := by
      rw [linkMatrix, fromRows_mulVec]
      ext (i | i)
      · change ((1 : S.G E).val.val *ᵥ frameImage 1 *ᵥ x) (inr (inl i)) = 0
        rcases i with i | i <;> simp [frameImage_one_mulVec, hx_top]
      · change (γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x) (inr (inl i)) = 0
        rw [hframe]
        rcases i with i | i <;> simp [frameImage_one_mulVec, hy_top]
    have h_dual : (sᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) =
        (fromCols (diagonal 1) 0).col b := by
      ext a
      -- The product with `e*_a` reads off the coordinate at `e_a`, where `x` is `target - t`.
      simpa [s, r, target, eStarCols, frameImage_one_mulVec, init, mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, eq_sub_iff_add_eq'] using hx a.1 (not_lt.1 a.2)
    rw [mulVecLin_apply, fromRows_mulVec, fromRows_mulVec, h_orth,
      mulVec_add, h_link_zero, ht_link, add_zero, h_dual]
    ext ((a | a) | a) <;> rfl
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E,
      ((mᴴ * S.ratGram).fromRows (linkMatrix γ)).fromRows (sᴴ * S.ratGram) * u =
        (fromRows 0 (fromCols 0 v)).fromRows (fromCols (diagonal 1) 0) :=
    exists_mul_eq_of_col_mem_range hcol
  obtain ⟨⟨h_orth, h_link⟩, h_dual⟩ :
      (mᴴ * S.ratGram * u = 0 ∧ linkMatrix γ * u = fromCols 0 v) ∧
        sᴴ * S.ratGram * u = fromCols (diagonal 1) 0 := by
    simpa only [fromRows_mul, fromRows_ext_iff] using hu
  exact ⟨u, h_orth, h_link, h_dual⟩

section OrthogonalLift

variable {τ : Type} {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E}

/-- If `u` is an orthogonal lift (`IsOrthogonalLift j γ v u`), its first columns `u.toCols₁` are
orthogonal, for the form `S.ratGram`, to the columns of `isotropicFramePair γ`, which span `A` and
`γ A`. -/
lemma IsOrthogonalLift.orthogonal_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.orthogonal

/-- The map `linkMatrix γ` kills the first columns of an orthogonal lift. -/
lemma IsOrthogonalLift.linkMatrix_mul_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    linkMatrix γ * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.linkMatrix_mul

/-- The first columns of an orthogonal lift lie in `A`. -/
lemma IsOrthogonalLift.toCols₁_eq_fromRows (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ = fromRows u.toCols₁.toRows₁ 0 := by
  ext (a | a | a) y
  · rfl
  · simpa [linkMatrix, Matrix.mul_apply, Matrix.one_apply] using
      congrFun₂ hu.linkMatrix_mul_toCols₁ (inl a) y
  · simpa [Matrix.mul_apply, Matrix.one_apply, splitGram, apply_ite star] using
      congrFun₂ hu.orthogonal_toCols₁ (inl a) y

/-- The first columns of an orthogonal lift are orthogonal to the frame `γ e_a`, `γ z`. This is
stated for their coordinates in `A` and the products of the `e_a` with that frame. -/
lemma IsOrthogonalLift.conjTranspose_isotropicRows_mul_eq_zero (hu : IsOrthogonalLift j γ v u) :
    (isotropicRows (S.frameProducts γ))ᴴ * u.toCols₁.toRows₁ = 0 := by
  have h_last : zRowBlockDiagonal (S.ratMiddle E) * linkMatrix γ * u.toCols₁ = 0 := by
    rw [Matrix.mul_assoc, hu.linkMatrix_mul_toCols₁, Matrix.mul_zero]
  have h_middle : u.toCols₁.toRows₂.toRows₁ = 0 :=
    congrArg (fun M ↦ M.toRows₂.toRows₁) hu.toCols₁_eq_fromRows
  rw [← neg_eq_zero, ← Matrix.mul_neg,
    isotropicRows_conjTranspose_mul_eq hu.orthogonal_toCols₁ h_last, h_middle, Matrix.mul_zero]

/-- The first columns of an orthogonal lift are orthogonal to both frames `e_a`, `z` and `γ e_a`,
`γ z`. -/
lemma IsOrthogonalLift.toCols₁_mul_framePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * framePair γ = 0 := by
  have h_image : u.toCols₁.toRows₁ᴴ * isotropicRows (S.frameProducts γ) = 0 := by
    simpa using congrArg conjTranspose hu.conjTranspose_isotropicRows_mul_eq_zero
  rw [hu.toCols₁_eq_fromRows]
  ext a (b | b)
  · cases b using lastCases <;> simp [Matrix.mul_apply, Matrix.one_apply, splitGram]
  · simpa [Matrix.mul_apply, Matrix.one_apply, frameGram, splitGram, mul_comm] using
      congrFun₂ h_image a b

/-- The first columns of an orthogonal lift are orthogonal to all its columns. -/
lemma IsOrthogonalLift.toCols₁_mul_self (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u = 0 := by
  have h_row (a : Fin 𝔰.ϱ) (b : IndexNotBelow j ⊕ τ) : u (inr (inr a)) b = 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, splitGram, apply_ite star] using
      congrFun₂ hu.orthogonal (inl a) b
  conv_lhs => rw [hu.toCols₁_eq_fromRows]
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply, splitGram, h_row]

/-- The isometry: the Gram matrix of the lifts of `v`, corrected by `N⁻¹` times their products with
`z` and `γ z`, is the Gram matrix of `v` for the positive form `S.linkMetric` on pairs of middle
coordinates. -/
lemma IsOrthogonalLift.gram_add_border (hu : IsOrthogonalLift j γ v u) :
    u.toCols₂ᴴ * S.ratGram * u.toCols₂ + (S.N⁻¹ : E) •
        (((lastPair γ)ᴴ * S.ratGram * u.toCols₂)ᴴ * ((lastPair γ)ᴴ * S.ratGram * u.toCols₂)) =
      vᴴ * S.linkMetric * v := by
  -- On vectors orthogonal to `A` and `γ A` the form factors through `linkMatrix γ`.
  classical
  have h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    congrArg toCols₂ hu.orthogonal
  have h_link : linkMatrix γ * u.toCols₂ = v := congrArg toCols₂ hu.linkMatrix_mul
  have h_half : vᴴ * fromBlocks ((2⁻¹ : E) • S.ratMiddle E) 0 0 ((2⁻¹ : E) • S.ratMiddle E) * v =
      u.toCols₂ᴴ * S.ratGram * u.toCols₂ := by
    -- the product formula for `linkMatrix γ`, with the scalars `2⁻¹` and `-2⁻¹`
    have h := gram_linkMatrix_mul h_orth h_orth 2⁻¹ (-2⁻¹)
    rw [neg_neg, mul_inv_cancel, OneMemClass.coe_one, Units.val_one, Matrix.one_mul, ← sub_smul,
      show (2⁻¹ - -2⁻¹ : E) = 1 by norm_num, one_smul, h_link] at h
    exact h
  have h_last :
      (lastPair γ)ᴴ * S.ratGram * u.toCols₂ = zRowBlockDiagonal (S.ratMiddle E) * v := by
    rw [framePair_last_eq_zRowBlockDiagonal_mul, Matrix.mul_assoc, h_link]
  rw [← h_half, h_last, linkMetric]
  simp [fromBlocks_smul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

end OrthogonalLift

/-! ### The two lists and their index -/

/-- Take the Gram matrix of the vectors `e_a`, `γ e_a` (`a < j`), `z`, `γ z`, and add `N` to the
diagonal entries of `z` and `γ z`. The norm to `ℚ` of its determinant has the absolute value
`(Nm δ_*)²`, where `δ_* = S.subframeMinor j γ` is the determinant of the products of the subframe
`(e_a, z)`, `a < j`, with its image under `γ`. -/
lemma abs_norm_det_gram_eq_abs_norm_subframeMinor_sq :
    |(norm ℚ ((fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
        fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)).det : ℝ)| =
      |(norm ℚ (S.subframeMinor j γ) : ℝ)| ^ 2 := by
  set G : Matrix ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit)
    ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
    fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  let index : IndexBelow j ⊕ Unit → Fin (𝔰.ϱ + 1) := Sum.elim (·.1.castSucc) fun _ ↦ 𝔰.top
  let position : (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
    Sum.elim (.map (·.1.castSucc) (·.1.castSucc)) (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top)
  let C : Matrix (IndexBelow j ⊕ Unit) (IndexBelow j ⊕ Unit) E :=
    (S.frameProducts γ).submatrix index index
  have h_mem (x : IndexBelow j ⊕ Unit) : index x ∈ subframeIndices j := by
    rcases x with x | x
    · simp [index, x.2]
    · simp [index]
  have h_bijective : Function.Bijective fun x ↦ (⟨index x, h_mem x⟩ : subframeIndices j) := by
    refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · -- The index of `e_a` is never the last one, that of `z`.
      rintro (x | x) (x' | x') h <;>
        simp_all [index, Subtype.ext_iff, (castSucc_lt_last _).ne, (castSucc_lt_last _).ne']
    · cases a using lastCases with
      | last => exact ⟨inr (), rfl⟩
      | cast a => exact ⟨inl ⟨a, by simpa using ha⟩, rfl⟩
  have hC : C.det = S.subframeMinor j γ :=
    det_submatrix_equiv_self (.ofBijective _ h_bijective)
      ((S.frameProducts γ).submatrix Subtype.val Subtype.val)
  -- Order the vectors list by list, and exchange the two halves of the rows.
  let e : (IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit) ≃
      (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit :=
    sumSumSumComm (IndexBelow j) Unit (IndexBelow j) Unit
  let swap : Perm ((IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit)) :=
    sumComm (IndexBelow j ⊕ Unit) (IndexBelow j ⊕ Unit)
  have h_blocks : (G.submatrix e e).submatrix swap id = fromBlocks Cᴴ 0 0 C := by
    have h_gram : (framePair γ)ᴴ * S.ratGram * framePair γ =
        fromBlocks (single 𝔰.top 𝔰.top (-S.N : E)) (S.frameProducts γ) (S.frameProducts γ)ᴴ
          (single 𝔰.top 𝔰.top (-S.N : E)) := gram_framePair _ (by simp) γ
    have h_entry (x y : (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) : G x y =
        ((framePair γ)ᴴ * S.ratGram * framePair γ) (position x) (position y) +
          fromBlocks 0 0 0 ((S.N : E) • 1) x y := by
      rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> rfl
    ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
      simp [h_entry, h_gram, C, e, swap, index, position, (castSucc_lt_last _).ne']
  have h_det : Perm.sign swap * G.det = star C.det * C.det := by
    rw [← det_submatrix_equiv_self e G, ← det_permute, h_blocks, det_fromBlocks_zero₂₁,
      det_conjTranspose]
  rw [← hC]
  simpa [sq, abs_norm_eq_prod_norm_sq, abs_unit_intCast] using
    congrArg (fun x : E ↦ |(norm ℚ x : ℝ)|) h_det

section Index

variable {k : S.GFin} {σ μ : Type} [Fintype σ] [Fintype μ] [DecidableEq μ]
  {ι : Matrix 𝔰.BesselIndex σ (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)}

/-- Let `M` and `P` be matrices over the finite adeles `𝔸f E`, and call a vector integral if its
entries lie in the ring `Ô E` of integral finite adeles. Suppose that the columns of `P` lie in the
`𝔸f E`-span of those of `M`. Then the index of the `Ô E`-span `colLattice M` of the columns of `M`
in the integral vectors of the span of `P` divides the index of the integral vectors in the module
`preimageLattice M` of the `y` with `M y` integral. -/
lemma submoduleIndex_colLattice_dvd_preimageLattice {μ : Type} [Fintype μ] [DecidableEq μ]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {M : Matrix μ α (𝔸f E)} {P : Matrix μ β (𝔸f E)}
    (h_span : ∀ x : β, P.col x ∈ colSpan M) :
    submoduleIndex (colLattice (Ô E) M)
        (intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)) ∣
      submoduleIndex (intVectors (Ô E) α) (preimageLattice (Ô E) M) := by
  refine submoduleIndex_dvd_of_le (M.mulVecLin.restrictScalars (Ô E))
    (fun x hx ↦ ⟨x, hx, rfl⟩) fun x ⟨hx_int, hx_span⟩ ↦ mem_sup_left ?_
  obtain ⟨y, rfl⟩ : x ∈ colSpan M := by
    choose w hw using h_span
    have h_eq : M * (of w)ᵀ = P := ext_col hw
    obtain ⟨y, rfl⟩ := hx_span
    exact ⟨(of w)ᵀ *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, h_eq, mulVecLin_apply]⟩
  exact ⟨y, hx_int, rfl⟩

/-- Let `k` be finite-adelic, acting on the standard lattice with Gram matrix
`latticeMiddle.splitGram`. The products of the vectors `k e₁, …, k e_ϱ, k z` with the `e_a` form the
conjugate transpose of the rows `isotropicRows` of the `e_a` in the matrix `frameGram k` of frame
products, and those with the `k e_a` vanish. -/
lemma toRows₂_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₂ =
      fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · simp [frameGram, splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · have h_form : k.val.valᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k.val.val =
        (S.latticeMiddle (𝔸f E)).splitGram := k.2
    refine (congrFun₂ h_form _ _).trans ?_
    cases a using lastCases <;> simp

/-- Let `k` be finite-adelic. The products of the vectors `e₁, …, e_ϱ, z` with the `e_a` vanish,
and those with the `k e_a` form the conjugate transpose of the rows `isotropicRows` of the `e_a` in
the matrix of frame products of `k⁻¹`. -/
lemma toRows₁_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₁ =
      fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · cases a using lastCases <;>
      simp [splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · rw [frameGram_inv]
    simp [frameGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]

/-- Let `(ι, B, q)` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)`, with `B` indexed by `μ`. Suppose `Λ ∩ I` lies
in the lattice of the columns `e_a`, `k e_a` of `isotropicFramePair k` and is orthogonal to them.
Then the torsion index `S.torsionIndex k` divides the index of the classes `q e_a`, `q k e_a` in
the integral vectors of their span. Here `Λ` is the standard lattice of integral vectors, `I` is the
span of the columns of `ι`, and the vectors `k e_a` are assumed integral. -/
lemma torsionIndex_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (isotropicFramePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k)) :
    S.torsionIndex k ∣ submoduleIndex (colLattice (Ô E) (q * isotropicFramePair k))
      (intVectors (Ô E) μ ⊓ (colSpan (q * isotropicFramePair k)).restrictScalars (Ô E)) := by
  classical
  obtain ⟨l, hl_int, hl⟩ := hq.exists_eq_add
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  -- A vector in the span of the `e_a` and `k e_a` differs from the representative of its class by
  -- a vector of `I`.
  have h_class (y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E) : isotropicFramePair k *ᵥ y =
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y + B *ᵥ P *ᵥ y := by
    simp only [mulVec_mulVec, ← add_mulVec]
    rw [← hl h_orth]
  -- For `y` with `isotropicFramePair k *ᵥ y` integral, the correction in `I` is in the lattice of
  -- the `e_a` and `k e_a`.
  have h_correction {y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E}
      (hy : isotropicFramePair k *ᵥ y ∈ intVectors (Ô E) 𝔰.BesselIndex) :
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k) :=
    colLattice_le hι ⟨_, hl_int.mulVec hy, rfl⟩
  -- `B` maps the classes to representatives, which are congruent to the vectors modulo `ι`.
  refine submoduleIndex_dvd_of_le (B.mulVecLin.restrictScalars (Ô E)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    change B *ᵥ P *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k)
    rw [eq_sub_of_add_eq' (h_class y).symm]
    exact sub_mem ⟨y, hy, rfl⟩ (h_correction (hk.mulVec hy))
  · rintro _ ⟨hx, y, rfl⟩
    rw [mulVecLin_apply, h_class y]
    refine add_mem (mem_sup_right (h_correction hx))
      (mem_sup_left ⟨P *ᵥ y, ⟨?_, y, rfl⟩, rfl⟩)
    rw [← mulVec_mulVec]
    exact hq.isIntMatrix_coord.mulVec hx

/-- Let `k` be a finite-adelic element such that the frame `e₁, …, e_ϱ, z` and its image under `k`
(`framePair k`) are integral. Let `Λ` be the standard lattice of integral vectors and `I` the span
of the columns of `ι`. Let these columns be a basis of `Λ ∩ I`, orthogonal to the frame and its
image under `k` and in the lattice of the `e_a` and `k e_a`, and let `q` give the classes in
`(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that the classes of the `e_a` and `k e_a` with `a < j` span those of
all `e_a` and `k e_a`. Consider the module `preimageLattice` of the coefficient vectors `y` for
which the combination `(q * listPair j k) y` of the classes with `a < j` is integral. Then the index
of the integral coefficient vectors in it (`0` if infinite) is a multiple of the product of
`S.isotropicRowsIndex j k`, `S.isotropicRowsIndex j k⁻¹` and the torsion index
`S.torsionIndex k`. -/
lemma isotropicRowsIndex_mul_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (framePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k))
    (h_span : ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k)) :
    S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
        (preimageLattice (Ô E) (q * listPair j k)) := by
  -- The chain `L₁ ⊆ L₂ ⊆ L₃ ⊆ L₄` adds in turn the classes of the `e_a`, those of the `k e_a`, and
  -- the integral vectors of their span. Each step has an index divisible by one of the factors.
  classical
  set J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  let L₁ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) (q * listPair j k)
  let L₂ : Submodule (Ô E) (μ → 𝔸f E) :=
    colLattice (Ô E) (P.submatrix id (.map id (Subtype.val : IndexBelow j → Fin 𝔰.ϱ)))
  let L₃ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) P
  let L₄ : Submodule (Ô E) (μ → 𝔸f E) :=
    intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)
  have h_herm : Jᴴ = J := (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  have h_pair : ιᴴ * J * isotropicFramePair k = 0 :=
    congrArg (fun M ↦ M.submatrix id (Sum.map castSucc castSucc)) h_orth
  -- The products with the two frames are defined on classes.
  have h_products : (framePair k)ᴴ * J * B * P = (framePair k)ᴴ * J * isotropicFramePair k :=
    hq.mul_basis_mul_coord (orthogonal_symm h_herm h_orth) h_pair
  have h_first : S.isotropicRowsIndex j k ∣ submoduleIndex L₁ L₂ := by
    let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) := ((framePair k)ᴴ * J * B).toRows₂
    have h_image : φ * P = fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 :=
      (congrArg toRows₂ h_products).trans (toRows₂_gram_framePair_isotropicFramePair k)
    have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ P.col x =
        (fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0).col x :=
      congrArg (Matrix.col · x) h_image
    refine submoduleIndex_dvd_of_le (mulVecBilin ℕ _ φ) (colLattice_le ?_)
      (colLattice_le fun a ↦ mem_sup_left ⟨_, col_mem_colLattice (inl a), h_col (inl a)⟩)
    rintro (a | a)
    · change φ *ᵥ P.col (inl a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact col_mem_colLattice a
    · change φ *ᵥ P.col (inr a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact zero_mem _
  have h_second : S.isotropicRowsIndex j k⁻¹ ∣ submoduleIndex L₂ L₃ := by
    let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) := ((framePair k)ᴴ * J * B).toRows₁
    have h_frame : φ * P =
        fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ :=
      (congrArg toRows₁ h_products).trans (toRows₁_gram_framePair_isotropicFramePair k)
    have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ P.col x =
        (fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ).col x :=
      congrArg (Matrix.col · x) h_frame
    refine submoduleIndex_dvd_of_le (mulVecBilin ℕ _ φ) (colLattice_le ?_)
      (colLattice_le fun a ↦ mem_sup_left ⟨_, col_mem_colLattice (inr a), h_col (inr a)⟩)
    rintro (a | a)
    · change φ *ᵥ P.col (inl a) ∈ colLattice (Ô E) _
      rw [h_col]
      exact zero_mem _
    · change φ *ᵥ P.col (inr a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact col_mem_colLattice a
  have hk' : IsIntMatrix (Ô E) (isotropicFramePair k) := fun a b ↦ hk a _
  have h_torsion : S.torsionIndex k ∣ submoduleIndex L₃ L₄ :=
    torsionIndex_dvd_submoduleIndex hq hk' h_pair hι
  have h₁₂ : L₁ ≤ L₂ := colLattice_le fun x ↦ by
    rcases x with a | a
    · exact col_mem_colLattice (inl a.1)
    · exact col_mem_colLattice (inr a)
  have h₂₃ : L₂ ≤ L₃ := colLattice_le fun x ↦ col_mem_colLattice _
  have h₃₄ : L₃ ≤ L₄ :=
    le_inf (colLattice_le fun x a ↦ hq.isIntMatrix_coord.mul hk' a x) LinearMap.map_le_range
  have h_chain : submoduleIndex L₁ L₂ * submoduleIndex L₂ L₃ * submoduleIndex L₃ L₄ =
      submoduleIndex L₁ L₄ := by
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _ h₁₂ h₂₃,
      AddSubgroup.relIndex_mul_relIndex _ _ _ (h₁₂.trans h₂₃) h₃₄]
  exact (mul_dvd_mul (mul_dvd_mul h_first h_second) h_torsion).trans
    (h_chain.dvd.trans (submoduleIndex_colLattice_dvd_preimageLattice h_span))

end Index

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.LinkLattice
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lattice of a link

Let `γ` be a term of cell rank `j`, `Λ` the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, `z` the last vector of the frame, of norm `-N`, and `M = S.M` the level of the
congruence group. The vectors of `Λ` orthogonal to `A` and `γ A` give a lattice `L¹` in the link of
`γ`, and those whose `e_a`-coordinates are divisible by `M` give the lattice `L⁺_γ`. The lattice
`L¹` is realized as an orthogonal complement: adjoin two vectors `z'`, `z''` of norm `N` to the
unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)` (`New.IsQuotientBasis`), and take the complement of the
isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`.

Notions from other files:
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `NormOnePairOccursFrom j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `isotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `torsionIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.
* `isotropicFramePair γ` has the columns `e₁, …, e_ϱ` and their images under `γ`.
* `New.Filling.IsOrthogonalLift` (earlier file): vectors orthogonal to `A` and `γ A` over the
  columns of `(0 | v)`, whose first columns are a basis of `I`.

## Main definitions and results

* `New.Filling.exists_lifts_linkDiscSq_le`: the discriminant of `L¹`.
* `New.Filling.exists_hasLevelLifts_linkDiscSq_le`: the discriminant of `L⁺_γ`.
-/

namespace New.Filling

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Equiv _root_.Fin _root_.Matrix.Fin _root_.Algebra _root_.Sum _root_.Submodule _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### The discriminant of `L¹` -/

/-- The first columns of an orthogonal lift, a basis of `I = A ∩ γ A`, extend to a basis of `I^⊥`
over `E` for the form `S.ratGram`: for some `y` the columns of `(u₁ | y)`, with `u₁` these first
columns, have a left inverse, are orthogonal to `I`, and are as many as the dimension of `I^⊥`. -/
lemma IsOrthogonalLift.exists_basis_orthogonal {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u) :
    ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E), HasLeftInv (fromCols u.toCols₁ y) ∧
      u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
      card 𝔰.BesselIndex = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) := by
  -- The pairing with `u₁` is onto, as the vectors `e*_b`, `b ≥ j`, are dual to `u₁`, so its kernel
  -- `I^⊥` has the codimension `card (IndexNotBelow j)`. It contains the columns of `u₁`.
  let φ : (𝔰.BesselIndex → E) →ₗ[E] IndexNotBelow j → E :=
    (u.toCols₁ᴴ * S.ratGram).mulVecLin
  have h_dual : (eStarCols E j)ᴴ * S.ratGram * u.toCols₁ = 1 := congrArg toCols₁ hu.dual
  have h_self : u.toCols₁ᴴ * S.ratGram * u.toCols₁ = 0 := congrArg toCols₁ hu.toCols₁_mul_self
  have h_le : colSpan u.toCols₁ ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    simp [φ, mulVec_mulVec, ← Matrix.mul_assoc, h_self]
  have h_det : ((eStarCols E j)ᴴ * S.ratGram * u.toCols₁).det ≠ 0 := by simp [h_dual]
  obtain ⟨r, y, h⟩ := exists_isKernelExtension h_det h_le
  refine ⟨r, y, h.hasLeftInv, mul_eq_zero_of_colSpan_le_ker h.colSpan_fromCols.le, ?_⟩
  have h_right : u.toCols₁ᴴ * S.ratGram * eStarCols E j = 1 := by
    simpa [Matrix.mul_assoc, Floors.IsHermitianUnit.conjTranspose_eq] using congrArg conjTranspose
      h_dual
  have h_range : φ.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x ↦ ⟨eStarCols E j *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, h_right, one_mulVec]
  have h_ker : Module.finrank E φ.ker = card (IndexNotBelow j ⊕ Fin r) := by
    rw [card_eq_finrank_colSpan h.hasLeftInv, h.colSpan_fromCols]
  calc
    card 𝔰.BesselIndex = Module.finrank E (𝔰.BesselIndex → E) :=
      (Module.finrank_fintype_fun_eq_card E).symm
    _ = Module.finrank E φ.range + Module.finrank E φ.ker :=
      φ.finrank_range_add_finrank_ker.symm
    _ = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) := by
      rw [h_range, finrank_top, h_ker, Module.finrank_fintype_fun_eq_card, add_comm]

section Classes

variable {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {μ : Type} [Fintype μ] [DecidableEq μ]
  {a : GL (IndexNotBelow j) (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)} {ρ ρ' : Type}
  {t : Matrix 𝔰.BesselIndex ρ E} {t' : Matrix 𝔰.BesselIndex ρ' E}

/-- Let the first columns `u₁` of `u` span `I`. If the rational vectors `t` are orthogonal to `I`,
then in the lattice coordinates `S.classCoord c` of the class `c` they are orthogonal to every
adelic basis `u₁ a` of `I`. -/
lemma classCoord_orthogonal (ht : u.toCols₁ᴴ * S.ratGram * t = 0)
    (a : GL (IndexNotBelow j) (𝔸f E)) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t) = 0 := by
  classical
  rw [conjTranspose_mul, Matrix.mul_assoc a.valᴴ, Matrix.mul_assoc a.valᴴ, classCoord_gram, ht]
  simp

/-- Let `c` be a class in `S.Classes`, `Λ` its lattice, and `I` the span of the first columns
`u.toCols₁` of the rational matrix `u`. In `S.classCoord c`-coordinates, the invertible `a` turns
`u.toCols₁` into a basis of `Λ ∩ I`. Let `B` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` with coordinates `q`.
Take rational `t`, `t'` orthogonal to `I` for `S.ratGram`. Then their classes `classOf c q t`,
`classOf c q t'` have products for `Bᴴ * splitGram * B` equal to `tᴴ * S.ratGram * t'`, embedded in
the finite adeles by `finAdeleMatrix`. -/
lemma gram_classOf
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (ht : u.toCols₁ᴴ * S.ratGram * t = 0) (ht' : u.toCols₁ᴴ * S.ratGram * t' = 0) :
    (classOf c q t)ᴴ * (Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B) * classOf c q t' =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by
  classical
  have h_herm : (S.latticeMiddle (𝔸f E)).splitGramᴴ = (S.latticeMiddle (𝔸f E)).splitGram :=
    (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  rw [hq.gram_coord h_herm (classCoord_orthogonal ht a) (classCoord_orthogonal ht' a),
    classCoord_gram]

/-- If `u` is an orthogonal lift (`New.Filling.IsOrthogonalLift`), its first columns, a basis of
`I = A ∩ γ A`, are orthogonal to the others for the form `S.ratGram`. -/
lemma IsOrthogonalLift.toCols₁_mul_toCols₂ (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 :=
  congrArg toCols₂ hu.toCols₁_mul_self

/-- The first columns of an orthogonal lift are orthogonal to the `e_a` and the `γ e_a`. -/
lemma IsOrthogonalLift.toCols₁_mul_isotropicFramePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- The first columns of an orthogonal lift are orthogonal to `z` and `γ z`, for `z` the last
vector of the frame. -/
lemma IsOrthogonalLift.toCols₁_mul_lastPair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- In the lattice coordinates of the class `c`, the vectors `e_a`, `γ e_a`, `a < j`, are the
vectors `e_a`, `k e_a` for `k = S.translateByClassReps c c' γ`. -/
lemma classCoord_mul_listPair :
    S.classCoord c * finAdeleMatrix (listPair j γ) = listPair j (S.translateByClassReps c c' γ) :=
  Matrix.ext fun x _ ↦ congrFun₂ classCoord_mul_isotropicFramePair x _

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)` of the lattice `Λ` of the class `c`. The representatives `B q t` of the
classes of the lifts `t = u.toCols₂` of `v` are adelic combinations `u w` of the columns of `u`, and
`linkMatrix γ` again sends them to the columns of `v`. -/
lemma IsOrthogonalLift.exists_mul_classOf_eq_and_linkMatrix_mul_eq [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q) :
    ∃ w : Matrix (IndexNotBelow j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w ∧
      finAdeleMatrix (linkMatrix γ * u) * w = finAdeleMatrix v := by
  -- A vector `x` orthogonal to `I` is `ι (l x) + B (q x)`, for the basis `ι` of `I`.
  obtain ⟨l, -, hl⟩ := hq.exists_eq_add
  set t : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix u.toCols₂
  have h_split : S.classCoord c * finAdeleMatrix u =
      fromCols (S.classCoord c * finAdeleMatrix u.toCols₁) t :=
    (fromCols_toCols _).symm
  have h_class : t = S.classCoord c * finAdeleMatrix u.toCols₁ * a.val * (l * t) + B * (q * t) :=
    hl (classCoord_orthogonal hu.toCols₁_mul_toCols₂ a)
  refine ⟨fromRows (-(a.val * (l * t))) 1, ?_, ?_⟩
  · rw [h_split, fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc _ a.val]
    exact eq_neg_add_of_add_eq h_class.symm
  · rw [hu.linkMatrix_mul, finAdeleMatrix, fromCols_map, fromCols_mul_fromRows]
    simp

/-- Let `u` be an orthogonal lift of `v` at `j`. Its first columns `u₁ = u.toCols₁`, one for each
`b ≥ j`, then lie in `A`. Let `a` be an invertible matrix over the finite adeles `𝔸f E`. Write the
columns of `u₁ a` in the basis of the lattice of `c`, by `S.classCoord c`, and suppose that their
entries lie in the ring `Ô E` of integral finite adeles. Then for every `k` in the finite-adelic
unitary group, each of these columns lies in the `Ô E`-span `colLattice` of the columns
`e₁, …, e_ϱ, k e₁, …, k e_ϱ` of `isotropicFramePair k`. -/
lemma IsOrthogonalLift.col_mem_colLattice_isotropicFramePair {τ : Type} {S : Filling E 𝔰}
    {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {a : GL (IndexNotBelow j) (𝔸f E)}
    (hu : IsOrthogonalLift j γ v u)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)) (k : S.GFin)
    (x : IndexNotBelow j) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val).col x ∈
      colLattice (Ô E) (isotropicFramePair k) := by
  -- The column lies in `A`, so it is the combination of the `e_b` with its own integral entries.
  set ι : Matrix 𝔰.BesselIndex (IndexNotBelow j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁ * a.val with hι
  have h_rows (b : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : ι (inr b) x = 0 := by
    rw [hι, hu.toCols₁_eq_fromRows, classCoord_eq_fromBlocks]
    simp [Matrix.mul_apply]
  let y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E := Sum.elim (fun b ↦ ι (inl b) x) 0
  have hy_int : y ∈ intVectors (Ô E) (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) := by
    rintro (b | b)
    · exact h_int (inl b) x
    · exact zero_mem (Ô E)
  have hy_eq : isotropicFramePair k *ᵥ y = ι.col x := by
    ext (b | b)
    · simp [y, mulVec, dotProduct, Matrix.one_apply]
    · simp [y, mulVec, dotProduct, h_rows]
  exact ⟨y, hy_int, hy_eq⟩

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)`, with Gram matrix `J₀`. Let `p` be the classes of `z` and `γ z`, for
`z` the last vector of the frame, of norm `-N`. When `J₀` is bordered to `J₀ + N⁻¹ J₀ p p* J₀`, the
classes of the lifts `u.toCols₂` have the Gram matrix of `v` for `S.linkMetric`, the form on pairs
of middle coordinates that is half the sum of the two middle forms plus `N⁻¹` times the norms of the
products with `z`. -/
lemma IsOrthogonalLift.gram_classOf_add_border (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hN : (S.N : E) ≠ 0) :
    let J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
    let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
    (classOf c q u.toCols₂)ᴴ * (J₀ + (principalIdele (.mk0 (S.N : E) hN))⁻¹ •
        (J₀ * p * pᴴ * J₀)) * classOf c q u.toCols₂ =
      finAdeleMatrix (vᴴ * S.linkMetric * v) := by
  intro J₀ p
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_last : u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 := hu.toCols₁_mul_lastPair
  have h_border : (classOf c q u.toCols₂)ᴴ * (J₀ * p * pᴴ * J₀) * classOf c q u.toCols₂ =
      (classOf c q u.toCols₂)ᴴ * J₀ * p * (pᴴ * J₀ * classOf c q u.toCols₂) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h_border,
    gram_classOf hq h_lifts h_lifts, gram_classOf hq h_lifts h_last,
    gram_classOf hq h_last h_lifts, ← hu.gram_add_border]
  simp [Matrix.map_add, Units.smul_def, Matrix.mul_assoc, finAdeleMatrix_conjTranspose,
    Floors.IsHermitianUnit.conjTranspose_eq]

/-- **Jacobi's identity in the quotient.** Let the columns of `v` have the orthogonal lifts `u`, let
`k = S.translateByClassReps c c' γ` be the finite-adelic form of `γ`, and let `B` be a basis with
coordinates `q` of `(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that `γ` has cell rank `j`, that the frame pair of
`k` is integral, that the rank of the quotient is twice the number of indices `i < j` plus the
number of columns of `v`, and that the classes of the lifts of `v e` form a primitive matrix. Let
`F` be the classes of the `e_i` and `k e_i` with `i < j`, and `latticeIndex` the index of their
lattice in the integral vectors of their span. Then the squared discriminant `S.linkDiscSq v e` of
the lattice with basis `v e` times `latticeIndex ^ 2` is the square of `S.minorNorm j γ`, the
normalized norm of the leading minor of order `j` of the frame products of `γ`, and `F` spans the
classes of all `e_i` and `k e_i`. -/
lemma IsOrthogonalLift.linkDiscSq_mul_sq_eq [HasPrimitiveRoot5040 E] [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u) (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hj : S.HasCellRank j γ) (hk : IsIntMatrix (Ô E) (framePair (S.translateByClassReps c c' γ)))
    (h_rank : card μ = card (IndexBelow j ⊕ IndexBelow j) + card τ) {e : GL τ (𝔸f E)}
    (h_prim : IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val)) :
    let F : Matrix μ (IndexBelow j ⊕ IndexBelow j) (𝔸f E) :=
      q * listPair j (S.translateByClassReps c c' γ)
    let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
      (preimageLattice (Ô E) F)
    S.linkDiscSq v e * latticeIndex ^ 2 = S.minorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
        (q * isotropicFramePair (S.translateByClassReps c c' γ)).col x ∈ colSpan F := by
  -- In the quotient adjoin `z'`, `z''` of norm `N`. Jacobi's identity compares the Gram matrix `G`
  -- of the isotropic lists `(e_a, z + z')`, `(γ e_a, γ z + z'')`, `a < j`, with that of the lifts
  -- of `v e`, which are orthogonal to these lists.
  intro F latticeIndex
  set J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
  have h_isotropic : u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
    hu.toCols₁_mul_isotropicFramePair
  -- The two lists consist of columns of the isotropic pair.
  have h_list : u.toCols₁ᴴ * S.ratGram * listPair j γ = 0 :=
    Matrix.ext fun x b ↦ congrFun₂ h_isotropic x _
  have h_both : u.toCols₁ᴴ * S.ratGram * fromCols (listPair j γ) (lastPair γ) = 0 := by
    rw [mul_fromCols, h_list, hu.toCols₁_mul_lastPair, fromCols_zero]
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_perp : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    congrArg toCols₂ hu.orthogonal
  have h_perp_list : (listPair j γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    Matrix.ext fun b x ↦ congrFun₂ h_perp _ x
  have hF : F = classOf c q (listPair j γ) := by rw [classOf, classCoord_mul_listPair]
  have hN : (S.N : E) ≠ 0 := by simp [Nat.Prime.ne_zero]
  let N : (𝔸f E)ˣ := principalIdele (.mk0 S.N hN)
  let G : Matrix ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit)
      ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
      fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  have hG : genIndex (finAdeleMatrix G).det =
      (S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ) ^ 2 := by
    rw [← hj.abs_norm_subframeMinor, ← abs_norm_det_gram_eq_abs_norm_subframeMinor_sq,
      ← genIndex_algebraMap, RingHom.map_det]
    rfl
  have hG_gram : finAdeleMatrix G = (fromCols F (classOf c q (lastPair γ)))ᴴ * J₀ *
      fromCols F (classOf c q (lastPair γ)) + fromBlocks 0 0 0 (N • 1) := by
    rw [hF, ← mul_fromCols, ← mul_fromCols, ← fromCols_map, gram_classOf hq h_both h_both]
    simp [G, N, Matrix.map_add, fromBlocks_map, Units.smul_def]
  have h_orth : Fᴴ * J₀ * (classOf c q u.toCols₂ * e.val) = 0 := by
    rw [hF, ← Matrix.mul_assoc, gram_classOf hq h_list h_lifts, h_perp_list]
    simp
  have hG_ne : genIndex (finAdeleMatrix G).det ≠ 0 := by
    simp [hG, hj.minorNorm_pos.ne', Nat.Prime.ne_zero]
  have hJ₀ : IsUnimodular (Ô E) J₀ := hq.isUnimodular S.isUnimodular_latticeMiddle.splitGram
  have hF_int : IsIntMatrix (Ô E) F := hq.isIntMatrix_coord.mul fun x y ↦ hk x _
  let n : Matrix μ τ (𝔸f E) := classOf c q u.toCols₂ * e.val
  let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
  obtain ⟨h_span, h_jacobi⟩ :
      (∀ x : μ → 𝔸f E, nᴴ *ᵥ J₀ *ᵥ x = 0 → x ∈ colSpan F) ∧
        genIndex (nᴴ * (J₀ + N⁻¹ • (J₀ * p * pᴴ * J₀)) * n).det *
          latticeIndex ^ 2 *
          genIndex N.val ^ card (Unit ⊕ Unit) = genIndex (finAdeleMatrix G).det :=
    jacobi_perp_discriminant hJ₀ hF_int h_prim h_orth h_rank p N hG_gram (.inr hG_ne)
  constructor
  · -- The map to the complement of the two lists is an isometry for `S.linkMetric`.
    have h_det : (finAdeleMatrix (vᴴ * S.linkMetric * v)).det =
        algebraMap E (𝔸f E) (vᴴ * S.linkMetric * v).det := (RingHom.map_det _ _).symm
    rw [hG, gram_mul, genIndex_det_conj, hu.gram_classOf_add_border hq hN, h_det,
      genIndex_algebraMap] at h_jacobi
    have h_index : genIndex N.val = (S.N : ℝ) ^ (2 * numInfPlaces E) := by
      simp [N, genIndex_natCast, ← pow_mul, mul_comm 2]
    rw [h_index, card_sum, Fintype.card_unit] at h_jacobi
    refine mul_left_cancel₀ (a := ((S.N : ℝ) ^ (2 * numInfPlaces E)) ^ 2)
      (by simp [Nat.Prime.ne_zero]) ?_
    rw [← mul_pow, ← h_jacobi, linkDiscSq]
    ring
  · have h_zero : (classOf c q u.toCols₂ * e.val)ᴴ * J₀ *
        (q * isotropicFramePair (S.translateByClassReps c c' γ)) = 0 := by
      rw [← classCoord_mul_isotropicFramePair, conjTranspose_mul, Matrix.mul_assoc e.valᴴ,
        Matrix.mul_assoc e.valᴴ, gram_classOf hq h_lifts h_isotropic,
        orthogonal_symm Floors.IsHermitianUnit.conjTranspose_eq h_perp]
      simp
    intro x
    refine h_span _ ?_
    rw [mulVec_mulVec]
    exact funext fun b ↦ congrFun₂ h_zero b x

end Classes

variable [Fintype τ]

/-- Let `γ` be a rational element of cell rank `j` whose adelic form
`k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the
reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of
the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of
three lattice indices: `isotropicRowsIndex j k`, the same for `k⁻¹`, and `torsionIndex k`. Then for
some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared
discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of
`S.minorNorm j γ`, which is `Nm (S.subframeMinor j γ) / N ^ (2 f)` for `-N` the norm of the last
frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are
finite. -/
lemma exists_lifts_linkDiscSq_le [HasPrimitiveRoot5040 E] [DecidableEq τ]
    {t : S.ResidueGL} (hγ : γ ∈ S.termsOver c t c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hv : HasLeftInv v) (hL : colSpan v = link γ) :
    let k : S.GFin := S.translateByClassReps c c' γ
    let w : ℝ := S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k
    ∃ e : GL τ (𝔸f E),
      HasIntegralLifts c γ (finAdeleMatrix v * e.val) ∧
      S.linkDiscSq v e * w ^ 2 ≤ S.minorNorm j γ ^ 2 ∧
      w ≠ 0 := by
  -- Pass to the unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, and take for `v e` the lattice of the
  -- vectors whose lifts have integral classes.
  intro k w
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E,
      IsOrthogonalLift j γ v u :=
    exists_orthogonal_lift hj hL
  obtain ⟨r, y, ⟨l, hl⟩, hy_orth, h_card⟩ : ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E),
      HasLeftInv (fromCols u.toCols₁ y) ∧ u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
        card 𝔰.BesselIndex = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) :=
    hu.exists_basis_orthogonal
  let ι₀ : Matrix 𝔰.BesselIndex (IndexNotBelow j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁
  let y' : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix y
  have hy_inv : HasLeftInv (fromCols ι₀ y') := by
    refine ⟨finAdeleMatrix l * (classBasis c).val, ?_⟩
    rw [← mul_fromCols, ← fromCols_map]
    simp [classCoord, ← Matrix.map_mul, hl, Matrix.mul_assoc]
  have hy'_orth : ι₀ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * fromCols ι₀ y' = 0 := by
    rw [← mul_fromCols, ← fromCols_map, classCoord_gram, hy_orth]
    simp
  obtain ⟨a, B, q, hι_int, hq⟩ : ∃ (a : GL (IndexNotBelow j) (𝔸f E))
      (B : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E)) (q : Matrix (Fin r) 𝔰.BesselIndex (𝔸f E)),
      IsIntMatrix (Ô E) (ι₀ * a.val) ∧
        IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram (ι₀ * a.val) B q :=
    exists_isQuotientBasis S.isUnimodular_latticeMiddle.splitGram hy_inv hy'_orth h_card
  obtain ⟨w', h_rep, h_image⟩ : ∃ w' : Matrix (IndexNotBelow j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w' ∧
        finAdeleMatrix (linkMatrix γ * u) * w' = finAdeleMatrix v :=
    hu.exists_mul_classOf_eq_and_linkMatrix_mul_eq hq
  have h_inv : HasLeftInv (classOf c q u.toCols₂) := by
    obtain ⟨l', hl'⟩ := hv
    have h_coord : finAdeleMatrix (linkMatrix γ) * (classBasis c).val *
        (S.classCoord c * finAdeleMatrix u) = finAdeleMatrix (linkMatrix γ * u) := by
      simp [classCoord, Matrix.mul_assoc]
    refine ⟨finAdeleMatrix l' * (finAdeleMatrix (linkMatrix γ) * (classBasis c).val * B), ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ B, h_rep, ← Matrix.mul_assoc _ _ w', h_coord,
      h_image, ← Matrix.map_mul, hl']
    simp
  obtain ⟨e, -, h_prim⟩ : ∃ e : GL τ (𝔸f E),
      preimageLattice (Ô E) (classOf c q u.toCols₂) = colLattice (Ô E) e.val ∧
        IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val) :=
    exists_preimageLattice_eq_colLattice h_inv
  have hk_int : IsIntMatrix (Ô E) (framePair k) :=
    isIntMatrix_framePair (termsOver.isIntMatrix_translateByClassReps hγ)
  have h_rank : card (Fin r) = card (IndexBelow j ⊕ IndexBelow j) + card τ := by
    have h_link : card τ = card 𝔰.κ + 1 := by rw [card_eq_finrank_colSpan hv, hL, finrank_link]
    have h_levels : card (IndexBelow j) + card (IndexNotBelow j) = 𝔰.ϱ := by
      rw [← card_sum, card_congr (sumCompl fun a : Fin 𝔰.ϱ ↦ a.1 < j), Fintype.card_fin]
    simp only [card_sum, Fintype.card_unit, Fintype.card_fin] at h_card ⊢
    omega
  let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
    (preimageLattice (Ô E) (q * listPair j k))
  obtain ⟨h_eq, h_span⟩ : S.linkDiscSq v e * latticeIndex ^ 2 = S.minorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ, (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k) :=
    hu.linkDiscSq_mul_sq_eq hq hj hk_int h_rank h_prim
  have h_frames : (ι₀ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0 := by
    rw [← classCoord_mul_framePair (c := c) (c' := c')]
    exact classCoord_orthogonal hu.toCols₁_mul_framePair a
  have h_dvd : S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      latticeIndex :=
    isotropicRowsIndex_mul_dvd_submoduleIndex hq hk_int h_frames
      (hu.col_mem_colLattice_isotropicFramePair hι_int k) h_span
  -- As the minor is not zero, the index is finite, so its divisor is nonzero and at most as large.
  have h_index_ne : latticeIndex ≠ 0 := by
    intro h_zero
    have h_minor : S.minorNorm j γ ^ 2 = 0 := by
      rw [← h_eq, h_zero]
      simp
    exact (pow_pos hj.minorNorm_pos 2).ne' h_minor
  obtain ⟨h_ne, h_le⟩ :
      S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ≠ 0 ∧
        S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ≤
          latticeIndex :=
    ne_zero_and_le_of_dvd h_index_ne h_dvd
  have h_lift_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u * (w' * e.val)) := by
    rw [← Matrix.mul_assoc, ← h_rep, Matrix.mul_assoc]
    obtain ⟨hn_int, -⟩ := h_prim
    exact hq.isIntMatrix_basis.mul hn_int
  have h_lift_image :
      finAdeleMatrix (linkMatrix γ * u) * (w' * e.val) = finAdeleMatrix v * e.val := by
    rw [← Matrix.mul_assoc, h_image]
  refine ⟨e, ⟨IndexNotBelow j ⊕ τ, inferInstance, u, w' * e.val, hu.orthogonal, h_lift_int,
    h_lift_image⟩, ?_, ?_⟩
  · unfold w
    rw [← h_eq, linkDiscSq]
    gcongr
    exact_mod_cast h_le
  · unfold w
    exact_mod_cast h_ne

/-- For a term `γ` of cell rank `j` from `c'` to `c`, with reduction `s`, the lattice indices
`isotropicRowsIndex` at `k = h_c⁻¹ γ h_c'` and at `k⁻¹` and `torsionIndex` at `k` are finite,
that is, nonzero (an infinite index is `0`). -/
lemma isotropicRowsIndex_mul_torsionIndex_ne_zero [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    S.isotropicRowsIndex j (S.translateByClassReps c c' γ) * S.isotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.torsionIndex (S.translateByClassReps c c' γ) ≠ 0 := by
  obtain ⟨v, hv_inv, hv_span⟩ : ∃ v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex)
      (Fin (Module.finrank E (link γ))) E, HasLeftInv v ∧ colSpan v = link γ :=
    exists_hasLeftInv_colSpan_eq (link γ)
  obtain ⟨-, -, -, h_ne⟩ := exists_lifts_linkDiscSq_le hγ hj hv_inv hv_span
  exact_mod_cast h_ne

/-- For a term of cell rank `j`, the index `isotropicRowsIndex` at `h_c⁻¹ γ h_c'` is finite, hence
positive. -/
lemma isotropicRowsIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ) :=
  (left_ne_zero_of_mul (left_ne_zero_of_mul
    (isotropicRowsIndex_mul_torsionIndex_ne_zero hγ hj))).pos
/-- For a term of cell rank `j`, the index `isotropicRowsIndex` at the inverse of `h_c⁻¹ γ h_c'` is
finite, hence positive. -/
lemma isotropicRowsIndex_inv_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
  (right_ne_zero_of_mul (left_ne_zero_of_mul
    (isotropicRowsIndex_mul_torsionIndex_ne_zero hγ hj))).pos

/-! ### The discriminant of `L⁺_γ` -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.OrbitSize
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: the bound for an orbit, the tail and the open-cell term

This file defines the size allotted to a near orbit of terms `γ` and bounds the tail and the
open-cell term by it. The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For admissible data, if `S.termDiscNorm γ` is at least 1, then the orbit bound at the top cell
rank, with that norm as gauge, bounds the open-cell term of `γ` and, if `γ` is near, also the tail.
Here `k = |κ|`, `f` is the number of infinite places and `τ = b^(kf/4)`.

## Main definitions and results

* `New.Filling.cellRankSecondMoment`: the second moment D_j against which the size of a term of cell
  rank j is measured. It is the main second moment at the top cell rank and τ^(−16) = b^(−4kf) times
  the identity second moment below it.
* `New.Filling.orbitBound`: the bound allotted to a near orbit, as a function of its cell rank j and
  of its gauge x. It is τ² (D_j / (n_p (M^(2j'f) x)^k))^(1/2) with j' = min ϱ j, in units of the
  covolume ν.
* `New.Filling.IsNear.inv_pow_le_orbitBound`, `New.Filling.prod_pairingBoundSq_le`: the two bounds
  by the orbit bound at the top cell rank, for the tail and for the open-cell term.

Notions from other files:
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
* `New.Filling.unipotentCovolume`: the number ν that serves as covolume of the unipotent group.
* `New.Filling.IsNear` (from `New.Spanning.Unfolding.Terms`): `γ` joins two boxed archimedean
  points.
* `New.Filling.termDiscNorm`, `New.Filling.pairCountScale` (from `New.Spanning.Unfolding.Terms`):
  the product over the infinite places of |𝗀(γ)|_v, and the number n_p = #R̄₀ n_X N^(−kf).
-/

noncomputable section

section OrbitBound

open _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.ComplexOrder

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

variable {S} {γ : S.G E}

/-- At every infinite place the absolute value of `S.termDisc γ = |D_n|² - N² |D_{n-1}|²` is at most
`|D_n|²`, where `D_l` is the leading minor of order `l` of the matrix `S.frameProducts γ` of
products of the frame with its image under `γ`, and `n = ϱ + 1`. -/
lemma norm_map_termDisc_le (v : NumberField.InfinitePlace E) :
    ‖Φ v (S.termDisc γ)‖ ≤ ‖Φ v (leadingMinor (S.frameProducts γ) ⊤)‖ ^ 2 := by
  show _ ≤ ‖Φ v (S.frameProducts γ).det‖ ^ 2
  have h_eq : ‖Φ v (S.termDisc γ)‖ = ‖Φ v (S.frameProducts γ).det‖ ^ 2 -
      (S.N * ‖Φ v (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖) ^ 2 := by
    rw [← Complex.ofReal_inj, ← map_termDisc_eq_norm]
    simp [frameDisc, Complex.mul_conj', mul_pow]
  exact h_eq.le.trans (sub_le_self _ (sq_nonneg _))

/-- For admissible data with size parameter `b = S.b` and a near term `γ` (see `IsNear`), the
product of the absolute values of `S.termDisc γ` over the `f` infinite places is at most
`b ^ (270 n² f)`, `n = ϱ + 1`. -/
lemma IsNear.termDiscNorm_le [S.IsAdmissible] (h_near : S.IsNear γ) :
    S.termDiscNorm γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
  grw [termDiscNorm, Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦
    (norm_map_termDisc_le v).trans (h_near.norm_map_leadingMinor_sq_le ⊤ v)]
  rw [prod_const, Finset.card_univ, ← pow_mul]

end New.Filling

end OrbitBound

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Gain
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The gain: a discriminant bound for the common lattice of two terms over one block

Take two terms `γ`, `γ'` over one block `(c, s, c')` whose `s` agrees. The square of the
discriminant of their common lattice `L₁₂` is at most the product of their values of `S.levelGauge`,
divided by a power of `M / 2` if the links differ, and by the square of the norm of the places at
which `s` meets if the links are equal and `S.termDisc` does not vanish
(`New.Filling.pairDiscriminant_sq_le`). A block is a pair of classes `c`, `c'` with an element `s`
of the finite group `S.ResidueGL`. The element `s` agrees if the character `S.unipotentChar` takes
the same value on any two integral unipotents `u`, `u'` whose reductions satisfy `ū s = s ū'`.

The proof descends from the lattice `L⁺_γ` of each link in three steps.

* The congruence (`New.Filling.LinkSplitting.one_le_mul_linkDiscSq`): passing to the intersection of
  the two links gains a power of `M / 2`, as `γ γ'⁻¹` is `1` modulo `M` on `Λ`.
* The cut (`New.Filling.nonempty_linkSplitting`): passing to `commonLink γ γ'`, the vectors of `X₀`
  that both links send to one vector of `X₀`. This gives
  `New.Filling.torsionIndex_mul_discriminant_commonPart_le`, a bound for the parts `S.commonPart` of
  the lattices of the two terms, with the torsion indices saved.
* The index (`New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex`): passing to `L₁₂` costs at
  most the torsion index of the other term.

Here `A` is the span of `e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M` is the level and
`L_γ = S.termLattice c c' γ`. The lattice `L⁺_γ` consists of the vectors of the link of `γ` with an
integral lift whose part in `A` is divisible by `M` (`New.Filling.HasLevelLifts`). The space `X₀`
and the line `E z` make up the middle space of the frame, and `X₀ ⊥ E z⁺` is positive definite, with
`z⁺` of norm `S.N`. The torsion index of `γ` is `S.torsionIndex (S.translateByClassReps c c' γ)`.

Notions from other files:
* `link γ`: the pairs of classes in `A^⊥ / A` of `t` and `γ⁻¹ t`, for `t` orthogonal to `A + γ A`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺` that the link of `γ` determines.
* `S.termsOver c s c'`: the rational `γ` with `h_c⁻¹ γ h_c'` in the stabilizer of the lattice and
  reducing to `s`; this product is `S.translateByClassReps c c' γ`.
* `S.HasCellRank j γ`: `γ` has cell rank `j ≤ ϱ + 1`, the top one exactly if `S.termDisc γ ≠ 0`.
* `S.levelGauge j c c' γ`: the gauge `𝗀*` of the term, a positive real bound for discriminants.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Pointwise _root_.ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

/-! ### Ranks -/

/-! ### The congruence -/

/-! ### The congruence and the cut together -/

/-! ### The index -/

/-! ### The gauge of a near term -/

/-- Let the data satisfy the standing hypotheses `S.IsAdmissible`. Let `γ` be a term of cell rank
`j` over a block. Let `γ` be near: some archimedean point `y` and `γ⁻¹ y` both lie in
`S.boxedPoints`, the reduced points of bounded Bessel length at every infinite place. Then the gauge
`S.levelGauge`, the larger of `S.N ^ f * S.minorNorm j γ` and `S.termDiscNorm γ`, divided by its two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, is at most `S.discriminantBound = b ^ (n³ f)`.
Here `M` is the congruence level, `b = S.b` the size bound, `n = ϱ + 1` and `f` the number of
infinite places. -/
lemma IsNear.levelGauge_le_oai [S.IsAdmissible] (h_near : S.IsNear γ) (h_over : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) : S.levelGauge j c c' γ ≤ S.discriminantBound := by
  -- The squares of the minors of the matrix of products are at most `b ^ (270 n²)` at every place;
  -- the powers of `M` and `N` are of lower order.
  have hb : 1 ≤ S.b := S.one_le_b
  have h_prod (l : Fin (𝔰.ϱ + 2)) :
      ∏ v, ‖Φ v (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤
        S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    rw [pow_mul]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun v _ ↦ h_near.norm_map_leadingMinor_sq_le l v).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ]
  have h_disc : S.termDiscNorm γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := h_near.termDiscNorm_le
  have hN : (1 : ℝ) ≤ S.N := Nat.one_le_cast.2 S.N_prime.one_le
  have h_minor : S.minorNorm j γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    rw [minorNorm, abs_norm_eq_prod_norm_sq]
    exact (div_le_self (by positivity) (one_le_pow₀ hN)).trans (h_prod j)
  have h_index : (1 : ℝ) ≤ S.isotropicRowsIndex j (S.translateByClassReps c c' γ) :=
    Nat.one_le_cast.2 (isotropicRowsIndex_pos h_over h_cell)
  have h_index_inv : (1 : ℝ) ≤ S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
    Nat.one_le_cast.2 (isotropicRowsIndex_inv_pos h_over h_cell)
  have h_minor_pos : 0 < S.minorNorm j γ := h_cell.minorNorm_pos
  have h_max : S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    refine sup_le ?_ ?_
    · exact h_disc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hb)))
    · gcongr
      exact S.N_le
  have h_gauge : S.maxGauge j c c' γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    -- The two indices in the denominator of the gauge are at least `1`.
    rw [h_cell.maxGauge_eq]
    exact (div_le_self (le_sup_of_le_right (by positivity))
      (one_le_mul_of_one_le_of_one_le h_index h_index_inv)).trans h_max
  have h_exponent : 23 * (2 * min 𝔰.ϱ j * numInfPlaces E) +
      (60 * 𝔰.n * numInfPlaces E + 270 * 𝔰.n ^ 2 * numInfPlaces E) ≤
        𝔰.n ^ 3 * numInfPlaces E := by
    have h_min : min 𝔰.ϱ j ≤ 𝔰.n := (min_le_left _ _).trans (Nat.le_succ _)
    have h_square : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero _
    have h_cube : 376 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
    calc
      _ = (46 * min 𝔰.ϱ j + 60 * 𝔰.n + 270 * 𝔰.n ^ 2) * numInfPlaces E := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by linarith)
  calc
    S.levelGauge j c c' γ ≤ (S.b ^ 23) ^ (2 * min 𝔰.ϱ j * numInfPlaces E) *
        ((S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E)) := by
      have h_pos : 0 < S.maxGauge j c c' γ := maxGauge_pos h_over h_cell
      rw [levelGauge]
      gcongr
      exact S.M_le_b_pow
    _ ≤ S.discriminantBound := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hb h_exponent

end New.Filling
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.IsNear.levelGauge_le_oai := @GRHReadable.New.Filling.IsNear.levelGauge_le_oai
