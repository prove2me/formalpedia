-- Prove2me | solution 1 for GRHReadable.New.Data.exists_choiceFn_approx
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:07.43003+00:00
-- url     : https://prove2.me/submissions/2b517d2c-ad84-4c2f-a102-1122328addc6

import Mathlib
import Definitions.hex_50.hex_1a.Def_GRHReadableT190
import Theorems.hex_15.hex_f9.Thm_GRHReadable_New_Data_exists_datum_norm_modKernel_sub_polyMatrixCoeff_le
import Theorems.hex_6d.hex_eb.Thm_GRHReadable_New_Data_exists_isPeak_carrierForm
import Theorems.hex_e6.hex_6f.Thm_GRHReadable_New_Data_exists_sum_choiceFn_eq_integral

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MinorProducts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of principal minors, Fischer's inequality and the Cauchy–Binet formula

For an integer vector `w` and an invertible complex matrix `x`, m_w(x) = `New.weightMinors w x` is
the product over all integers `t` of the principal minors `New.principalMinor` of `x` on
`{i | t ≤ w i}`. The factors with `t ≤ 0` are divided by `x.det`. The file develops the calculus of
m_w and the closure properties of the invertible triangular matrices `New.IsBorelMatrix o`.

## Main definitions and results

* `New.weightMinors_eq_det_zpow_mul_prod`: the finite form `x.det ^ a * ∏_{a < t ≤ b}` of minors,
  when `a ≤ w ≤ b`.
* `New.fischer_det_inequality`: for a positive semidefinite matrix in 2×2 block form,
  |det z| ≤ |det z₁₁| · |det z₂₂|.
* `New.fischer_inequality`: for positive semidefinite z, the principal minor
  (`New.principalMinor`) on a disjoint union of two index sets is at most, in absolute value, the
  product of the two principal minors.
* `New.hadamard_det_inequality`: for positive semidefinite z, |det z| is at most the product of
  the |z_ii|.
* `New.det_mul_eq_sum_minors`: the Cauchy–Binet formula.
* `New.det_fromCols_eq_sum_minors`, `New.sum_norm_det_fromCols_sq_le`: the Laplace expansion along
  a block of columns and a bound for its complementary minors.
-/

/-!
## The products m_w of principal minors and invertible triangular matrices

The matrices with `New.IsBorelMatrix o` (invertible, `b i j = 0` when `o j < o i`) are closed under
products and inverses. For injective `o` their diagonal entries are non-zero and multiply.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### The functions `New.weightMinors w` -/

/-- For invertible `x` and `c ≥ 0`, the weight that is `c` on `p` and `0` elsewhere gives the
`c`-th power of the principal minor on `p`. -/
theorem DiscreteSeries.weightMinors_ite_eq_zpow (hx : x.det ≠ 0) (hc : 0 ≤ c) :
    weightMinors (fun i : n ↦ if p i then c else 0) x = principalMinor x p ^ c := by
  simpa [weightMinors_const hx] using weightMinors_add_ite (w := fun _ ↦ 0) hx hc (by simp)

/-! ### Invertible triangular matrices -/

end New

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

/-!
## Expansions in minors

The Cauchy–Binet formula and the Laplace expansion of a determinant along a block of columns, both
read off from the standard basis of an exterior power, and a bound for the complementary minors of
the Laplace expansion by the Cauchy–Binet formula and Hadamard's inequality.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isBorelMatrix_diagonal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Maximal compact subgroup, block diagonal matrices and equivariance of minors

For signs `ε`, let `J = New.signMatrix ε`. `New.USign ε` is the unitary group of `J`,
`New.maxCompactU ε` is its subgroup of unitary matrices, `New.blockDiagAlg ε` is the algebra of
matrices that commute with `J`, and `New.blockDiagPart ε x` is the block diagonal part of `x`.

## Main definitions and results

* `New.mem_blockDiagAlg`, `New.blockDiagPart_eq`: `New.blockDiagAlg ε` consists of the block
  diagonal matrices, and `New.blockDiagPart ε x` is `(x + J * x * J) / 2`.
* `New.mem_maxCompactU`: an element of the group is unitary exactly when it is block diagonal.
* `New.fderiv_eq_on_blockDiagAlg`: a complex derivative at `1` is determined on `New.blockDiagAlg ε`
  by the derivatives along one-parameter subgroups of `New.maxCompactU ε`.
* `New.IsKDominant.weightMinors_mul_borel`, `New.IsKDominant.weightMinors_oppBorel_mul`: let `o` be
  an injective order, `w` dominant within each block of `ε` (`New.IsKDominant`), `x` invertible and
  `b` invertible and block diagonal (`New.blockDiagAlg ε`). Multiplying `x` on the right by an upper
  triangular `b`, or on the left by a lower triangular `b`, multiplies `weightMinors w x` by
  `diagChar w b`.

Notions from other files:
* `New.weightMinors w g`: the coefficient of a highest vector of weight `w`, that is the product
  over all integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, each factor with `t ≤ 0`
  divided by `det g`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

/-!
## Holomorphic functions of a weight and products of minors

`New.IsHolOfWeight ε o u F` says that `F`, a function of a family of elements of `U(diag ε)` indexed
by `Φ`, extends analytically to the products `h * b` with `b` invertible and triangular for the
order `o` (`New.IsBorelMatrix`) and block diagonal for optional signs `ε'` (by default `1`, which
imposes no condition). The extension is `F h` times `∏ τ, New.diagChar (u τ) (b τ)`, where
`New.diagChar w b = ∏ i, b i i ^ w i`.
-/

section MinorEquivariance

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o w : n → ℤ}

attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

/-- For an injective order `o`, the product of holomorphic functions of weights `u` and `v` is
holomorphic of weight `u + v`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is analytic at
every product `h * b`, with each `b τ` invertible and upper triangular for `o`, block diagonal for
optional signs `ε'` (by default `1`, no condition), and equals `(∏ τ, diagChar (u τ) (b τ)) * F h`
there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.mul {Φ : Type} [Fintype Φ] {u v : Φ → n → ℤ} {F G : (Φ → USign ε) → ℂ}
    (ho : o.Injective) (hF : IsHolOfWeight ε o u F) (hG : IsHolOfWeight ε o v G) :
    IsHolOfWeight ε o (u + v) (F * G) := by
  -- multiply the extensions; `diagChar · b` is multiplicative, as `b` has nonzero diagonal
  obtain ⟨F', hF'⟩ := hF
  obtain ⟨G', hG'⟩ := hG
  refine ⟨F' * G', fun h b hb_borel hb_mem ↦ ?_⟩
  obtain ⟨hF_an, hF_eq⟩ := hF' h b hb_borel hb_mem
  obtain ⟨hG_an, hG_eq⟩ := hG' h b hb_borel hb_mem
  refine ⟨hF_an.mul hG_an, ?_⟩
  have h_char (τ : Φ) :
      diagChar ((u + v) τ) (b τ) = diagChar (u τ) (b τ) * diagChar (v τ) (b τ) := by
    simp [diagChar, zpow_add₀, (hb_borel τ).diag_ne_zero ho, prod_mul_distrib]
  simp_rw [Pi.mul_apply, hF_eq, hG_eq, h_char, prod_mul_distrib]
  ring


end MinorEquivariance

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.ModelFunction
attribute [-instance] _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The holomorphic model function and discrete series coefficients in the holomorphic chamber

For signs `ε` on the indices and weights `u τ`, the model function `New.holMinorsPi ε u` is a
product over τ of quotients of products of principal minors `New.weightMinors` with weights
`u τ + c τ` and `c τ`. Here `c τ` is a large constant on the indices of sign `1` and zero elsewhere.
In the main results the order `o` puts the signs `1` first and each weight `u τ` is K-dominant for
it. With the indices numbered `1, …, n` along `o` and `u τ (n + 1) = 0`, each quotient is then the
product of the leading minors of size `i` to the powers `u τ i - u τ (i + 1)`, and the model
function is holomorphic of weight `u` (`New.IsHolOfWeight`). Let `w` be a K-dominant weight that
jumps up by at least `γ > 500 n³ + A + n + 1` from the first block to the second, where `n` stands
for the number of indices and `A` is a given natural number. Then the discrete series coefficient of
the parameter `2 w + 2 ρ` (`New.twoRho`) is the model function `New.holMinors ε w`.

## Main definitions and results

* `New.isHolOfWeight_holMinorsPi`: `New.holMinorsPi ε u` is holomorphic of weight `u`.
* `New.IsHolOfWeight.circle_mean_holMinorsPi`: for `F` holomorphic of weight `u`, the mean over
  `|s| = 1` of `F (diag (s ^ o) * h)` divided by the character of weight `u` is
  `New.holMinorsPi ε u h * F 1`.
* `New.IsHolOfWeight.integral_mul_conj_holMinorsPi`: the reproducing formula
  `∫ F * conj m = (∫ |m|²) * F 1` for `m = New.holMinorsPi ε u`, if `F * conj m` is integrable.
* `New.IsHolOfWeight.eq_holMinorsPi_mul`: if `F g⁻¹ = conj (F g)`, then `F` is `F 1` times the model
  function.
* `New.dsCoeff_eq_holMinors`: for `w` as above, the parameter `2 w + 2 ρ` has gap `500 n³ + A`, and
  its coefficient `New.HCParam.dsCoeff` equals `New.holMinors ε w` on the unitary group. For the
  proof write a `g` near `1` as `x' * a * x` with `a` block diagonal and `x' - 1`, `x - 1` in the
  corner blocks; neither side sees `x'` and `x`, both agree at `a`, and both are analytic.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J = diag(ε).
* `New.IsHolOfWeight`: The function F on U(diag ε)^Φ extends analytically to products h b with b
  invertible and triangular for the order o, and the extension is the character of weight u at b
  times F(h). Optional signs ε' restrict h and b to block diagonal matrices; the default ε' = 1 is
  no restriction.
* `New.IsPosFirstOrder`, `New.IsKDominant`: The order o has distinct values and puts the signs +1
  first; the weight w satisfies w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

namespace New

/-! ## Holomorphy of the model function, circle mean and reproducing formula -/

section HolomorphicMinor

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteSeries _root_.Int _root_.Finset.Int _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.Circle _root_.Circle

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ} {Φ : Type}
  {F : (Φ → USign ε) → ℂ} [Fintype Φ] {u : Φ → n → ℤ}

/-- For the weight that is `a` on the indices of sign `1` and `b ≥ a` elsewhere, the quotient of
minors `New.holMinors` is `det ^ b` divided by the `(b - a)`-th power of the principal minor on
the indices of sign `1`. -/
theorem holMinors_ite_sign {a b : ℤ} (hab : a ≤ b) (g : USign ε) :
    holMinors ε (fun i : n ↦ if ε i = 1 then a else b) g =
      (g : Matrix n n ℂ).det ^ b / principalMinor g (fun i : n ↦ ε i = 1) ^ (b - a) := by
  -- Let `p` be the principal minor and `c` the shift in `holMinors`, whose denominator is `p ^ c`.
  -- Its numerator times `p ^ (b - a)` and `det ^ b * p ^ c` are both `weightMinors` of the weight
  -- `b + c` on the sign `1` and `b` elsewhere.
  let w (i : n) : ℤ := if ε i = 1 then a else b
  let c : ℤ := 2 * ∑ j : n, |w j|
  have hc_nonneg : 0 ≤ c := by positivity
  have h_top (i j : n) (hi : ε i = 1) (hj : ¬ε j = 1) :
      (w j + if ε j = 1 then c else 0) ≤ w i + if ε i = 1 then c else 0 := by
    grind [neg_sum_abs_le_and_le_sum_abs w i, neg_sum_abs_le_and_le_sum_abs w j]
  have h_weight : (fun i : n ↦ (w i + if ε i = 1 then c else 0) + if ε i = 1 then b - a else 0) =
      fun i : n ↦ b + if ε i = 1 then c else 0 := by grind
  have hg : (g : Matrix n n ℂ).det ≠ 0 := by simp [Matrix.GeneralLinearGroup.det_ne_zero]
  have h_num : weightMinors (fun i : n ↦ w i + if ε i = 1 then c else 0) (g : Matrix n n ℂ) *
      principalMinor g (fun i : n ↦ ε i = 1) ^ (b - a) =
        weightMinors (fun i : n ↦ b + if ε i = 1 then c else 0) g := by
    rw [← weightMinors_add_ite hg (sub_nonneg.2 hab) h_top, h_weight]
  have h_det : (g : Matrix n n ℂ).det ^ b *
      weightMinors (fun i : n ↦ if ε i = 1 then c else 0) g =
        weightMinors (fun i : n ↦ b + if ε i = 1 then c else 0) g := by
    rw [weightMinors_add_ite hg hc_nonneg (by simp), weightMinors_const hg,
      weightMinors_ite_eq_zpow hg hc_nonneg]
  have h_den_ne : weightMinors (fun i : n ↦ if ε i = 1 then c else 0) (g : Matrix n n ℂ) ≠ 0 := by
    simp [weightMinors_ite_eq_zpow hg hc_nonneg, zpow_ne_zero]
  rw [holMinors, div_eq_div_iff h_den_ne (by simp [zpow_ne_zero]), h_num, h_det]

/-- `New.holMinorsPi ε u` is the quotient of the products over τ of the minors of weights
`u τ + c τ` and `c τ`, where `c τ` is `2 * ∑ j, |u τ j|` on the indices of sign `1` and zero
elsewhere. -/
theorem holMinorsPi_eq_div (u : Φ → n → ℤ) (h : Φ → USign ε) :
    let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
    holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) := by
  simp [holMinorsPi, holMinors, Pi.add_def]
/-- Left translation by `diag t`, with `|t i| = 1`, multiplies `New.holMinorsPi ε u` (a product of
quotients of principal minors of weights `u τ`) by the character of weight `u` at `t`. -/
theorem holMinorsPi_diagTorus_mul (t : n → Circle) (h : Φ → USign ε) :
    holMinorsPi ε u ((fun _ : Φ ↦ diagTorus ε t) * h) =
      (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * holMinorsPi ε u h := by
  have h_minors (w : n → ℤ) (g : USign ε) :
      weightMinors w ((diagTorus ε t * g : USign ε) : Matrix n n ℂ) =
        (∏ i : n, (t i : ℂ) ^ w i) * weightMinors w g := by
    simp [diagTorus, Matrix.GeneralLinearGroup.det_ne_zero]
  simp only [holMinorsPi, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- the characters of the numerator and of the denominator differ by that of weight `u τ`
  let c (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  have h_char : ∏ i : n, (t i : ℂ) ^ (u τ i + c i) =
      (∏ i : n, (t i : ℂ) ^ u τ i) * ∏ i : n, (t i : ℂ) ^ c i := by
    simp [zpow_add₀, prod_mul_distrib]
  have h_ne : ∏ i : n, (t i : ℂ) ^ c i ≠ 0 := by simp [prod_ne_zero_iff, zpow_ne_zero]
  simp only [c] at h_char h_ne
  simp only [Pi.mul_apply, holMinors, h_minors, h_char]
  field_simp

omit [DecidableEq n] [Fintype Φ] in
/-- Let the order `o` be injective with the signs `1` first and each `u τ` be K-dominant, that is,
decrease weakly along `o` within the indices of each sign. Let `c` be `2 * ∑ j, |u τ j|` on the
indices of sign `1` and zero elsewhere. Then the weights `u τ + c` and `c` of the numerator and
the denominator of `New.holMinors` both decrease weakly along the whole order `o`. -/
theorem IsPosFirstOrder.isKDominant_shift (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (τ : Φ) :
    (IsKDominant 1 o fun i : n ↦ u τ i + if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0) ∧
      IsKDominant 1 o fun i : n ↦ if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0 := by
  -- Sign `1` comes first, so two indices in order lie in one block or go from `1` to `-1`.
  have h_signs {i j : n} (hij : o i < o j) : ε i = ε j ∨ ε i = 1 ∧ ε j = -1 := by
    grind [IsPosFirstOrder, units_eq_one_or (ε i), units_eq_one_or (ε j)]
  -- The shift is at least the difference of any two entries of `u τ`.
  have h_diff (i j : n) : u τ j ≤ u τ i + 2 * ∑ k : n, |u τ k| := by
    linarith [(neg_sum_abs_le_and_le_sum_abs (u τ) i).1, (neg_sum_abs_le_and_le_sum_abs (u τ) j).2]
  refine ⟨fun i j _ hij ↦ ?_, fun i j _ hij ↦ ?_⟩ <;> obtain h_same | ⟨hi, hj⟩ := h_signs hij
  · simpa [h_same] using hu τ i j h_same hij
  · simpa [hi, hj] using h_diff i j
  · simp [h_same]
  · simp [hi, hj, sum_nonneg]

open scoped _root_.Matrix.Norms.L2Operator in
/-- If the order o is injective with the indices of sign +1 first, and every u^τ is K-dominant
for o (decreases weakly within the indices of each sign), then `New.holMinorsPi ε u`, the product
of the quotients of principal minors of weights u^τ on U(diag ε)^Φ, is holomorphic of weight u:
it extends analytically with the character of weight u as factor under triangular matrices. -/
theorem isHolOfWeight_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) : IsHolOfWeight ε o u (holMinorsPi ε u) := by
  -- `holMinorsPi` is a quotient of two products of minors with dominant weights `u + c` and `c`,
  -- where `c` is constant on the indices of sign `1` and zero elsewhere;
  -- `isHolOfWeight_weightMinors` gives analytic extensions `G₁` and `G₂` of the two.
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  obtain ⟨G₁, hG₁⟩ :
      IsHolOfWeight ε o (u + c) fun g ↦ ∏ τ : Φ, weightMinors (u τ + c τ) (g τ) := by
    simpa only [one_mul, c, Pi.add_def] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).1) (by simp)
  obtain ⟨G₂, hG₂⟩ : IsHolOfWeight ε o c fun g ↦ ∏ τ : Φ, weightMinors (c τ) (g τ) := by
    simpa only [one_mul] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).2) (by simp)
  refine ⟨G₁ / G₂, fun h b hb h_block ↦ ?_⟩
  let z (τ : Φ) : Matrix n n ℂ := h τ * b τ
  obtain ⟨h_an₁, h_eq₁⟩ : AnalyticAt ℂ G₁ z ∧
      G₁ z = (∏ τ : Φ, diagChar ((u + c) τ) (b τ)) * ∏ τ : Φ, weightMinors (u τ + c τ) (h τ) :=
    hG₁ h b hb h_block
  obtain ⟨h_an₂, h_eq₂⟩ : AnalyticAt ℂ G₂ z ∧
      G₂ z = (∏ τ : Φ, diagChar (c τ) (b τ)) * ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    hG₂ h b hb h_block
  -- Both factors of the denominator `G₂ (h * b)` are nonzero.
  have h_char_ne : ∏ τ : Φ, diagChar (c τ) (b τ) ≠ 0 := by
    simp [diagChar, (hb _).diag_ne_zero ho.1, prod_ne_zero_iff, zpow_ne_zero]
  have h_minors_ne : ∏ τ : Φ, weightMinors (c τ) (h τ) ≠ 0 := by
    simp [c, Matrix.GeneralLinearGroup.det_ne_zero, sum_nonneg, weightMinors_ite_eq_zpow,
      prod_ne_zero_iff, zpow_ne_zero]
  -- The characters of weights `u + c` and `c` divide to the character of weight `u`.
  have h_char : ∏ τ : Φ, diagChar ((u + c) τ) (b τ) =
      (∏ τ : Φ, diagChar (u τ) (b τ)) * ∏ τ : Φ, diagChar (c τ) (b τ) := by
    simp [diagChar, (hb _).diag_ne_zero ho.1, prod_mul_distrib, zpow_add₀]
  refine ⟨h_an₁.div h_an₂ (h_eq₂.trans_ne (mul_ne_zero h_char_ne h_minors_ne)), ?_⟩
  have h_quot : holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    holMinorsPi_eq_div u h
  rw [Pi.div_apply, h_eq₁, h_eq₂, h_char, h_quot]
  field_simp

/-- Let `o` put the signs `1` first, let each `u τ` be K-dominant for `o` (decreasing weakly within
the indices of each sign), and let `F` be holomorphic of weight `u` (`New.IsHolOfWeight`:
analytically extensible with the character of weight `u` as factor under triangular matrices).
Translate `h` on the left by the diagonal matrix with entries `s ^ o i` and divide `F` by the
character of weight `u`. The mean over `s` in the unit circle is `holMinorsPi ε u h * F 1`, where
`holMinorsPi` is the product of the quotients of principal minors of weights `u τ`. -/
theorem IsHolOfWeight.circle_mean_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) :
    ∫ θ : UnitAddCircle, F ((fun _ : Φ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i) * h) *
        ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) =
      holMinorsPi ε u h * F 1 := by
  -- Multiply `F` by the denominator of `holMinorsPi`, of weight `c`: the product has the weight
  -- `u + c`, dominant for the whole order, so `IsHolOfWeight.circle_mean_weightMinors` applies.
  let c (τ : Φ) (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |u τ j| else 0
  have h_den : IsHolOfWeight ε o c fun g ↦ ∏ τ : Φ, weightMinors (c τ) (g τ) := by
    simpa only [one_mul] using
      isHolOfWeight_weightMinors ho.1 1 (fun τ ↦ (ho.isKDominant_shift hu τ).2) (by simp)
  have h_dom (τ : Φ) : IsKDominant 1 o ((u + c) τ) := (ho.isKDominant_shift hu τ).1
  let r (θ : UnitAddCircle) : Φ → USign ε := fun _ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  let χ (w : Φ → n → ℤ) (θ : UnitAddCircle) : ℂ := ∏ τ, ∏ i, ((θ.toCircle : ℂ) ^ o i) ^ w τ i
  have h_mean : ∫ θ : UnitAddCircle,
      F (r θ * h) * (∏ τ : Φ, weightMinors (c τ) ((r θ * h) τ)) * (χ (u + c) θ)⁻¹ =
        (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) * F 1 := by
    -- `circle_mean_weightMinors` allows a block restriction `ε'` and an analytic factor `q`;
    -- it is applied to `F` times the denominator with both of these equal to `1`.
    simpa [r, χ, Pi.add_def, Pi.mul_def] using
      (hF.mul ho.1 h_den).circle_mean_weightMinors (g := h) ho.1 (.inl rfl) h_dom (by simp) 1
        analyticOnNhd_const
  -- Under rotation the denominator changes by its own character, which cancels.
  have h_rot (θ : UnitAddCircle) : ∏ τ : Φ, weightMinors (c τ) ((r θ * h) τ) =
      χ c θ * ∏ τ : Φ, weightMinors (c τ) (h τ) := by
    simp [r, χ, prod_mul_distrib, diagTorus, Matrix.GeneralLinearGroup.det_ne_zero, zpow_ne_zero]
  have h_cancel (θ : UnitAddCircle) : χ c θ * (χ (u + c) θ)⁻¹ = (χ u θ)⁻¹ := by
    have h_ne : χ c θ ≠ 0 := by simp [χ, prod_ne_zero_iff, zpow_ne_zero]
    rw [show χ (u + c) θ = χ u θ * χ c θ by simp [χ, prod_mul_distrib, zpow_ne_zero, zpow_add₀]]
    field_simp
  have h_minors_ne : ∏ τ : Φ, weightMinors (c τ) (h τ) ≠ 0 := by
    simp [c, Matrix.GeneralLinearGroup.det_ne_zero, sum_nonneg, weightMinors_ite_eq_zpow,
      prod_ne_zero_iff, zpow_ne_zero]
  have h_quot : holMinorsPi ε u h =
      (∏ τ : Φ, weightMinors (u τ + c τ) (h τ)) / ∏ τ : Φ, weightMinors (c τ) (h τ) :=
    holMinorsPi_eq_div u h
  rw [h_quot, div_mul_eq_mul_div, eq_div_iff h_minors_ne, ← h_mean, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have h_coe : ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ) = (χ u θ)⁻¹ := by
    simp [χ]
  simp only [h_rot, h_coe, ← h_cancel]
  ring

/-- The reproducing formula. Let `o` put the signs `1` first, let each `u τ` be K-dominant for `o`
(decreasing weakly within the indices of each sign), and let `F` be holomorphic of weight `u` on
U(diag ε)^Φ (analytically extensible with the character of weight `u` under triangular matrices).
If `F * conj m` is integrable for the invariant measure, where `m = holMinorsPi ε u` is the
product of quotients of principal minors of weight `u`, then its integral is `F 1` times the
integral of `|m|²`. -/
theorem IsHolOfWeight.integral_mul_conj_holMinorsPi (ho : IsPosFirstOrder ε o)
    (hu : ∀ τ : Φ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
    (hi : Integrable fun h : Φ → USign ε ↦ F h * conj (holMinorsPi ε u h)) :
    ∫ h : Φ → USign ε, F h * conj (holMinorsPi ε u h) =
      (∫ h : Φ → USign ε, ‖holMinorsPi ε u h‖ ^ 2 : ℝ) * F 1 := by
  -- Average the integrand over the rotations, which preserve the measure. Under them `holMinorsPi`
  -- moves by a character, whose conjugate is the factor in `circle_mean_holMinorsPi`.
  rw [← integral_complex_ofReal, ← integral_mul_const]
  let r (θ : UnitAddCircle) : Φ → USign ε := fun _ ↦ diagTorus ε fun i : n ↦ θ.toCircle ^ o i
  refine integral_eq_of_circle_mean (T := fun θ h ↦ r θ * h) (Continuous.measurable (by fun_prop))
    (fun θ ↦ measurePreserving_mul_left _ (r θ)) hi fun h ↦ ?_
  have h_rot (t : n → Circle) : conj (holMinorsPi ε u ((fun _ : Φ ↦ diagTorus ε t) * h)) =
      (∏ τ : Φ, ∏ i : n, (((t i ^ u τ i)⁻¹ : Circle) : ℂ)) * conj (holMinorsPi ε u h) := by
    simp [holMinorsPi_diagTorus_mul, ← coe_inv_eq_conj]
  calc ∫ θ : UnitAddCircle, F (r θ * h) * conj (holMinorsPi ε u (r θ * h))
      = (∫ θ : UnitAddCircle, F (r θ * h) *
          ∏ τ : Φ, ∏ i : n, ((((θ.toCircle ^ o i) ^ u τ i)⁻¹ : Circle) : ℂ)) *
            conj (holMinorsPi ε u h) := by
        simp only [r, h_rot, ← mul_assoc, integral_mul_const]
    _ = holMinorsPi ε u h * F 1 * conj (holMinorsPi ε u h) := by
        rw [hF.circle_mean_holMinorsPi ho hu]
    _ = ((‖holMinorsPi ε u h‖ ^ 2 : ℝ) : ℂ) * F 1 := by
        rw [mul_right_comm, mul_conj', ofReal_pow]

end HolomorphicMinor

/-!
## Discrete series coefficients in the holomorphic chamber

Parameters are doubled, `l = 2 λ`.
-/

section HolomorphicChamber

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Int _root_.Finset.Int _root_.Filter _root_.Topology _root_.ComplexOrder _root_.GRHReadable.New.DiscreteSeries

section

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

/-! ### Matrices in a corner block -/

/-- A corner block is stable under multiplication by block diagonal matrices on both sides. -/
theorem IsInCornerBlock.mul_mul {s : ℤˣ} {y p q : Matrix n n ℂ} (hy : IsInCornerBlock ε s y)
    (hp : p ∈ blockDiagAlg ε) (hq : q ∈ blockDiagAlg ε) : IsInCornerBlock ε s (p * y * q) := by
  intro i j hij
  have h_term (a b : n) : p i a * y a b * q b j = 0 := by
    by_cases h_row : ε i = ε a
    · by_cases h_col : ε b = ε j
      · simp [hy a b (by rwa [← h_row, h_col])]
      · simp [mem_blockDiagAlg.1 hq b j h_col]
    · simp [mem_blockDiagAlg.1 hp i a h_row]
  simp only [mul_apply, sum_mul, h_term, sum_const_zero]

/-- If `x - 1` lies in a corner block, then so does `kᴴ * x * k - 1` for `k` in
`K = U(diag ε) ∩ U(n)`. -/
theorem IsInCornerBlock.conj_sub_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (k : maxCompactU ε) :
    IsInCornerBlock ε s ((k : Matrix n n ℂ)ᴴ * x * k - 1) := by
  have hk_mem : (k : Matrix n n ℂ) ∈ blockDiagAlg ε := mem_maxCompactU.1 k.property
  have h_conj : (k : Matrix n n ℂ)ᴴ * x * k - 1 = (k : Matrix n n ℂ)⁻¹ * (x - 1) * k := by
    simp [mul_sub, sub_mul, ← maxCompactU.coe_inv, GeneralLinearGroup.det_ne_zero]
  simpa only [h_conj] using hx.mul_mul (blockDiagAlg.inv_mem hk_mem) hk_mem

/-- Let `x - 1` lie in the corner block with rows of sign `s`, and let the injective order `o` put
the signs `s` before the signs `-s`. Then `x` is upper unipotent for `o`: it is invertible and upper
triangular (`New.IsBorelMatrix`), and every character `diagChar w x = ∏ i, x i i ^ w i` of the
diagonal is `1`. -/
theorem IsInCornerBlock.isBorelMatrix_and_diagChar_eq_one {s : ℤˣ} {x : Matrix n n ℂ}
    (hx : IsInCornerBlock ε s (x - 1)) (ho : o.Injective)
    (h_first : ∀ i j : n, ε i = s → ε j = -s → o i < o j) :
    IsBorelMatrix o x ∧ ∀ w : n → ℤ, diagChar w x = 1 := by
  have h_diag (i : n) : x i i = 1 := by
    simpa [sub_eq_zero] using hx i i fun ⟨hi, hj⟩ ↦ (h_first i i hi hj).false
  have h_tri : x.BlockTriangular o := fun i j hij ↦ by
    have h_ne : i ≠ j := fun h_eq ↦ hij.ne (congrArg o h_eq.symm)
    simpa [h_ne] using hx i j fun ⟨hi, hj⟩ ↦ (h_first i j hi hj).not_gt hij
  exact ⟨⟨h_tri, by simp [det_eq_prod_diag_of_blockTriangular ho h_tri, h_diag]⟩,
    fun w ↦ by simp [diagChar, h_diag]⟩

/-- A block diagonal matrix that is invertible and upper triangular for the order `o`
(`New.IsBorelMatrix`) is so for every order `o'` whose strict inequalities inside the blocks hold
for `o` too. -/
theorem IsBorelMatrix.of_mem_blockDiagAlg {o' : n → ℤ} {b : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb_mem : b ∈ blockDiagAlg ε) (h_order : ∀ i j : n, ε i = ε j → o' j < o' i → o j < o i) :
    IsBorelMatrix o' b := by
  refine ⟨fun i j hij ↦ ?_, hb.2⟩
  by_cases h_sign : ε i = ε j
  · exact hb.1 (h_order i j h_sign hij)
  · exact mem_blockDiagAlg.1 hb_mem i j h_sign

/-! ### Factorisations near the identity -/

open _root_.Matrix.Norms.L2Operator in
/-- Each block diagonal matrix `y` near `1` is `(1 + z) * b`, where `z` is block diagonal and
strictly lower triangular for the order `o`, and `b` is block diagonal, invertible and upper
triangular. Both factors lie in a given neighbourhood `P` of `1`. The order `o` may have ties. -/
theorem eventually_exists_eq_lower_mul_borel (ε : n → ℤˣ) (o : n → ℤ)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 1) :
    ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε → ∃ z b : Matrix n n ℂ,
      (∀ i j : n, ¬(o j < o i ∧ ε i = ε j) → z i j = 0) ∧
      b ∈ blockDiagAlg ε ∧
      IsBorelMatrix o b ∧
      1 + z ∈ P ∧
      b ∈ P ∧
      y = (1 + z) * b := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask ε o).restrictScalars ℝ
  have h_supp (Z : Matrix n n ℂ) (i j : n) (hij : ¬(o j < o i ∧ ε i = ε j)) : L Z i j = 0 := by
    simp [L, hij]
  have h_mem (Z : Matrix n n ℂ) : 1 + L Z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ h_supp Z i j fun h ↦ h_sign h.2)
  have h_idem (Z : Matrix n n ℂ) : lowerMask ε o (L Z) = lowerMask ε o Z := by
    ext i j
    simp +contextual [L]
  -- The chart `ψ` at `1` of `exists_borel_chart` for the map `Z ↦ 1 + Z`: it is differentiable at
  -- `1`, takes the value `0` there, and gives the factorisation recorded at the end of the proof.
  obtain ⟨ψ, ⟨hψ_deriv, hψ_one⟩, h_chart⟩ :=
    exists_borel_chart ε o L (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1) h_mem h_idem
  have h_near (M : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) :
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, 1 + M (ψ y) ∈ P :=
    (continuousAt_const.add
      (M.continuous.continuousAt.comp hψ_deriv.continuousAt)).preimage_mem_nhds
        (by simpa [hψ_one] using hP)
  filter_upwards [h_chart, h_near L, h_near (1 - L)] with y hy h_lower h_upper hy_mem
  obtain ⟨hb, ⟨-, hb_mem⟩, hy_eq⟩ : IsBorelMatrix o (1 + (1 - L) (ψ y)) ∧
      (1 + L (ψ y) ∈ blockDiagAlg ε ∧ 1 + (1 - L) (ψ y) ∈ blockDiagAlg ε) ∧
      y = (1 + L (ψ y)) * (1 + (1 - L) (ψ y)) := hy hy_mem
  exact ⟨L (ψ y), 1 + (1 - L) (ψ y), h_supp (ψ y), hb_mem, hb, h_lower, h_upper, hy_eq⟩

/-- Each matrix `g` near `1` is `x' * a * x` with `a` block diagonal and in a given neighbourhood
`P` of `1`, with `x - 1` in the upper right block (rows of sign `1`, columns of sign `-1`) and
`x' - 1` in the lower left block. -/
theorem eventually_exists_eq_corner_mul_mul_corner (ε : n → ℤˣ) {P : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 1) :
    ∀ᶠ g : Matrix n n ℂ in 𝓝 1, ∃ x' a x : Matrix n n ℂ,
      IsInCornerBlock ε (-1) (x' - 1) ∧
      a ∈ blockDiagAlg ε ∧
      a ∈ P ∧
      IsInCornerBlock ε 1 (x - 1) ∧
      g = x' * a * x := by
  -- Factor `g = (1 + z) * b` for the two-level order `-ε` (for the constant signs `1` every matrix
  -- is block diagonal). Take `a` the block diagonal part of `b`, `x' = 1 + z` and `x = a⁻¹ * b`.
  have h_part : ∀ᶠ b : Matrix n n ℂ in 𝓝 1,
      blockDiagPart ε b ∈ P ∧ (blockDiagPart ε b).det ≠ 0 :=
    (blockDiagPart ε).continuous.tendsto' 1 1 (blockDiagPart_of_mem (one_mem _))
      (Eventually.and hP (ContinuousAt.eventually_ne (by fun_prop) (by simp)))
  filter_upwards [eventually_exists_eq_lower_mul_borel 1 (fun i ↦ -(ε i : ℤ)) h_part] with g hg
  obtain ⟨z, b, hz, -, hb, -, ⟨ha_near, ha_det⟩, rfl⟩ := hg mem_blockDiagAlg_one
  set a : Matrix n n ℂ := blockDiagPart ε b with ha
  have ha_mem : a ∈ blockDiagAlg ε := blockDiagPart_mem b
  have h_level (s t : ℤˣ) : -(t : ℤ) < -(s : ℤ) ↔ s = -1 ∧ t = 1 := by
    rcases units_eq_one_or s with rfl | rfl <;> rcases units_eq_one_or t with rfl | rfl <;> simp
  have h_lower : IsInCornerBlock ε (-1) z :=
    fun i j hij ↦ hz i j fun h_below ↦ hij ((h_level (ε i) (ε j)).1 h_below.1)
  have h_upper : IsInCornerBlock ε 1 (b - a) := by
    intro i j hij
    by_cases h_sign : ε i = ε j
    · simp [ha, blockDiagPart, h_sign]
    · -- Entries off the blocks and outside the upper right one lie in the lower left one.
      have h_signs : ε i = -1 ∧ ε j = 1 := by
        grind [units_eq_one_or (ε i), units_eq_one_or (ε j)]
      simp [ha, blockDiagPart, h_sign, hb.1 ((h_level (ε i) (ε j)).2 h_signs)]
  have h_sub : a⁻¹ * b - 1 = a⁻¹ * (b - a) * 1 := by
    rw [mul_one, mul_sub, nonsing_inv_mul a ha_det.isUnit]
  refine ⟨1 + z, a, a⁻¹ * b, by rwa [add_sub_cancel_left], ha_mem, ha_near, ?_,
    by rw [mul_assoc, mul_nonsing_inv_cancel_left a b ha_det.isUnit]⟩
  rw [h_sub]
  exact h_upper.mul_mul (blockDiagAlg.inv_mem ha_mem) (one_mem _)

/-- For a weight that decreases weakly along the injective order `o`, multiplying by an invertible
lower triangular `b'` on the left and an upper triangular `b` on the right multiplies
`weightMinors v` (the product of the leading minors of size `i` along `o` to the powers
`v i - v (i + 1)`, with `v (n + 1) = 0`) by the characters of the two diagonals. -/
theorem IsKDominant.weightMinors_mul_mul_of_isBorelMatrix {v : n → ℤ} (ho : o.Injective)
    (hv : IsKDominant 1 o v) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    weightMinors v (b' * y * b) = diagChar v b' * diagChar v b * weightMinors v y := by
  rw [hv.weightMinors_mul_borel ho ((det_mul b' y).trans_ne (mul_ne_zero hb'.2 hy))
      mem_blockDiagAlg_one hb,
    hv.weightMinors_oppBorel_mul ho hy mem_blockDiagAlg_one hb', mul_right_comm]

/-! ### The model function -/

/-- Let the order `o` put the signs `1` first and let `w` decrease weakly within each block. For
invertible `b'`, `y`, `b` with `b'` lower and `b` upper triangular for `o`, the model function
`holMinors ε w` at `b' * y * b` is its value at `y` times `∏ i, b' i i ^ w i` and
`∏ i, b i i ^ w i`. -/
theorem holMinors_oppBorel_mul_mul_borel (ho : IsPosFirstOrder ε o) {w : n → ℤ}
    (hw : IsKDominant ε o w) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    holMinors ε w (b' * y * b) = diagChar w b' * diagChar w b * holMinors ε w y := by
  -- Numerator and denominator obey this rule, with the weights `w + c` and `c`.
  let c (i : n) : ℤ := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  obtain ⟨h_num, h_den⟩ : IsKDominant 1 o (fun i ↦ w i + c i) ∧ IsKDominant 1 o c :=
    ho.isKDominant_shift (u := fun _ : Unit ↦ w) (fun _ ↦ hw) ()
  have h_add {z : Matrix n n ℂ} (hz : ∀ i : n, z i i ≠ 0) :
      diagChar (fun i ↦ w i + c i) z = diagChar w z * diagChar c z := by
    simp [diagChar, zpow_add₀, hz, prod_mul_distrib]
  have h_ne {z : Matrix n n ℂ} (hz : ∀ i : n, z i i ≠ 0) : diagChar c z ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hz i)
  have hb'_diag : ∀ i : n, b' i i ≠ 0 := hb'.diag_ne_zero (neg_injective.comp ho.1)
  have hb_diag : ∀ i : n, b i i ≠ 0 := hb.diag_ne_zero ho.1
  change weightMinors (fun i ↦ w i + c i) (b' * y * b) / weightMinors c (b' * y * b) =
    diagChar w b' * diagChar w b * (weightMinors (fun i ↦ w i + c i) y / weightMinors c y)
  rw [h_num.weightMinors_mul_mul_of_isBorelMatrix ho.1 hb' hy hb,
    h_den.weightMinors_mul_mul_of_isBorelMatrix ho.1 hb' hy hb, h_add hb'_diag, h_add hb_diag]
  field_simp [h_ne hb'_diag, h_ne hb_diag]

open _root_.Matrix.Norms.L2Operator in
/-- With `c = 2 * ∑ j, |w j|` on the indices of sign `1` and zero elsewhere, `holMinors ε w` is the
quotient of the products of principal minors of weights `w + c` and `c`. It is analytic at each
point of `U(diag ε)`, for every weight `w`. -/
theorem analyticAt_holMinors (w : n → ℤ) (g : USign ε) : AnalyticAt ℂ (holMinors ε w) g := by
  -- The denominator is a power of the principal minor on the signs `1`, nonzero on the group.
  have hg : (g : Matrix n n ℂ).det ≠ 0 := GeneralLinearGroup.det_ne_zero _
  refine (analyticAt_weightMinors hg).div (analyticAt_weightMinors hg) ?_
  rw [weightMinors_ite_eq_zpow hg (by positivity)]
  exact zpow_ne_zero _ (U.principalMinor_sign_ne_zero 1 g)

open _root_.Matrix.Norms.L2Operator in
/-- Let `f` and `f'` be functions of a matrix that are analytic at each point of `U(diag ε)`. If
they agree on a neighbourhood of `1` in the group, they agree on the whole group. -/
theorem USign.eq_of_analyticAt_of_eventually_eq {f f' : Matrix n n ℂ → ℂ}
    (hf : ∀ g : USign ε, AnalyticAt ℂ f g) (hf' : ∀ g : USign ε, AnalyticAt ℂ f' g)
    (h_near : ∀ᶠ g : USign ε in 𝓝 1, f g = f' g) (g : USign ε) : f g = f' g := by
  -- Restrict both functions to an analytic path from `1` to `g`.
  obtain ⟨c, hc_zero, rfl, hc, -⟩ : ∃ c : ℝ → USign ε, c 0 = 1 ∧ c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg 1 :=
    exists_analytic_path (ε' := 1) (.inl rfl) g mem_blockDiagAlg_one
  have hc_cont : Continuous c :=
    continuous_U_iff_matrix.2 (continuous_iff_continuousAt.2 fun t ↦ (hc t).continuousAt)
  have h_comp {q : Matrix n n ℂ → ℂ} (hq : ∀ g : USign ε, AnalyticAt ℂ q g) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ q (c t)) Set.univ :=
    fun t _ ↦ (hq (c t)).restrictScalars.comp_of_eq (hc t) rfl
  have h_path : (fun t : ℝ ↦ f (c t)) = fun t : ℝ ↦ f' (c t) :=
    (h_comp hf).eq_of_eventuallyEq (h_comp hf') ((hc_cont.tendsto' 0 1 hc_zero).eventually h_near)
  exact congrFun h_path 1

/-! ### The coefficient in the holomorphic chamber -/

variable {l : HCParam ε} {h : ℕ}

omit [DecidableEq n] in
/-- If the parameter `l`, of some gap `h` (its entries are distinct, of the parity of `n - 1`, and
those of `l / 2` at opposite signs are at least `h` apart), decreases along the order `o` within
each block of equal signs, then the highest weight `l.lowestKType` of its lowest `K`-type decreases
weakly along `o` in each block. -/
theorem HCParam.HasGap.isKDominant_lowestKType_of_order (hl : l.HasGap h)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) : IsKDominant ε o l.lowestKType :=
  fun i j h_sign hij ↦ hl.isKDominant_lowestKType i j h_sign (neg_lt_neg (h_same i j h_sign hij))

/-- Let `l` be a parameter of some gap `h` (in particular with distinct entries) whose entries at
the signs `1` lie below those at the signs `-1`. Let `a` be invertible, `x' - 1` in the lower left
and `x - 1` in the upper right block. Then Flensted-Jensen's integral `l.flenstedJensen 1` (an
integral over `k` in `K` whose integrand has denominator
`weightMinors (-paramAddRho l) (kᴴ * g * k)`), based at the identity, has the same value at
`x' * a * x` and at `a`. -/
theorem flenstedJensen_corner_mul_mul_corner (hl : l.HasGap h)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) {x' a x : Matrix n n ℂ}
    (hx' : IsInCornerBlock ε (-1) (x' - 1)) (ha : a.det ≠ 0) (hx : IsInCornerBlock ε 1 (x - 1)) :
    l.flenstedJensen 1 (x' * a * x) = l.flenstedJensen 1 a := by
  -- In the order of decreasing `l` the signs `-1` come first, so the conjugates of `x'` by `K` are
  -- upper and those of `x` are lower unipotent. They do not change the denominator of the
  -- integrand, a product of minors of weight `-(λ + ρ)`, which increases in that order.
  have h_dom : IsKDominant 1 l (-paramAddRho l) := hl.isKDominant_neg_paramAddRho
  have h_denom (k : maxCompactU ε) :
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (x' * a * x) * k) =
        weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * a * k) := by
    obtain ⟨h_left, h_left_char⟩ : IsBorelMatrix (-l) ((k : Matrix n n ℂ)ᴴ * x' * k) ∧
        ∀ w : n → ℤ, diagChar w ((k : Matrix n n ℂ)ᴴ * x' * k) = 1 :=
      (hx'.conj_sub_one k).isBorelMatrix_and_diagChar_eq_one hl.neg.injective
        fun i j hi hj ↦ neg_lt_neg (h_cross j i hj hi)
    obtain ⟨h_right, h_right_char⟩ : IsBorelMatrix l ((k : Matrix n n ℂ)ᴴ * x * k) ∧
        ∀ w : n → ℤ, diagChar w ((k : Matrix n n ℂ)ᴴ * x * k) = 1 :=
      (hx.conj_sub_one k).isBorelMatrix_and_diagChar_eq_one hl.injective h_cross
    have h_split : (k : Matrix n n ℂ)ᴴ * (x' * a * x) * k =
        (k : Matrix n n ℂ)ᴴ * x' * k * ((k : Matrix n n ℂ)ᴴ * a * k) *
          ((k : Matrix n n ℂ)ᴴ * x * k) := by
      simp [← maxCompactU.coe_inv, mul_assoc]
    rw [h_split, h_dom.weightMinors_mul_mul_of_isBorelMatrix hl.injective h_left
      (by simp [ha, GeneralLinearGroup.det_ne_zero]) h_right, h_left_char, h_right_char,
      one_mul, one_mul]
  simp only [flenstedJensen, h_denom]

/-- Let the order `o` put the signs `1` first, and let the parameter `l` decrease along `o` within
each block. It has some gap `h`: its entries are distinct, of the parity of `n - 1`, and those of
`l / 2` at opposite signs are at least `h` apart. On block diagonal matrices `a` near `1`,
Flensted-Jensen's integral `l.flenstedJensen 1 a` (based at the identity; an integral over `k` in
`K` with denominator `weightMinors (-paramAddRho l) (kᴴ * a * k)`) is the model function
`holMinors`, a quotient of products of principal minors, for the highest weight `l.lowestKType` of
the lowest `K`-type. -/
theorem eventually_flenstedJensen_eq_holMinors_of_mem_blockDiagAlg (hl : l.HasGap h)
    (ho : IsPosFirstOrder ε o) (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i) :
    ∀ᶠ a : Matrix n n ℂ in 𝓝 1,
      a ∈ blockDiagAlg ε → l.flenstedJensen 1 a = holMinors ε l.lowestKType a := by
  -- Write `a = b' * b` with `b' = 1 + z` lower and `b` upper triangular, both block diagonal. Such
  -- factors multiply both sides by the same characters, and both sides are `1` at `1`.
  have h_acc : {z : Matrix n n ℂ | z.IsAccretive} ∈ 𝓝 1 := PosDef.one.isAccretive.setOf_mem_nhds
  have h_dom : IsKDominant ε o l.lowestKType := hl.isKDominant_lowestKType_of_order h_same
  have h_order {i j : n} (h_sign : ε i = ε j) (hij : l j < l i) : o i < o j := by
    grind [ho.1.eq_iff (a := i) (b := j)]
  filter_upwards [eventually_exists_eq_lower_mul_borel ε o h_acc, h_acc] with a ha ha_acc ha_mem
  obtain ⟨z, b, hz, hb_mem, hb, (hb'_acc : (1 + z).IsAccretive), -, rfl⟩ := ha ha_mem
  have hb'_mem : 1 + z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ hz i j fun hij ↦ h_sign hij.2)
  have hb' : IsBorelMatrix (-o) (1 + z) := ⟨blockTriangular_one.add fun i j hij ↦
    hz i j fun h_lt ↦ h_lt.1.not_gt (neg_lt_neg_iff.1 hij), hb'_acc.det_ne_zero⟩
  -- Inside the blocks the order `o` is the order of decreasing `l`.
  have hb'_param : IsBorelMatrix l (1 + z) :=
    hb'.of_mem_blockDiagAlg hb'_mem fun i j h_sign hij ↦ neg_lt_neg (h_order h_sign hij)
  have hb_param : IsBorelMatrix (-l) b :=
    hb.of_mem_blockDiagAlg hb_mem fun i j h_sign hij ↦ h_order h_sign.symm (neg_lt_neg_iff.1 hij)
  have h_one : l.flenstedJensen 1 1 = holMinors ε l.lowestKType 1 := by
    simpa [dsCoeff, holMinors] using dsCoeff_one (l := l)
  calc l.flenstedJensen 1 ((1 + z) * b)
      = diagChar l.lowestKType (1 + z) * diagChar l.lowestKType b * l.flenstedJensen 1 1 := by
        simpa only [mul_one] using flenstedJensen_triangular_mul_mul_triangular hl hb'_mem hb'_param
          hb_mem hb_param PosDef.one.isAccretive (by rwa [mul_one])
    _ = holMinors ε l.lowestKType ((1 + z) * b) := by
        rw [h_one, ← holMinors_oppBorel_mul_mul_borel ho h_dom hb' (by simp) hb, mul_one]

/-- Let the order `o` put the signs `1` first. Let the parameter `l` (distinct entries of the parity
of `n - 1`, with some gap `h` between opposite signs) decrease along `o` within each block, and let
its entries at the signs `1` lie below those at the signs `-1`. Then the coefficient `l.dsCoeff`,
the normalised integral of Flensted-Jensen, equals on `U(diag ε)` the model function `holMinors`,
a quotient of products of principal minors, for the highest weight `l.lowestKType` of the lowest
`K`-type. -/
theorem dsCoeff_eq_holMinors_lowestKType (hl : l.HasGap h) (ho : IsPosFirstOrder ε o)
    (h_same : ∀ i j : n, ε i = ε j → o i < o j → l j < l i)
    (h_cross : ∀ i j : n, ε i = 1 → ε j = -1 → l i < l j) (g : USign ε) :
    l.dsCoeff g = holMinors ε l.lowestKType g := by
  -- Both sides are analytic on the group, so it is enough to treat `g = x' * a * x` near `1`.
  refine USign.eq_of_analyticAt_of_eventually_eq l.analyticAt_dsCoeff
    (analyticAt_holMinors l.lowestKType) ?_ g
  have h_dom : IsKDominant ε o l.lowestKType := hl.isKDominant_lowestKType_of_order h_same
  have h_acc : ∀ᶠ z : Matrix n n ℂ in 𝓝 1, z.IsAccretive := PosDef.one.isAccretive.setOf_mem_nhds
  have h_coe : Tendsto (fun g : USign ε ↦ (g : Matrix n n ℂ)) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) 1 1 rfl
  filter_upwards [h_coe.eventually h_acc,
    h_coe.eventually (eventually_exists_eq_corner_mul_mul_corner ε (h_acc.and
      (eventually_flenstedJensen_eq_holMinors_of_mem_blockDiagAlg hl ho h_same)))]
    with g hg_acc hg
  obtain ⟨x', a, x, (hx' : IsInCornerBlock ε (-1) (x' - 1)), ha_mem,
    ⟨(ha_acc : a.IsAccretive), ha_eq⟩, (hx : IsInCornerBlock ε 1 (x - 1)),
    (hg_eq : (g : Matrix n n ℂ) = x' * a * x)⟩ := hg
  -- In the order `o` the factors `x'` and `x` are lower and upper unipotent.
  obtain ⟨h_lower, h_lower_char⟩ : IsBorelMatrix (-o) x' ∧ ∀ w : n → ℤ, diagChar w x' = 1 :=
    hx'.isBorelMatrix_and_diagChar_eq_one (neg_injective.comp ho.1)
      fun i j hi hj ↦ neg_lt_neg (ho.2 j i hj hi)
  obtain ⟨h_upper, h_upper_char⟩ : IsBorelMatrix o x ∧ ∀ w : n → ℤ, diagChar w x = 1 :=
    hx.isBorelMatrix_and_diagChar_eq_one ho.1 ho.2
  calc l.dsCoeff g = l.flenstedJensen 1 g := by
        rw [dsCoeff_eq_flenstedJensen hl (one_mem _) (by simpa using hg_acc), inv_one, one_mul]
    _ = l.flenstedJensen 1 a := by
        rw [hg_eq, flenstedJensen_corner_mul_mul_corner hl h_cross hx' ha_acc.det_ne_zero hx]
    _ = holMinors ε l.lowestKType a := ha_eq ha_mem
    _ = holMinors ε l.lowestKType g := by
        rw [hg_eq, holMinors_oppBorel_mul_mul_borel ho h_dom h_lower ha_acc.det_ne_zero h_upper,
          h_lower_char, h_upper_char, one_mul, one_mul]

end

/-- The holomorphic chamber. Let the order `o` on the `n` indices put the signs `1` first. Let `w`
decrease weakly along `o` within each block of equal signs, and let `w i + γ ≤ w j` for `ε i = 1`,
`ε j = -1`, where `γ > 500 n³ + A + n + 1`. Let `l = 2 w + 2 ρ`, where
`2 ρ a = #{j | o a < o j} - #{j | o j < o a}`; so `l = 2 λ` with `λ a = w a + (n + 1) / 2 - r` for
`r = 1, …, n` the rank of `a` in `o`. Then (a) `l` satisfies `HCParam.HasLargeGap A`, i.e. it is a
parameter for the signs `ε` with gap `500 n³ + A`; (b) for every `g` in the unitary group
`U(diag ε)`, the coefficient `New.HCParam.dsCoeff l g` equals `New.holMinors ε w g`.

Here `dsCoeff` is the normalised integral of Flensted-Jensen and `holMinors` the quotient of
principal minors of weight `w`. -/
theorem dsCoeff_eq_holMinors {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
    (ho : IsPosFirstOrder ε o) [Nonempty n] (A γ : ℕ) (w : n → ℤ) (hw_dom : IsKDominant ε o w)
    (hw_gap : HasHolGap ε w γ) (hγ : 500 * Fintype.card n ^ 3 + A + Fintype.card n + 1 < γ) :
    let l : HCParam ε := 2 * w + twoRho (-o) ⊤
    l.HasLargeGap A ∧ ∀ g : USign ε, l.dsCoeff g = holMinors ε w g := by
  -- Compute the gap and the lowest `K`-type; then `dsCoeff_eq_holMinors_lowestKType` applies.
  intro l
  have h_inj : o.Injective := ho.1
  have hl_eq (a : n) : l a = 2 * w a + (#{j | o a < o j} - #{j | o j < o a} : ℤ) := by
    simp [l, twoRho]
  -- From here only `hl_eq` is used; `grind` would otherwise unfold `l`.
  clear_value l
  -- Along `o`, `l` decreases inside a block and jumps up by at least `2 (γ - n)` across the blocks.
  have h_same (a b : n) (h_sign : ε a = ε b) (hab : o a < o b) : l b < l a := by
    have h_rho : twoRho o ⊤ a < twoRho o ⊤ b := twoRho_lt_twoRho hab
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and] at h_rho
    grind [hw_dom a b h_sign hab]
  have h_jump (a b : n) (h_sign : ε a ≠ ε b) (hab : o a < o b) :
      2 * (γ - card n : ℤ) ≤ l b - l a := by
    obtain ⟨ha, hb⟩ : ε a = 1 ∧ ε b = -1 := by
      grind [IsPosFirstOrder, units_eq_one_or (ε a), units_eq_one_or (ε b)]
    -- Each of the two counts in `hl_eq` is less than `card n`.
    grind [hw_gap a b ha hb, card_lt_add_card_gt_add_one h_inj a,
      card_lt_add_card_gt_add_one h_inj b]
  have h_cross (a b : n) (ha : ε a = 1) (hb : ε b = -1) : l a < l b := by
    grind [h_jump a b (by simp [ha, hb]) (ho.2 a b ha hb)]
  have hl_gap : l.HasLargeGap A := by
    have h_distinct : Function.Injective l := fun a b ↦ by
      -- By `h_same` within a block and by `h_jump` across the blocks.
      grind [(o a).lt_or_le (o b), eq_or_ne (ε a) (ε b)]
    have h_parity (a : n) : Even (l a + card n - 1) := by
      -- The two counts in `hl_eq` add up to `card n - 1`.
      grind [card_lt_add_card_gt_add_one h_inj a]
    have h_apart (a b : n) (h_sign : ε a ≠ ε b) : 2 * (gapThreshold n A : ℤ) ≤ |l a - l b| := by
      -- By `h_jump` and `hγ`.
      rw [gapThreshold]
      grind
    exact ⟨h_distinct, h_parity, h_apart⟩
  -- We have `2 * l.lowestKType = l + 2ρ_n - 2ρ_c`, with the sums of the noncompact and the compact
  -- roots positive for `l`. As `l` orders equal signs like `-o` and unequal signs like `o`, these
  -- sums cancel the summand `2ρ` of `l` termwise, which leaves `2 w`.
  have h_cancel (i : n) : (#{j | o i < o j} - #{j | o j < o i} : ℤ) +
      twoRho l (fun a b ↦ ε a ≠ ε b) i - twoRho l (fun a b ↦ ε a = ε b) i = 0 := by
    simp only [twoRho, ← sum_boole, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun j _ ↦ ?_
    -- Termwise: by `h_same` and `h_jump`, `o i < o j` gives `l j < l i` exactly for equal signs.
    grind
  have h_type : l.lowestKType = w := by
    ext i
    linarith [two_mul_lowestKType hl_gap i, hl_eq i, h_cancel i]
  refine ⟨hl_gap, fun g ↦ ?_⟩
  rw [dsCoeff_eq_holMinors_lowestKType hl_gap ho h_same h_cross, h_type]

end HolomorphicChamber

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The peaks of a bounded holomorphic form lie away from the cusps

`(V.move g).firstMinimum` is the length of a shortest vector of the lattice at g, cut off at 1. It
is small deep in a cusp.

* `New.Rows.IsPeak`: a peak of a bounded function F is a point where |F| exceeds half of its
  supremum. At a peak x, |F| is at most 2|F(x)| everywhere and F(x) ≠ 0. A point where |F| is at
  least |F(x)| is again a peak.
* `New.Rows.exists_isPeak`: a bounded nonzero function has a peak.
* `New.Rows.IsPeak.le_firstMinimum`: let the order put the signs +1 first, and let F be a bounded
  form, holomorphic of a weight with gap 1 and entries in [-A, A] where A ≥ 2, and of a level
  p = -p̄ with im (Φ w p) in (0, A'] where A' ≥ 1. At every peak g of F the first minimum is at
  least (A A')^(-1/2).

A short lattice vector v is isotropic, and the transvection 1 - p v v^* J fixes F(g ·). Completing
squares writes the points n(z) = 1 - p z v v^* J of its one-parameter group, for im z > -1, as h b
with h real and b triangular (`New.Rows.exists_unitary_mul_triangular_of_pos`). The factor b^u is
bounded and tends to 0 as im z → ∞ (`New.Rows.exists_unitary_mul_triangular`). So z ↦ F(g n(z))
extends to a bounded holomorphic function of period 1 on im z > -1 that vanishes at i∞, and the
Schwarz lemma makes F(g) too small for a peak (`New.Rows.norm_le_of_transvection_invariant`). The
parameter is shifted by i, so that the half plane im z > -1 becomes the upper half plane and z = 0
becomes i.

Notions from other files:
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Rows.IsAdelicHol`: For every adelic g, some φ is analytic at all products h b (h preserving
  diag(s), b invertible and triangular for o, at each infinite place) and φ(h b) = b^u F(g·(h,1))
  (`New.IsHolOfWeight`).
* `New.HasHolGap`: The condition on signs ε, integer vector w and natural number γ that
  w_i + γ ≤ w_j whenever ε_i = +1 and ε_j = −1.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places. `V.vecAtPoint y` is the adelic vector
  x⁻¹y, and `V.move g` is the space (J, xg).
* `New.Rows.rapidOfLevel`: The functions F that are continuous, left invariant under the rational
  points of V and right invariant under the principal level K(a), and that decay rapidly (members of
  `V.rapidFunctions`).

## Relation to the literature

Known result: Siegel's argument that a cusp form is large only away from the cusps. Here it is
proved for unitary groups over a CM field, for scalar functions of vector-valued weight and for
bounded forms, with half the supremum in place of an attained maximum. The distance from the cusp is
measured by the first minimum of the lattice, bounded below explicitly in weight and level. Source:
C. Poor, D. Yuen, Linear dependence among Siegel modular forms, Math. Ann. 318 (2000) 205-234, Thm
1.3; M. Eichler, Math. Ann. 213 (1975) 281-291; for the factorisation, Gill, Golub, Murray,
Saunders, Math. Comp. 28 (1974) 505-535.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.UpperHalfPlane _root_.GRHReadable.Function _root_.Function _root_.Prod _root_.ComplexConjugate _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.Matrix.Norms.L2Operator

namespace New.Rows.IsPeak

lemma norm_le {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) (y : X) : ‖F y‖ ≤ 2 * ‖F x‖ := by
  linarith [le_ciSup hx.bddAbove y, hx.half_lt]

lemma ne_zero {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) : F x ≠ 0 :=
  norm_pos_iff.1 (by linarith [le_ciSup hx.bddAbove x, hx.half_lt])

end New.Rows.IsPeak
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Reproduction
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic Fock vectors and a reproducing formula by theta lifts

Polynomial vectors in the Fock model of a pair of unitary groups with signs `s` and `s'`: their
coefficients, their weights and the span of their translates. Then the reproducing formula, whose
hypotheses these facts supply.

* `New.Rows.linSubst_variableMinor`, `New.Rows.polyMatrixCoeff_eq_holMinorsPi_mul_conj`: a minor of
  variables is scaled by a principal minor of the group element. For a polynomial in the variables
  of sign `1` that is scaled in this way, the coefficient at `(u, 1)` is its value at `(1, 1)` times
  a function `holMinorsPi` times the conjugate of another.
* `New.Rows.prod_variableMinor_mem_holomorphicData`,
  `New.Rows.letterPoly_highestVector_mem_holomorphicData`: two families of nonzero holomorphic
  vectors.
* `New.Rows.realPairWeil_mem_span_pairedDetProd`: the definite second group moves a power of a minor
  into the span of the products of minors of Y times the matrix of variables, for any invertible
  matrix Y over E.
* `New.Rows.reproducing_formula_modKernel`: at each point, convolution with `holMinorsPi s u` is a
  finite combination of values of theta lifts to a definite group of rank above `2 * card n`.

Notions from other files:
* `New.PairFock E s s'`: the Fock space of `n' × n` matrices at every infinite place, with the signs
  `New.homSigns s s'`, that is `s'(i) s(j)`, repeated at every place by `New.realSigns`.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.realPairWeil γ e`: the real Weil representation of the pair of unitary groups, twisted by
  `det ^ (-e)` on the first group and `det ^ γ` on the second.
* `New.Rows.holomorphicData s s' O u γ e`: the Fock vectors all of whose coefficients are
  holomorphic of weight `u` on the first group, for the order `O` of its coordinates.
* `New.holMinorsPi s u`: the product over the infinite places of the quotients of minors of weight
  `u`, a function on the product of the unitary groups of signs `s`.

## Relation to the literature

Known result: Basis problem in the stable range, as a reproducing formula. This is a unitary version
at a fixed level, in which pairing with a holomorphic discrete series coefficient is, at each point,
a finite combination, the same for all functions of that level, of values of theta lifts to a large
definite group. It is deduced from injectivity by linear duality. Source: S. Böcherer, Über die
Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen, Math. Z. 183 (1983); J.-S. Li, Crelle 428
(1992).

See also `Lib.Weil.Fock.OscillatorPair` and `Lib.Weil.DualPair.HolomorphicData`.
-/

namespace New.Rows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.SiegelWeil _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Submodule _root_.NumberField _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Fintype _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.Complex _root_.Function.Complex

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {s : n → ℤˣ} {O : n → ℤ} {E : Type} [Field E] [CMType E]
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {s' : n' → ℤˣ}

/-! ### The coefficient of a product of minors -/

/-- Let the rows `i a` all have sign `κ` for `s'` and let `c` enumerate the indices of sign `κ`
for `s`. The linear substitution of the matrix variables `X (τ, r, k)` by which `(u⁻¹, 1)` acts
multiplies `variableMinor τ i c`, the minor of the variables at the place `τ` in rows `i` and
columns `c`, by the principal minor of `u τ` on the indices of sign `κ`. -/
lemma linSubst_variableMinor {i : p → n'} {c : p → n} {κ : ℤˣ} (hi : ∀ a : p, s' (i a) = κ)
    (hc : c.Injective) (h_range : ∀ k : n, s k = κ ↔ k ∈ Set.range c) (u : GInf E s)
    (τ : InfinitePlace E) :
    linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) (variableMinor τ i c) =
      principalMinor (u τ) (fun k : n ↦ s k = κ) • variableMinor τ i c := by
  -- The substitution multiplies the transposed matrix of variables on the left by the block of
  -- `u τ` on the indices of sign `κ`, which `c` enumerates; take determinants.
  have h_var (a b : p) :
      linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) (X (τ, i b, c a)) =
        ∑ j : p, (u τ : Matrix n n ℂ) (c a) (c j) • X (τ, i b, c j) := calc
    _ = ∑ k : n, (if s k = κ then (u τ : Matrix n n ℂ) (c a) k else 0) • X (τ, i b, k) := by
      simp [complexLinearPart, linSubst, posProj, blockDiagonal_apply, (h_range _).2, hi,
        sum_prod_type, mul_eq_one_iff_eq_inv', one_apply, pairSign, pairHomInf, pairHom]
    _ = _ := (sum_of_injective c hc _ _ (by simp +contextual [h_range]) (by simp [h_range])).symm
  have h_minor : principalMinor (u τ) (fun k : n ↦ s k = κ) =
      (of fun a b : p ↦ (u τ : Matrix n n ℂ) (c a) (c b)).det :=
    (det_submatrix_equiv_self
      ((Equiv.ofInjective c hc).trans (Equiv.subtypeEquivRight h_range).symm) _).symm
  rw [variableMinor, ← det_transpose, AlgHom.map_det, ← C_mul', h_minor, C.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun a b ↦ by simpa [mul_apply, C_mul'] using h_var a b)

/-- The principal minor of the action of `(u, 1)` on matrices of variables, on the variables of sign
`-1` for `homSigns s s'`, is the product over the places `w` and the rows `r` of the minor of `u w`
of sign `s' r` over `det (u w)`. -/
lemma principalMinor_pairHomInf_neg (s : n → ℤˣ) (s' : n' → ℤˣ) (u : GInf E s) :
    principalMinor (pairHomInf (s' := s') (u, 1))
        (fun i : InfinitePlace E × n' × n ↦ realSigns E (homSigns s s') i = -1) =
      ∏ w : InfinitePlace E,
        (principalMinor (u w) (fun k : n ↦ s k = 1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = 1} *
        (principalMinor (u w) (fun k : n ↦ s k = -1) / (u w : Matrix n n ℂ).det) ^
          card {r : n' // s' r = -1} := by
  -- The minor splits over the places and the rows; the row `r` gives the minor of `(u w)⁻¹` of
  -- sign `-s' r`, which `jacobi_complementary_minor` turns into that of `u w` of sign `s' r`.
  have by_sign (w : InfinitePlace E) :
      ∏ σ : ℤˣ, ∏ _r : {r : n' // s' r = σ},
          principalMinor (u w) (fun k : n ↦ σ * s k = 1) / (u w : Matrix n n ℂ).det =
        ∏ r : n', principalMinor (u w) (fun k : n ↦ s' r * s k = 1) / (u w : Matrix n n ℂ).det :=
    prod_fiberwise' s' _
  simp [one_kronecker, jacobi_complementary_minor, neg_eq_iff_eq_neg, div_pow, div_mul_div_comm,
    ← by_sign, pairHomInf, pairHom, pairSign, Int.units_ne_iff_eq_neg,
    GeneralLinearGroup.det_ne_zero]

/-- Let `P` be a polynomial in the variables of sign `1` for `homSigns s s'`, those `(w, r, k)` with
`s' r * s k = 1`, that the substitution attached to `u⁻¹` multiplies by the powers `ν`, `c` of the
two principal minors of `u`. Its coefficient `polyMatrixCoeff` (the pairing of its Fock vector with
the translate by `(u, 1)`) is the value at `(1, 1)` times `holMinorsPi s v u` times the conjugate of
`holMinorsPi s k u`, for `v = (-ν; r₊) + r₋ - e` and `k = (0; c + r₋)`. Here `r₋ = negCount s'`
and `r₊ = card n' - r₋` count the signs of `s'`, `(a; b)` has entries `a` where `s = 1` and `b`
elsewhere, and `e` is the weight of the character on the first group (`e = r₋` for the standard
splitting). -/
lemma polyMatrixCoeff_eq_holMinorsPi_mul_conj (s : n → ℤˣ) (s' : n' → ℤˣ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (hP : P ∈ supported ℂ {p : InfinitePlace E × n' × n | realSigns E (homSigns s s') p = 1})
    {ν c : InfinitePlace E → ℕ} (γ e : InfinitePlace E → ℤ)
    (hscale : ∀ u : GInf E s, linSubst (complexLinearPart (pairHomInf (s' := s') (u⁻¹, 1))) P =
      (∏ w : InfinitePlace E, principalMinor (u w) (fun k : n ↦ s k = 1) ^ ν w *
        principalMinor (u w) (fun k : n ↦ s k = -1) ^ c w) • P)
    (u : GInf E s) :
    polyMatrixCoeff s s' γ e P u 1 = polyMatrixCoeff s s' γ e P 1 1 *
      holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then -ν w + (negCount s' - e w)
        else (card n' - negCount s' : ℕ) + (negCount s' - e w)) u *
      conj (holMinorsPi s (fun (w : InfinitePlace E) (i : n) ↦
        if s i = 1 then 0 else c w + negCount s') u) := by
  -- `P` has no variable of sign `-1`, so it is harmonic, even with all coordinates in one group,
  -- and `fockMatrixCoeff_eq_fockInner` applies: the coefficient is `⟨v_P', v_P⟩` over the
  -- negative minor of `pairHomInf (u, 1)` and over `∏ det (u w) ^ e w`, with `P'` the substitution
  -- of `P` by `(complexLinearPart (pairHomInf (u, 1)))⁻¹`, which only scales `P`.
  let σ : InfinitePlace E × n' × n → ℤˣ := realSigns E (homSigns s s')
  have harmonic (i j : InfinitePlace E × n' × n) (h : σ i ≠ σ j) : _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0 := by
    have h_neg {k : InfinitePlace E × n' × n} (hk : σ k ≠ 1) : _root_.MvPolynomial.pderiv k P = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hk' ↦ hk (mem_supported.1 hP hk')
    by_cases hj : σ j = 1
    · rw [New.pderiv_comm, h_neg (h.trans_eq hj), map_zero]
    · rw [h_neg hj, map_zero]
  let t : ℂ := ∏ w : InfinitePlace E, principalMinor (u⁻¹ w) (fun k : n ↦ s k = 1) ^ ν w *
    principalMinor (u⁻¹ w) (fun k : n ↦ s k = -1) ^ c w
  have scale : linSubst (complexLinearPart (pairHomInf (s' := s') (u, 1)))⁻¹ P = t⁻¹ • P := by
    have ht : t ≠ 0 := by simp [t, prod_ne_zero_iff, U.principalMinor_sign_ne_zero, -Pi.inv_apply]
    rw [eq_inv_smul_iff₀ ht, ← map_smul, ← hscale u⁻¹, ← linSubst_mul]
    simp
  have coeff : polyMatrixCoeff s s' γ e P u 1 =
      (∏ w : InfinitePlace E, (u w : Matrix n n ℂ).det ^ e w)⁻¹ *
        (principalMinor (pairHomInf (s' := s') (u, 1)) fun i ↦ σ i = -1)⁻¹ *
        conj t⁻¹ * polyMatrixCoeff s s' γ e P 1 1 := by
    rw [polyMatrixCoeff, polyMatrixCoeff, realPairWeil_apply_apply, map_smul, ← fockMatrixCoeff,
      fockMatrixCoeff_eq_fockInner _ (d := const _ ()) (by simp)
      _ (fun i j _ ↦ harmonic i j) _ (fun i j _ ↦ harmonic i j), scale]
    simp [σ, mul_assoc, Prod.mk_one_one]
  -- The negative minor splits over the places and the rows, and the weights are constant on each
  -- sign, so both sides are products of powers of `det (u w)` and of its two minors, all nonzero.
  rw [coeff, principalMinor_pairHomInf_neg]
  simp (disch := lia) only [holMinorsPi, holMinors_ite_sign]
  simp [t, negCount, ← card_subtype_compl, ← U.principalMinor_coe_inv, ← inv_eq_conj,
    jacobi_complementary_minor, zpow_add₀, zpow_sub₀, div_pow, prod_mul_distrib,
    Int.units_ne_iff_eq_neg, GeneralLinearGroup.det_ne_zero]
  field_simp [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]

/-! ### Holomorphic products of minors and their translates -/

/-! ### The reproducing formula -/

end New.Rows
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

/-! ## Determinant count and character exponent at each infinite place -/

namespace New.Data

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`New.Data.signsW` and whose doubled parameter is `New.Data.paramW`; here `1 ≤ j ≤ m`.
-/

section SeparationWeights

open _root_.Fintype _root_.Int

variable {P : Parameters} (D : Data P)

/-- The number `300 n_* + t`, with `n_* = nStar D = 2 f t ^ 3`, is at most `D.halfGap = r ^ 8`. -/
lemma mul_nStar_add_t_le_halfGap : 300 * nStar D + D.t ≤ D.halfGap := D.nat_le_of_hasLogBound

variable {D} (j : D.LiftIndex) (τ : D.Φ)

/-- Twice the sum of the number of determinants in the positive columns at `τ` (`DetIndex j τ`), the
rank of `V″` and `m` is at most `5 b`, with `b = D.b` the size parameter of the weights
`D.liftWeight j`. -/
lemma two_mul_card_detIndex_add_le :
    (2 * (card (DetIndex j τ) + card (FirstFactorIndex j) + D.m) : ℕ) ≤ 5 * D.b := by
  have le_liftWeight :
      card (DetIndex j τ) + card (FirstFactorIndex j) + D.m ≤ D.liftWeight j τ := by
    rw [← card_detIndex_add_firstFactorCharExp j τ, card_firstFactorIndex]
    grind
  grw [le_liftWeight]
  grind [liftWeight_le_two_mul_b]

end SeparationWeights

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

end New.Data

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThetaKernelEstimates
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay of Fock matrix coefficients, sparse theta sums and the isolation estimate

This file holds the estimates behind the theorem that products span. The Heisenberg matrix
coefficients of a homogeneous Fock vector decay faster than any power. So in a theta sum over a
sparse lattice the term of `0` dominates, and a mean over additive characters produces such a sum.
Bounds for integrals of matrix coefficients of holomorphic discrete series then give the isolation
estimate `New.Data.norm_apply_one_le_of_forall_isPeak`, the last step of the proof: the mean over a
circle of peaks.

## Main definitions and results

* `New.Fock.norm_fockInner_realHeisenbergOp_le`: the decay of the coefficient `⟨v, ϱ(y) ω(σ) v⟩` in
  `y`.
* `New.Rows.firstMinimum_mul_le_hom`: the first minimum of `Hom (S, T)` is bounded below by the
  product of the first minima of `S` and `T`, up to an explicit constant.
* `New.Rows.exists_norm_modKernel_sub_fockInner_le`: for a suitable finite datum `Ψ` modulo `𝔪`, the
  theta kernel at real translates of `(g, h)` differs from a Fock matrix coefficient by a small
  error if the lattice of `Hom (S, T)` has no short vectors.
* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: the integral of the basic function of a weight
  with a large gap against a power of the norm, compared with a squared `L²` norm.
* `New.Data.norm_apply_one_le_of_forall_isPeak`: let a bounded function `K₀` be close, for every
  peak of a holomorphic `F`, to a holomorphic `K` whose weighted integral against the translate of
  `F` vanishes. Then `K₀ 1` is small.

Notions from other files:
* `New.Fock.fockSpace`: The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, β the Heisenberg bicharacter, e the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.fockInner`: The bounded sesquilinear form on the Fock space, conjugate-linear in the
  first variable, (c, c′) ↦ ∫ c̄ c′.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Space.vecAtPoint`: the adelic vector x⁻¹y of a rational vector y at the point x of a space;
  the lattice `New.Space.baseLattice` consists of the y for which it has integral finite part.
* `New.realCoord`: the Fock coordinates of an adelic vector: its components at the infinite places
  τ, times √(2π Im τ(j)), with j the element fixed by the Weil data.

## Relation to the literature

See `New.OneLift.ComparisonOperator.ProductsSpan` for related work. See
`Lib.Weil.DualPair.ThetaLiftConvergence` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## Decay of Heisenberg matrix coefficients of homogeneous Fock vectors

One estimate, `New.Fock.norm_fockInner_realHeisenbergOp_le`: for a homogeneous polynomial P and v =
v_P in the Fock space, the coefficient ⟨v, ϱ(y)ω(σ)v⟩ decays faster than any power of |y|, with
explicit constants and polynomial growth in ‖σ‖. Here ϱ = `New.Fock.realHeisenbergOp` is the
Heisenberg action, ω = `New.Fock.realWeil` the Weil representation of U(ε), and v_P =
`New.Fock.polyVector` ε P.
-/

/-!
## First minimum of Hom(S, T) and sparse theta sums

`New.Space.firstMinimum V` is the length of a shortest nonzero vector of the lattice of `V`, cut off
at `1`. A point `g` enters by moving the space, as in `V.move g`. `New.modKernel S T a b 𝔪 Ψ Q` is
the theta kernel of `(S, T)` for the characters `a`, `b`, the function `Ψ` on matrices modulo `𝔪`
and the polynomial `Q`.
-/

/-!
## Integrals of holomorphic discrete series coefficients and isolation

Archimedean estimates on `New.GInf E s`, the product of the groups `U(diag s)` over the `f`
infinite places. `New.holMinorsPi s k` is the basic function `Min^hol` of weight `k`, a product of
quotients of principal minors, written `m_k`. For dominant `k` (`New.IsKDominant`) with a large gap
between the two sign blocks (`New.HasHolGap`) it is a matrix coefficient of a holomorphic discrete
series. Below, `u`, `u'` are two such weights, the entries of `u` at most `5 b` in modulus, and
`b = D.b`, `n_* = New.Data.nStar D` for admissible data `D`.

* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: `∫ |m_u|²` is positive, and
  `∫ |m_u'(h)| |h| ^ (6 n_*) dh ≤ b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_mul_holMinorsPi`: a continuous function of growth at most
  `C |h| ^ (6 n_*)` is integrable against `m_u'`, with integral at most `C b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_holMinorsPi`: `m_u` is integrable; the bound on its entries is not needed.
-/

section Isolation

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.AddCircle _root_.NumberField

namespace New.Data

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.DiscreteSeries

/-- Let `D` be admissible data, with weight `b = D.b` and rank step `t = D.t`; in such data `b` is
very large against `t`. For natural numbers `n ≤ t` and `L ≤ 10 b + t`, the constant
`8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ (10 n³)` of `New.integral_tail_le` is at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
lemma eight_mul_pow_mul_two_pow_le {P : Parameters} (D : Data P) {n L : ℕ} (hn : n ≤ D.t)
    (hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t) :
    (8 * (2000 * (n + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) : ℝ) ≤
      2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  -- `le_of_hasLogBound` compares the logarithms of both sides: `b` is huge against `t`.
  have hbase : (2000 * (n + L + 1) ^ 6 : ℝ) ≤ D.b ^ 7 := by
    grw [hL, hn]
    exact D.le_of_hasLogBound
  have hb : 1 ≤ D.b ^ 7 := D.le_of_hasLogBound
  calc _ ≤ 2 ^ (3 * 1) * (D.b ^ 7) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) := by grw [hbase]; norm_num
    _ ≤ 2 ^ (3 * D.t ^ 3) * (D.b ^ 7) ^ (2 * D.t ^ 2) * 2 ^ (10 * D.t ^ 3) := by
        gcongr
        exacts [one_le_two, Nat.one_le_pow _ _ D.t_odd.pos, one_le_two]
    _ = _ := by ring

/-- Let `D` be admissible data, with weight `b = D.b`, rank step `t = D.t`, number `f = D.f` of
infinite places and `n_* = nStar D = 2 f t³`. Then the tail bound `B = 2 ^ (13 t³) b ^ (14 t²)` of
`integrable_tail_and_integral_le` satisfies `2 ^ (6 n_*) B ^ f ≤ b ^ n_*`. -/
lemma two_pow_mul_pow_f_le_b_pow_nStar {P : Parameters} (D : Data P) :
    2 ^ (6 * nStar D) * (2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) ^ D.f ≤ D.b ^ nStar D := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have hb_large : 2 ^ 25 ≤ D.b := D.le_of_hasLogBound
  have ht : 14 ≤ D.t := D.nat_le_of_hasLogBound
  calc _ = (2 ^ 25) ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (14 * D.t ^ 2)) := by
        rw [← pow_mul]
        ring
    _ ≤ D.b ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (D.t * D.t ^ 2)) := by gcongr
    _ = _ := by ring

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {o : n → ℤ} {u u' : D.Φ → n → ℤ}

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

omit [DecidableEq n] [Nonempty n] in
/-- For admissible data `D` and rank `n ≤ t = D.t` we have `2 n³ ≤ n_*`,
where `n_* = nStar D = 2 f t³`, since there are `f ≥ 1` infinite places. -/
lemma two_mul_card_pow_three_le_nStar (h_rank : card n ≤ D.t) : 2 * card n ^ 3 ≤ nStar D :=
  (by gcongr : 2 * card n ^ 3 ≤ 2 * D.t ^ 3).trans (Nat.le_mul_of_pos_left _ card_pos)

omit [DecidableEq n] in
/-- In rank `n ≥ 1` the order of decay `10 n³` exceeds `8 n²`, the threshold for integrability on
`U(diag s)`. -/
lemma eight_mul_card_sq_lt : 8 * card n ^ 2 < 10 * card n ^ 3 := by
  linarith [Nat.pow_le_pow_right (card_pos (α := n)) (Nat.le_succ 2),
    Nat.pow_pos (n := 2) (card_pos (α := n))]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weight `v` be
dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Let
`2 ρ = twoRho (-o) ⊤`, with entries `#{j | o i < o j} - #{j | o j < o i}`. Then `l = 2 v + 2 ρ` is a
doubled Harish-Chandra parameter of gap `500 n³ + 8 n_*`, and its discrete series coefficient
`dsCoeff` is `holMinors s v`: the quotient `m_{v+c} / m_c` of products of principal minors, where
`c i = 2 ∑ |v j|` at a sign `+1` and `c i = 0` otherwise. -/
lemma hasLargeGap_and_dsCoeff_eq_holMinors (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    {v : n → ℤ} (hv_dom : IsKDominant s o v) (hv_gap : HasHolGap s v (300 * nStar D)) :
    let l : HCParam s := 2 * v + twoRho (-o) ⊤
    l.HasLargeGap (8 * nStar D) ∧ ∀ g : USign s, l.dsCoeff g = holMinors s v g := by
  have hgap : 500 * card n ^ 3 + 8 * nStar D + card n + 1 < 300 * nStar D := by
    linarith [two_mul_card_pow_three_le_nStar h_rank, Nat.le_self_pow three_ne_zero (card n),
      Fintype.card_pos (α := n)]
  exact dsCoeff_eq_holMinors ho (8 * nStar D) (300 * nStar D) v hv_dom hv_gap hgap

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, and let the rank satisfy `1 ≤ n ≤ t`. For an
integer function `o` on the indices let `2 ρ = twoRho (-o) ⊤`, with entries
`#{j | o i < o j} - #{j | o j < o i}`. Let `l = 2 v + 2 ρ` be a doubled Harish-Chandra parameter of
gap `500 n³ + gap`, with `|v i| ≤ 5 b` for all `i`. Then the tail `deg(l) (2 / ‖g‖) ^ (10 n³)`, with
`deg` the formal degree, is integrable on `U(diag s)`, with integral at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
lemma integrable_tail_and_integral_le (h_rank : card n ≤ D.t) {v : n → ℤ} {l : HCParam s}
    {gap : ℕ} (hl : l = 2 * v + twoRho (-o) ⊤) (hl_gap : l.HasLargeGap gap)
    (hv_le : ∀ i : n, |(v i : ℝ)| ≤ 5 * D.b) :
    let tail (g : USign s) : ℝ := l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
    Integrable tail ∧ ∫ g : USign s, tail g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  intro tail
  let L : ℕ := 2 * ⌊5 * D.b⌋₊ + card n
  have hl_le (i : n) : |l i| ≤ L := by
    have hv_floor : (v i).natAbs ≤ ⌊5 * D.b⌋₊ := Nat.le_floor (by simpa using hv_le i)
    have hρ : |twoRho (-o) ⊤ i| ≤ card n := abs_twoRho_le ⊤ i (-o)
    calc |l i| = |2 * v i + twoRho (-o) ⊤ i| := by simp [hl]
      _ ≤ 2 * (v i).natAbs + |twoRho (-o) ⊤ i| := (abs_add_le _ _).trans_eq (by simp)
      _ ≤ L := by lia
  have hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t := by
    push_cast [L]
    grw [Nat.floor_le (by positivity), h_rank]
  obtain ⟨hint, hle⟩ : Integrable tail ∧ ∫ g : USign s, tail g ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (10 * card n ^ 3) :=
    integral_tail_le (hg := hl_gap) hl_le (10 * card n ^ 3) eight_mul_card_sq_lt
  exact ⟨hint, hle.trans (D.eight_mul_pow_mul_two_pow_le h_rank hL)⟩

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u' τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`|m_u'(h)| |h| ^ (6 n_*) ≤ 2 ^ (6 n_*) ∏_τ (2 / ‖h τ‖) ^ (10 n³)` for `h` in the archimedean group
`GInf D.E s`. Here `τ` runs over the infinite places, `m_u' = holMinorsPi s u'` is the product
over `τ` of the quotients of minors `holMinors s (u' τ)`, and `|h| = maxOpNorm h` is the largest
of the operator norms `‖h τ‖`. -/
lemma norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D)) (h : GInf D.E s) :
    ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) := by
  -- Use `6 n_*` more powers of decay at a place `a` of largest norm.
  obtain ⟨a, ha⟩ : ∃ a : D.Φ, ‖(h a : Matrix n n ℂ)‖ = maxOpNorm h := (IsGreatest.pi_norm _).1
  have ha_ne : ‖(h a : Matrix n n ℂ)‖ ≠ 0 := (one_pos.trans_le (U.one_le_norm (h a))).ne'
  have hdecay (τ : D.Φ) : ‖holMinors s (u' τ) (h τ)‖ ≤
      (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0) := by
    let l : HCParam s := 2 * u' τ + twoRho (-o) ⊤
    obtain ⟨hgap, hcoeff⟩ : l.HasLargeGap (8 * nStar D) ∧
        ∀ g : USign s, l.dsCoeff g = holMinors s (u' τ) g :=
      hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu'_dom τ) (hu'_gap τ)
    rw [← hcoeff]
    exact norm_dsCoeff_le_pow hgap (by lia) (h τ)
  calc ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)
      ≤ (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0)) *
          ‖(h a : Matrix n n ℂ)‖ ^ (6 * nStar D) := by
        grw [holMinorsPi, norm_prod, hdecay, ha]
    _ = (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)) *
          (2 / ‖(h a : Matrix n n ℂ)‖ * ‖(h a : Matrix n n ℂ)‖) ^ (6 * nStar D) := by
        simp only [pow_add, prod_mul_distrib, pow_ite, pow_zero, Fintype.prod_ite_eq', mul_pow,
          mul_assoc]
    _ = _ := by rw [div_mul_cancel₀ _ ha_ne, mul_comm]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`|m_u(h)| |h| ^ (6 n_*)` is integrable on `GInf D.E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`, and `|h| = maxOpNorm h` is the largest of
the operator norms `‖h τ‖`. -/
lemma integrable_norm_holMinorsPi_mul_pow (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable fun h : GInf D.E s ↦ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) := by
  have hcont : Continuous (holMinorsPi s u) := (isHolOfWeight_holMinorsPi ho hu_dom).continuous
  have hdom_int : Integrable fun h : GInf D.E s ↦
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) :=
    (Integrable.fintype_prod fun _ ↦ integrable_two_div_norm_pow eight_mul_card_sq_lt).const_mul _
  exact hdom_int.mono' (by fun_prop) (.of_forall fun h ↦ by
    simpa [abs_of_nonneg] using norm_holMinorsPi_mul_pow_le h_rank ho hu_dom hu_gap h)

omit [Nonempty n] in
/-- If the factor `holMinors s (u τ)` of `m_u = holMinorsPi s u` is the discrete series coefficient
of parameter `l τ` at every infinite place `τ`, then `∫ |m_u|²` is the inverse of the product of
the formal degrees of the `l τ`. -/
lemma integral_norm_holMinorsPi_sq_eq_inv_prod {l : D.Φ → HCParam s}
    (hl_coeff : ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g) :
    ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 = (∏ τ : D.Φ, (l τ).formalDegree)⁻¹ := by
  simp [holMinorsPi, HCParam.formalDegree, prod_pow, ← integral_fintype_prod_volume_eq_prod,
    hl_coeff]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`∫ |m_u|² > 0`, with the integral over `GInf D.E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`. -/
lemma integral_norm_holMinorsPi_sq_pos (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  let l (τ : D.Φ) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ : D.Φ, (l τ).HasLargeGap (8 * nStar D)) ∧
      ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu_dom τ) (hu_gap τ)
  rw [integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff]
  exact inv_pos.2 (prod_pos fun τ _ ↦ formalDegree_pos (hl_gap τ))

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy
`1 ≤ n ≤ t`. Let the order `o` put the signs `+1` first. Let the weights `u τ`, `u' τ` at the
infinite places `τ` be dominant within each sign block, with gap `300 n_*` between the blocks, and
let `u` have entries of modulus at most `5 b`. Write `m_u = holMinorsPi s u` for the product of
quotients of minors of weight `u`, and `|h| = maxOpNorm h` for the largest operator norm of `h` at
a place. Then `∫ |m_u|² > 0`, and `|m_u'(h)| |h| ^ (6 n_*)` is integrable with integral at most
`b ^ n_* ∫ |m_u|²`. -/
theorem integral_norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 ∧
    Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
    ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  refine ⟨integral_norm_holMinorsPi_sq_pos h_rank ho hu_dom hu_gap,
    integrable_norm_holMinorsPi_mul_pow h_rank ho hu'_dom hu'_gap, ?_⟩
  -- At each place the factors of `m_u` and `m_u'` are discrete series coefficients. So the
  -- integrand is at most `2 ^ (6 n_*) ∫ |m_u|²` times a product of tails
  -- `deg * (2 / ‖g‖) ^ (10 n³)`; the formal degrees are those of `u`, with product `(∫ |m_u|²)⁻¹`.
  let l (τ : D.Φ) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ, (l τ).HasLargeGap (8 * nStar D)) ∧
      ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu_dom τ) (hu_gap τ)
  let tail (τ : D.Φ) (g : USign s) : ℝ :=
    (l τ).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
  obtain ⟨htail_int, htail_le⟩ : (∀ τ : D.Φ, Integrable (tail τ)) ∧
      ∀ τ : D.Φ, ∫ g, tail τ g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) :=
    forall_and.1 fun τ ↦ integrable_tail_and_integral_le h_rank rfl (hl_gap τ) (hu_le τ)
  set I : ℝ := ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2
  have hI : I = (∏ τ, (l τ).formalDegree)⁻¹ := integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff
  have hdeg_pos (τ : D.Φ) : 0 < (l τ).formalDegree := formalDegree_pos (hl_gap τ)
  have hbound (h : GInf D.E s) : ‖‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)‖ ≤
      2 ^ (6 * nStar D) * I * ∏ τ, tail τ (h τ) := by
    rw [Real.norm_of_nonneg (by positivity), hI, prod_mul_distrib, mul_assoc,
      inv_mul_cancel_left₀ (prod_pos fun τ _ ↦ hdeg_pos τ).ne']
    exact norm_holMinorsPi_mul_pow_le h_rank ho hu'_dom hu'_gap h
  have hI_pos : 0 < I := integral_norm_holMinorsPi_sq_pos h_rank ho hu_dom hu_gap
  calc _ ≤ ∫ h : GInf D.E s, 2 ^ (6 * nStar D) * I * ∏ τ, tail τ (h τ) :=
        (le_abs_self _).trans (norm_integral_le_of_norm_le
          ((Integrable.fintype_prod htail_int).const_mul _) (.of_forall hbound))
    _ = 2 ^ (6 * nStar D) * (∏ τ, ∫ g, tail τ g) * I := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, mul_right_comm]
    _ ≤ 2 ^ (6 * nStar D) * (∏ _τ : D.Φ, 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) * I := by
        gcongr with τ
        exacts [fun τ _ ↦ integral_nonneg fun g ↦ mul_nonneg (hdeg_pos τ).le (by positivity),
          htail_le τ]
    _ ≤ D.b ^ nStar D * I := by grw [prod_const, card_univ, D.two_pow_mul_pow_f_le_b_pow_nStar]

/-- Let `D` be admissible data (`Data P`), `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the index
type `n` be nonempty with `card n ≤ t`. Let `s` be signs and let the order `o` put the indices of
sign `+1` first. Let the weights `u`, `u'` be K-dominant for `o` within each sign block, with gap
`300 n_*` between the blocks, and let the entries of `u` be at most `5 b` in modulus. Write
`m_u = holMinorsPi s u` and `|h| = maxOpNorm h` for `h` in `GInf D.E s`. If `A` is continuous on
`GInf D.E s` and `|A h| ≤ C |h| ^ (6 n_*)`, then `A m_u'` is integrable and
`|∫ A m_u'| ≤ C b ^ n_* ∫ |m_u|²`. -/
theorem integrable_mul_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {A : GInf D.E s → ℂ} {C : ℝ} (hA : Continuous A)
    (hA_le : ∀ h : GInf D.E s, ‖A h‖ ≤ C * maxOpNorm h ^ (6 * nStar D)) :
    Integrable (A * holMinorsPi s u') ∧
    ‖∫ h : GInf D.E s, A h * holMinorsPi s u' h‖ ≤
      C * D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  obtain ⟨-, hint, hle⟩ : 0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 ∧
      Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
        D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 :=
    integral_norm_holMinorsPi_mul_pow_le h_rank ho hu_dom hu'_dom hu_gap hu'_gap hu_le
  have hC : 0 ≤ C := by simpa [maxOpNorm] using (norm_nonneg _).trans (hA_le 1)
  have hcont : Continuous (holMinorsPi s u') := (isHolOfWeight_holMinorsPi ho hu'_dom).continuous
  have hbound (h : GInf D.E s) : ‖A h * holMinorsPi s u' h‖ ≤
      C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) := by
    grw [norm_mul, hA_le, mul_assoc, mul_comm (maxOpNorm h ^ _)]
  refine ⟨(hint.const_mul C).mono' (by fun_prop) (.of_forall hbound), ?_⟩
  calc _ ≤ ∫ h : GInf D.E s, C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) :=
        norm_integral_le_of_norm_le (hint.const_mul C) (.of_forall hbound)
    _ ≤ _ := by grw [integral_const_mul, hle, mul_assoc]

/-- Let `D : Data P`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy `1 ≤ n ≤ t`. Let the
order `o` put the signs `+1` first, and let the weights `u τ` be dominant within each sign block,
with gap `300 n_*` between the blocks. Then `holMinorsPi s u`, the product of quotients of minors of
weight `u`, is integrable. -/
theorem integrable_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable (holMinorsPi s u) := by
  have hbound (h : GInf D.E s) :
      ‖holMinorsPi s u h‖ ≤ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm h))
  exact (integrable_norm_holMinorsPi_mul_pow h_rank ho hu_dom hu_gap).mono'
    (isHolOfWeight_holMinorsPi ho hu_dom).continuous.aestronglyMeasurable (.of_forall hbound)

end New.Data

end Isolation
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ProductsSpan
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products span

For admissible data D (`New.Data`) and 1 ≤ j ≤ m, let 𝖥_i = `New.Data.choiceFn j i` be the functions
on the unitary group of W_j = `New.Data.spaceW j`, one for each choice i, and let θ° be the theta
kernel of (W_j, V°). A good form (`New.Data.goodForms`) is a form of principal level at the chosen
places in the image of the idempotent `New.Data.e₀`. We show that a good form y on W_j with
∫ y(g) 𝖥_i(g) θ°(g, ·) dg = 0 for all i is zero.

We write λ₁(g) for the first minimum `New.Space.firstMinimum` of the lattice at g, cut off at 1, |h|
for the largest operator norm `New.Rows.maxOpNorm` of a real point h, and m_u for the basic
holomorphic function `New.holMinorsPi` of a weight u, a quotient of products of minors. A peak
(`New.Rows.IsPeak`) of a bounded function is a point where its modulus exceeds half of the supremum.
Suppose y ≠ 0. The peaks of y are not deep in a cusp, and the proof has four steps.

1. The integral 𝖥^g of the carrier times a kernel on (S, W̃) times m_u₁ over the real group of S is
   a combination of the 𝖥_i (`New.Data.exists_sum_choiceFn_eq_integral`).
2. For every combination 𝖥 of the 𝖥_i, the integral of y 𝖥 m_u° over the real group at any point is
   zero (`New.Data.integral_mul_sum_choiceFn_eq_zero`).
3. At every peak g, 𝖥^g(g h) is close to 𝖥⁰(h), for one bounded function 𝖥⁰ with 𝖥⁰(1) ≠ 0
   (`New.Data.exists_choiceFn_approx`).
4. The mean over a circle of peaks makes 𝖥⁰(1) too small
   (`New.Data.norm_apply_one_le_of_forall_isPeak`).

Steps 1 and 3 do not involve y and come first in this file.

## Main definitions and results

* `New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le` (sparse sums): for V, V' of ranks at
  most t and Q homogeneous of degree at most b^(3/2), if λ₁(g) λ₁(g') ≥ b^(−13), then for some datum
  Ψ the theta kernel `New.modKernel` at (g h, g' h') is close to the coefficient c_Q(h, h').
* `New.Data.exists_isPeak_carrierForm`: the carrier `New.Rows.carrierForm` has a peak g₁, and
  λ₁(g₁) ≥ (5 b √b)^(−1/2).
* `New.Data.exists_choiceFn_approx`: there is a bounded F₀ with F₀(1) ≠ 0 such that, when λ₁(g) ≥ (5
  b²⁴)^(−1/2), some combination F of the 𝖥_i satisfies |F(g h) − F₀(h)| ≤ 2 b^(−19 n_*) |F₀(1)|
  |h|^(6 n_*).
* `New.Data.thetaKernelPairing`: the pairing of a form on V°, given by its values at the classes,
  with the kernel θ°.
* `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing`: products span.

Notions from other files:
* `New.Data.b`: The large scale b of the data, the weight at the b-places, as a real number.
* `New.Data.nStar`: The number n_* = 2ft³, where f is the number of infinite places of E and t = 5r.
* `New.Data.SecondFactorIndex`: The index set of V°: the r indices of W_j and t − 9m − 1 − r further
  ones.
* `New.Data.CarrierIndex`: The index set of the space S of signature (2m, m).
* `New.Data.conjHolomorphicWeight`, `New.Data.kernelWeight`: The weights u of the conjugate of y and
  u° of θ° on W_j. The 𝖥_i have the weight u − u°.

## Relation to the literature

For a finite family of choices with small integral data, a good form on U(W_j) orthogonal to all
products of the twist-free theta forms with theta kernels of the complementary block is zero. This
makes the map Θ° on good forms injective. It is a basis problem, the spanning of a space of forms by
theta series (Eichler, The basis problem for modular forms and the traces of the Hecke operators,
1973; Waldspurger, Engendrement par des séries thêta de certains espaces de formes modulaires,
1978/79; Böcherer, Siegel modular forms and theta series, 1989). It is known that stable-range theta
kernels reach all forms, that maxima of forms avoid the cusps, and that products span for GL(2).
Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients,
1992; Poor–Yuen, Linear dependence among Siegel modular forms, 2000; Khuri-Makdisi, Moduli
interpretation of Eisenstein series, 2012.
-/

namespace New.Data

/-!
## Approximation by combinations of the 𝖥_i away from the cusps

Here S is the space of signature (2m, m), W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3m−j) is `New.Data.paddedSpace`,
W♭ = E^(6m+1), and P = `New.Data.paddedMinorProd j` is the fixed polynomial on (S, W̃).
-/

section NaturalFormNear

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Prod _root_.Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-- Let `1 ≤ j ≤ m`, let `W_j` be the diagonal hermitian space of rank `r` with signs `D.signsW j`,
and pad it with `j` signs `-1` and `3 m - j` signs `1` to the space `W̃` with signs `padSigns j`.
The polynomial `paddedMinorProd j` is a product of minors whose rows are indices of `W̃`: one minor
has the `m` rows `negIndex j a`, and for each column height `h` one has the `2 m` rows
`posRowIndex j h a`, which start at the basis vector of number `h` of `W_j`. Each of these families
of rows is injective; the rows `negIndex j a` have sign `-1` and the rows `posRowIndex j h a` have
sign `1`. -/
theorem negIndex_posRowIndex_injective_and_padSigns :
    ((negIndex j).Injective ∧ ∀ h : ℕ, (posRowIndex j h).Injective) ∧
    (∀ a : Fin D.m, padSigns j (negIndex j a) = -1) ∧
    ∀ (h : ℕ) (a : Fin (2 * D.m)), padSigns j (posRowIndex j h a) = 1 := by
  -- Each value of these maps is either the index `D.rowIndexOfNumber i` of number `i` in `W_j` or
  -- a padding index, so the claims become inequalities between natural numbers.
  unfold Function.Injective negIndex posRowIndex
  refine ⟨⟨fun a b ↦ ?_, fun h a b ↦ ?_⟩, fun a ↦ ?_, fun h a ↦ ?_⟩
  all_goals split_ifs
  all_goals simp [signsW, rowIndexOfNumber] <;> grind

/-- Give a variable of `paddedMinorProd j` the sign `padSigns j` of its row times the sign `1 ⊕ᵥ -1`
of its column in `D.CarrierIndex`. Each of its variables has row and column of the same sign, so
`paddedMinorProd j` is a polynomial in the variables of sign `1`. -/
lemma paddedMinorProd_mem_supported :
    paddedMinorProd j ∈ supported ℂ
      {p | realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j)) p = 1} := by
  simp (maxDischargeDepth := 9) [paddedMinorProd, variableMinor, det_apply', prod_mem, mul_mem,
    pow_mem,
    sum_mem, negIndex_posRowIndex_injective_and_padSigns j, pairSign]

/-- Extending a point of the group of `W_j` by the identity on the padding does not increase its
norm. -/
lemma maxOpNorm_sum_one_le (y : GInf D.E (D.signsW j)) :
    maxOpNorm (G.sum ((y, 1), (1 : New.G D.E (-1 ⊕ᵥ 1 : PadIndex j → ℤˣ)))).1 ≤ maxOpNorm y := by
  simp [G.sum, U.sum, pi_norm_le_iff_of_nonempty, one_le_maxOpNorm,
    norm_le_pi_norm (fun w ↦ (y w).1.1)]

/-- Let `S` be the space of signature `(2 m, m)`, with index set `D.CarrierIndex` and signs
`1 ⊕ᵥ -1`, and let `W̃` be the space `W_j` (`1 ≤ j ≤ m`) padded to the signs `padSigns j`. Let
`P = paddedMinorProd j` be the fixed product of minors in the variables of `(S, W̃)`. For characters
of any weights `γ`, `e`, the matrix coefficient `polyMatrixCoeff` of the real Weil representation at
the Fock vector of `P` does not vanish at the identity, and it is bounded on the product of the real
unitary groups of `S` and `W̃`. -/
lemma polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded (γ e : D.Φ → ℤ) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) 1 1 ≠ 0 ∧
    ∃ B : ℝ, ∀ (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) (h' : GInf D.E (padSigns j)),
      ‖polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) h h'‖ ≤ B := by
  -- The Fock representation is unitary: `l` carries `fockInner` to an inner product and the action
  -- to isometries.
  let ε := realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j))
  let v := polyVector ε (paddedMinorProd j)
  obtain ⟨_, _, _, l, h_inner, h_unitary⟩ :=
    (isUnitaryRep_detTwist (ε := ε) (f := .id _) (γ := 0) (one_mul _).ge).exists_innerProductSpace
  refine ⟨?_, ‖l v‖ * ‖l v‖, fun h h' ↦ ?_⟩
  · -- Each minor in `paddedMinorProd` has distinct rows and distinct columns.
    simp [polyMatrixCoeff, ε, ← h_inner, paddedMinorProd, prod_eq_zero_iff,
      negIndex_posRowIndex_injective_and_padSigns j,
      inl_injective, inr_injective, mk_one_one]
  · -- Up to factors of modulus one this is an inner product; apply Cauchy–Schwarz.
    have h_phase : ‖polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) h h'‖ =
        ‖inner ℂ (l v) (l (realWeil (pairHomInf (h, h')) v))‖ := by
      simp [polyMatrixCoeff, realPairWeil, v, ε, ← h_inner]
    have h_iso : ‖l (realWeil (pairHomInf (h, h')) v)‖ = ‖l v‖ := by
      simpa [ε] using h_unitary (pairHomInf (h, h')) v
    grw [h_phase, norm_inner_le_norm, h_iso]

/-- The product of minors `paddedMinorProd j` is homogeneous of degree at most `b ^ (3 / 2)`, where
`b = D.b` is the large scale of the data. Its variables are indexed by an infinite place, a basis
vector of `W_j` (`D.RowIndex`) or of its padding (`PadIndex j`), and a basis vector of the space of
signature `(2 m, m)` (`D.CarrierIndex`). -/
lemma exists_eval_smul_paddedMinorProd : ∃ d : ℕ, d ≤ D.b * √D.b ∧
    ∀ (r : ℝ) (y : D.Φ × (D.RowIndex ⊕ PadIndex j) × D.CarrierIndex → ℂ),
      (paddedMinorProd j).eval (r • y) = r ^ d * (paddedMinorProd j).eval y := by
  let deg (w : D.Φ) : ℕ := ∑ h : Fin (D.posRank j),
    2 * D.m * (untwistedDescentPair j).colsPlus w h +
    D.m * (card (DetIndex j w) + card (FirstFactorIndex j) + D.m)
  have h_deg (w : D.Φ) : (deg w : ℝ) ≤ 2 * D.m * (5 * D.b) := by
    have h_cols : ∑ h : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w h ≤
        card (DetIndex j w) := by simp
    grw [← two_mul_card_detIndex_add_le j w]
    norm_cast
    simp only [deg, ← mul_sum]
    grw [h_cols]
    lia
  refine ⟨∑ w, deg w, ?_, fun r y ↦ ?_⟩
  · grw [Nat.cast_sum, sum_le_card_nsmul _ _ _ fun w _ ↦ h_deg w]
    simpa using D.le_of_hasLogBound
  · have h_minor {p : Type} [Fintype p] [DecidableEq p] (τ : D.Φ)
        (row : p → D.RowIndex ⊕ PadIndex j) (col : p → D.CarrierIndex) :
        (variableMinor τ row col).eval (r • y) =
          r ^ card p * (variableMinor τ row col).eval y := by
      simp [variableMinor, det_apply', mul_sum, prod_mul_distrib, mul_left_comm]
    simp only [paddedMinorProd, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun w _ ↦ ?_
    simp only [deg, map_mul, map_pow, map_prod, h_minor, Fintype.card_fin, mul_pow,
      prod_mul_distrib, pow_add, ← pow_mul, prod_pow_eq_pow_sum]
    ring

/-- Let `S` be the space of signature `(2 m, m)`, with signs `1 ⊕ᵥ -1`, and let `W̃` be the padded
space of rank `r + 3 m` with signs `padSigns j`. Let `c_P` be the matrix coefficient
`polyMatrixCoeff` of the Fock vector of the product of minors `P = paddedMinorProd j` on `(S, W̃)`;
the weight `γ` of the first character is arbitrary, and that of the second is `m - μ₁⁺`, where
`μ₁⁺ = #(DetIndex j w)` is the number of columns of the partition `μ⁺` of the `j`-th lift at the
place `w`. Then for every real point `h` of the group of `S`,
`c_P(h, 1) = c_P(1, 1) m₂(h) conj(m₃(h))`. Here `m₂`, `m₃` are the quotients of minors `holMinorsPi`
of the weights `holomorphicWeight j = (Δ'; μ₁⁺ + r + 2 m)` and
`antiholomorphicWeight j = (0; μ₁⁺ + r + 11 m + 1)`, with `Δ' = D.reducedHalfGap` and with the
entries at the signs `+1`, `-1` before and after the semicolon. -/
lemma polyMatrixCoeff_paddedMinorProd (γ : D.Φ → ℤ) (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      h 1 =
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      1 1 * holMinorsPi (1 ⊕ᵥ -1) (holomorphicWeight j) h *
        starRingEnd ℂ (holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h) := by
  obtain ⟨-, h_neg_rows, h_pos_rows⟩ := negIndex_posRowIndex_injective_and_padSigns j
  have h_neg : Exchange.negCount (padSigns j) = D.m := by simp [negCount_signsW, j.2.2]
  let ν (w : D.Φ) : ℕ := ∑ k : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w k
  let κ (w : D.Φ) : ℕ := card (DetIndex j w) + card (FirstFactorIndex j) + D.m
  -- Each minor in `paddedMinorProd` uses all columns of one sign, so a substitution multiplies it
  -- by a principal minor.
  have h_scale (u : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
      linSubst (complexLinearPart (pairHomInf (s' := padSigns j) (u⁻¹, 1))) (paddedMinorProd j) =
        (∏ w, principalMinor (u w).1.1 (fun k ↦ (1 ⊕ᵥ -1 : _ → ℤˣ) k = 1) ^ ν w *
          principalMinor (u w).1.1 (fun k ↦ (1 ⊕ᵥ -1 : _ → ℤˣ) k = -1) ^ κ w) • paddedMinorProd
            j := by
    simp [ν, κ, paddedMinorProd, prod_pow_eq_pow_sum, -card_sum,
      linSubst_variableMinor (h_pos_rows _) inl_injective,
      linSubst_variableMinor h_neg_rows inr_injective, smul_pow, prod_smul, smul_smul]
  -- Entry by entry, `holomorphicWeight j` is the weight `(-ν; rank W̃ - m) + μ₁⁺` and
  -- `antiholomorphicWeight j` is the weight `(0; κ + m)`.
  have holomorphicWeight_eq : holomorphicWeight j = fun (w : D.Φ) (i : D.CarrierIndex) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (-ν w + (D.m - (D.m - card (DetIndex j w))) : ℤ)
      else (card (D.RowIndex ⊕ PadIndex j) - D.m : ℕ) + (D.m - (D.m - card (DetIndex j w))) := by
    ext w (_ | _)
    · simp [ν, holomorphicWeight]
    · simp [holomorphicWeight, ↓card_rowIndex]
      grind
  have antiholomorphicWeight_eq : antiholomorphicWeight j = fun (w : D.Φ) (i : D.CarrierIndex) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (0 : ℤ) else κ w + D.m := by
    ext w (_ | _)
    · simp [antiholomorphicWeight]
    · simp [κ, antiholomorphicWeight]
      ring
  rw [holomorphicWeight_eq, antiholomorphicWeight_eq,
    polyMatrixCoeff_eq_holMinorsPi_mul_conj (1 ⊕ᵥ -1) (padSigns j) (paddedMinorProd j)
      (paddedMinorProd_mem_supported j) γ _ h_scale h, h_neg]

/-- Let `S` be the space of signature `(2 m, m)`, with index set `D.CarrierIndex` and signs
`1 ⊕ᵥ -1`. The weights `u₁ = flatKernelWeight D` and `u₃ = antiholomorphicWeight j` are integer
vectors on the indices of `S`, one for each infinite place. For every order `o` on the indices they
are `K`-dominant and have gap `300 n_*`, and `u₃` has entries of modulus at most `5 b`. Here
`b = D.b` is the large scale of the data and `n_* = nStar D = 2 f t ^ 3`, with `f` the number of
infinite places and `t = 5 r`. -/
lemma flatKernelWeight_antiholomorphicWeight_bounds (o : D.CarrierIndex → ℤ) :
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (flatKernelWeight D w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (flatKernelWeight D w) (300 * nStar D)) ∧
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (antiholomorphicWeight j w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (antiholomorphicWeight j w) (300 * nStar D)) ∧
    ∀ (w : D.Φ) (i : D.CarrierIndex), |(antiholomorphicWeight j w i : ℝ)| ≤ 5 * D.b := by
  have h_gap : 300 * nStar D + D.t ≤ D.halfGap := D.mul_nStar_add_t_le_halfGap
  refine ⟨by simp [flatKernelWeight, IsKDominant], ?_,
    by simp [antiholomorphicWeight, IsKDominant], ?_, fun w i ↦ ?_⟩
  · simp [flatKernelWeight, reducedHalfGap, HasHolGap]
    lia
  · simp [antiholomorphicWeight, -Nat.cast_sum, HasHolGap]
    grind [reducedHalfGap]
  · have h_le : D.m ≤ card (FirstFactorIndex j) := by grind [card_firstFactorIndex j]
    grw [← two_mul_card_detIndex_add_le j w]
    norm_cast
    cases i <;> simp [antiholomorphicWeight, -card_sum] <;> grind

/-- The character `carrierChar j` of the kernels on `(S, W̃)` and `(S, W̃ ⊕ W♭)` has weight
`m - μ₁⁺`, with `μ₁⁺ = #(DetIndex j w)` at the place `w`, and trivial tame part. -/
lemma carrierChar_hasWeight_sub_card :
    (carrierChar j).HasWeight (fun w : D.Φ ↦ D.m - card (DetIndex j w)) 1 := by
  have h_weight (w : D.Φ) :
      (D.m : ℤ) - card (DetIndex j w) = (D.m + firstFactorCharExp j : ℕ) - D.liftWeight j w := by
    grind [card_detIndex_add_firstFactorCharExp j w]
  simpa only [h_weight] using carrierChar_hasWeight j

/-- For `g` in the group of `W_j = D.spaceW j`, the first minimum (cut off at `1`) of `W_j` moved by
`g` is at most that of the padded space `W̃ = paddedSpace j` moved by `G.sum (g, 1)`. So extending
`g` by `1` to `W̃` does not lower the first minimum. -/
lemma firstMinimum_le_paddedSpace (g : New.G D.E (D.signsW j)) :
    ((D.spaceW j).move g).firstMinimum ≤ ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by
  have h_pad : 1 ≤ (((stdSpace D.E (Fin j)).neg.sum
      (stdSpace D.E (Fin (2 * D.m + (D.m - j))))).move 1).firstMinimum := by
    rw [← G.sum.map_one]
    -- Both summands are definite, so both have first minimum at least `1`.
    exact (le_inf (Space.one_le_firstMinimum fun _ _ ↦ rfl)
      (Space.one_le_firstMinimum fun _ _ ↦ rfl)).trans inf_le_firstMinimum_sum
  grw [← inf_le_firstMinimum_sum, ← h_pad, inf_of_le_left Space.firstMinimum_le_one]

variable (D) in
/-- The identity `b ^ (-20 n_*) b ^ n_* = b ^ (-19 n_*)` for `n_* = nStar D`. -/
lemma inv_pow_twenty_mul_pow_nStar :
    (D.b ^ (20 * nStar D))⁻¹ * D.b ^ nStar D = (D.b ^ (19 * nStar D))⁻¹ := by
  field_simp
  ring

/-- Let `S = signedSpace D.E (1 ⊕ᵥ -1)`. Suppose the first minimum of `S` moved by `g₁` is at least
`(5 b √b) ^ (-1 / 2)`. Suppose that of `D.spaceW j` moved by `g` is at least
`(5 b ^ 24) ^ (-1 / 2)`. Then the first minimum of `S` moved by `g₁`, times that of `paddedSpace j`
moved by `G.sum (g, 1)`, is at least `b ^ (-13)`. Here `b = D.b` is the large scale of the data. -/
lemma inv_pow_le_firstMinimum_mul {g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)}
    {g : New.G D.E (D.signsW j)}
    (h_g₁ : (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum)
    (h_g : (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum) :
    (D.b ^ 13)⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum *
      ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by
  have h_pos : 0 < ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := Space.firstMinimum_pos
  grw [← firstMinimum_le_paddedSpace, ← h_g, ← h_g₁]
  exact D.le_of_hasLogBound

/-- Let `S` be the space with index set `D.CarrierIndex` of `3 m` elements, and let `W̃` be the
padded space `W_j ⊕ (E^j)⁻ ⊕ E^(3 m - j)`: `j` signs `-1`, then `3 m - j` signs `1`. Both have rank
at most `t = 5 r`. The index set of `W̃` is `D.RowIndex ⊕ PadIndex j`: the `r` indices of `W_j` and
the `3 m` indices of the padding. -/
lemma card_carrierIndex_le_and_card_sum_padIndex_le :
    card D.CarrierIndex ≤ D.t ∧ card (D.RowIndex ⊕ PadIndex j) ≤ D.t := by
  simp [↓card_rowIndex]
  grind

/-- Let `f` be holomorphic of weight `(0; 3 m)` on the real group of the space `S` of signature
`(2 m, m)`, for an order `o` with the signs `+1` first. Let `1 ≤ j ≤ m` and let `W̃` be the padded
space of rank `r + 3 m` with signs `padSigns j`. Let `c_P` be the matrix coefficient
`polyMatrixCoeff` of the Fock vector of the product of minors `P = paddedMinorProd j` on `(S, W̃)`;
the weight `γ` of the first character is arbitrary, and that of the second is `m - μ₁⁺`, with
`μ₁⁺ = #(DetIndex j w)` the number of columns of the partition `μ⁺` of the `j`-th lift at the place
`w`. Let `m₁`, `m₃` be the quotients of minors `holMinorsPi` of the weights
`u₁ = flatKernelWeight D`, that of the kernels on `S` and `E^(6 m + 1)`, and
`u₃ = antiholomorphicWeight j`, that of the antiholomorphic factor of `c_P(·, 1)`. If
`f c_P(·, 1) m₁` is integrable, its integral is `f(1) c_P(1, 1)` times the integral of
`|m₃| ^ 2`. -/
lemma integral_mul_polyMatrixCoeff_paddedMinorProd {o : D.CarrierIndex → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    {f : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) → ℂ}
    (hf : IsHolOfWeight (1 ⊕ᵥ -1) o (fun _ : D.Φ ↦ (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ)) f)
    (γ : D.Φ → ℤ)
    (h_int : MeasureTheory.Integrable fun h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) ↦ f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h) :
    ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h =
    (∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h‖ ^ 2 : ℝ) * (f 1 *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) 1 1) := by
  -- The holomorphic factor of `c_P(·, 1)` times `f m₁` is holomorphic of the weight of `m₃`.
  set m₁ := holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)
  let m₂ := holMinorsPi (1 ⊕ᵥ -1) (holomorphicWeight j)
  let m₃ := holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j)
  set cP := polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w ↦ D.m - card (DetIndex j w))
    (paddedMinorProd j)
  obtain ⟨h_dom₁, -, h_dom₃, -⟩ := flatKernelWeight_antiholomorphicWeight_bounds j o
  have h_dom₂ (w : D.Φ) : IsKDominant (1 ⊕ᵥ -1) o (holomorphicWeight j w) := by
    simp [holomorphicWeight, IsKDominant]
  have h_weight : antiholomorphicWeight j =
      (fun _ ↦ (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ)) + flatKernelWeight D +
        holomorphicWeight j := by
    ext w (_ | _) <;> simp [antiholomorphicWeight, flatKernelWeight, holomorphicWeight, -card_sum]
    grind [card_firstFactorIndex j]
  have h_const : IsHolOfWeight (1 ⊕ᵥ -1) o (holomorphicWeight j) fun h ↦ cP 1 1 * m₂ h := by
    simpa using IsHolOfWeight.sum (T := {()}) (fun _ : Unit ↦ cP 1 1)
      fun _ ↦ isHolOfWeight_holMinorsPi ho h_dom₂
  have h_hol : IsHolOfWeight (1 ⊕ᵥ -1) o (antiholomorphicWeight j)
      fun h ↦ f h * m₁ h * (cP 1 1 * m₂ h) := by
    rw [h_weight]
    exact (hf.mul ho.1 (isHolOfWeight_holMinorsPi ho h_dom₁)).mul ho.1 h_const
  have h_integrand (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
      f h * cP h 1 * m₁ h = f h * m₁ h * (cP 1 1 * m₂ h) * starRingEnd ℂ (m₃ h) := by
    simp only [cP, polyMatrixCoeff_paddedMinorProd j γ h]
    ring
  simp only [h_integrand] at h_int ⊢
  simpa [m₁, m₂, m₃] using h_hol.integral_mul_conj_holMinorsPi ho h_dom₃ h_int

/-- There is a bounded function `F₀` on the real group of `W_j` with `F₀ 1 ≠ 0` such that, at every
adelic `g` off the cusps, in the sense that the lattice of `W_j` moved by `g` has first minimum at
least `(5 b ^ 24) ^ (-1 / 2)`, some combination `F` of the `choiceFn j i` has `|F (g h) - F₀ h| ≤ 2
b ^ (-19 n_*) |F₀ 1| |h| ^ (6 n_*)` for all real `h`. Here `|h| = maxOpNorm h`, `b = D.b` is the
large scale of the data, and `n_* = nStar D = 2 f t ^ 3`, with `f` the number of infinite places and
`t = 5 r`. -/
theorem exists_choiceFn_approx_oai : ∃ (F₀ : GInf D.E (D.signsW j) → ℂ) (C : ℝ),
    F₀ 1 ≠ 0 ∧
    (∀ h : GInf D.E (D.signsW j), ‖F₀ h‖ ≤ C) ∧
    ∀ g : New.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum →
      ∃ c : ChoiceIndex j → ℂ, ∀ h : GInf D.E (D.signsW j),
        ‖∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1)) - F₀ h‖ ≤
          2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * nStar D) := by
  -- With a peak `g₁` of `φ°` put `F₀ h = ∫ φ°(g₁ h') c_P(h', h) m_u₁(h') dh'`. Its value at `1` is
  -- `c_P(1, 1) φ°(g₁) J` with `J = ∫ |m_u₃|²`. Away from the cusps a theta kernel is close to `c_P`
  -- (`exists_datum_norm_modKernel_sub_polyMatrixCoeff_le`), and the same integral with the kernel
  -- in place of `c_P` is a combination of the `choiceFn j i`. The bound `h_bound` for the integral
  -- of the difference has the same factors `|φ°(g₁)|` and `J`, so it is small against `|F₀ 1|`.
  let φ := carrierForm D.E D.m
  let S := signedSpace D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)
  obtain ⟨φ_level, o, ho, φ_hol⟩ : (∀ N, φ ∈ rapidOfLevel S N) ∧
      ∃ o, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧ IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * D.m) φ :=
    carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even (isTameFor_twistedChiMPow (c := 2) j 1)
  obtain ⟨g₁, g₁_peak, g₁_min⟩ :
      ∃ g₁, IsPeak φ g₁ ∧ (√(5 * D.b * √D.b))⁻¹ ≤ (S.move g₁).firstMinimum :=
    exists_isPeak_carrierForm D ho φ_level φ_hol
  let cP := polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) (fun _ ↦ D.m) (fun w ↦ D.m - card (DetIndex j w))
    (paddedMinorProd j)
  obtain ⟨cP_ne, B, cP_le⟩ : cP 1 1 ≠ 0 ∧ ∃ B : ℝ, ∀ h h', ‖cP h h'‖ ≤ B :=
    polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded j _ _
  let m₁ := holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)
  let J : ℝ := ∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h‖ ^ 2
  let ι (h : GInf D.E (D.signsW j)) : GInf D.E (padSigns j) := (G.sum ((h, 1), 1)).1
  let F₀ (h : GInf D.E (D.signsW j)) : ℂ := ∫ h', φ (g₁ * (h', 1)) * cP h' (ι h) * m₁ h'
  -- The weights `u₁`, `u₃` satisfy the hypotheses of `integrable_mul_holMinorsPi`.
  obtain ⟨h_rank, h_rank'⟩ := card_carrierIndex_le_and_card_sum_padIndex_le j
  obtain ⟨u₁_dom, u₁_gap, u₃_dom, u₃_gap, u₃_le⟩ :=
    flatKernelWeight_antiholomorphicWeight_bounds j o
  have J_pos : 0 < J := integral_norm_holMinorsPi_sq_pos h_rank ho u₃_dom u₃_gap
  have h_bound {A : GInf D.E (1 ⊕ᵥ -1) → ℂ} {c : ℝ} (hA : Continuous A)
      (hA_le : ∀ h', ‖A h'‖ ≤ c * maxOpNorm h' ^ (6 * nStar D)) :
      MeasureTheory.Integrable (fun h' ↦ φ (g₁ * (h', 1)) * A h' * m₁ h') ∧
      ‖∫ h', φ (g₁ * (h', 1)) * A h' * m₁ h'‖ ≤ 2 * ‖φ g₁‖ * c * D.b ^ nStar D * J := by
    have prod_le (h' : GInf D.E (1 ⊕ᵥ -1)) :
        ‖φ (g₁ * (h', 1)) * A h'‖ ≤ 2 * ‖φ g₁‖ * c * maxOpNorm h' ^ (6 * nStar D) := by
      grw [norm_mul, g₁_peak.norm_le, hA_le, ← mul_assoc]
    exact integrable_mul_holMinorsPi h_rank ho u₃_dom u₁_dom u₃_gap u₁_gap u₃_le
      ((φ_hol g₁).continuous.fun_mul hA) prod_le
  have F₀_bound (h : GInf D.E (padSigns j)) :
      MeasureTheory.Integrable (fun h' ↦ φ (g₁ * (h', 1)) * cP h' h * m₁ h') ∧
      ‖∫ h', φ (g₁ * (h', 1)) * cP h' h * m₁ h'‖ ≤ 2 * ‖φ g₁‖ * B * D.b ^ nStar D * J :=
    h_bound (by fun_prop [polyMatrixCoeff]) fun h' ↦ (cP_le h' h).trans
      (le_mul_of_one_le_right ((norm_nonneg _).trans (cP_le 1 1))
        (one_le_pow₀ (one_le_maxOpNorm h')))
  have F₀_one : F₀ 1 = J * (φ g₁ * cP 1 1) := by
    simpa [F₀, ι, J, cP, m₁, φ, mk_one_one] using
      integral_mul_polyMatrixCoeff_paddedMinorProd j ho (φ_hol g₁) (fun _ ↦ D.m) (F₀_bound 1).1
  refine ⟨F₀, 2 * ‖φ g₁‖ * B * D.b ^ nStar D * J,
    by simp [F₀_one, J_pos.ne', g₁_peak.ne_zero, cP_ne, φ], fun h ↦ (F₀_bound (ι h)).2,
    fun g hg ↦ ?_⟩
  -- Away from the cusps the kernel `θ Ψ` of some datum `Ψ` is close to `c_P`.
  let θ (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing →
    ℂ) :=
    modKernel S (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j) (D.untwistedModulus 2) Ψ
      (paddedMinorProd j)
  obtain ⟨d, hd, h_homog⟩ := exists_eval_smul_paddedMinorProd j
  obtain ⟨Ψ, θ_near⟩ : ∃ Ψ, ∀ h' h, ‖θ Ψ (g₁ * (h', 1)) (G.sum (g, 1) * (h, 1)) - cP h' h‖ ≤
      (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h' * maxOpNorm h) ^ (6 * nStar D) * ‖cP 1 1‖ :=
    exists_datum_norm_modKernel_sub_polyMatrixCoeff_le S (paddedSpace j) h_rank h_rank'
      (hasWeight_upsilonU1_pow D.m) (carrierChar_hasWeight_sub_card j) h_homog hd
      (inv_pow_le_firstMinimum_mul j g₁_min hg)
  obtain ⟨c, sum_eq⟩ : ∃ c : ChoiceIndex j → ℂ, ∀ x, ∑ i, c i * choiceFn j i x =
      ∫ h', φ (g₁ * (h', 1)) * θ Ψ (g₁ * (h', 1)) (G.sum (x, 1)) * m₁ h' :=
    exists_sum_choiceFn_eq_integral j ho φ_level
      (integrable_holMinorsPi h_rank ho u₁_dom u₁_gap) g₁ Ψ
  refine ⟨c, fun h ↦ ?_⟩
  -- The difference is the integral of `φ° (θ Ψ - c_P) m_u₁`, to which `h_bound` applies.
  let A (h' : GInf D.E (1 ⊕ᵥ -1)) : ℂ :=
    θ Ψ (g₁ * (h', 1)) (G.sum (g, 1) * (ι h, 1)) - cP h' (ι h)
  let ε : ℝ := (D.b ^ (20 * nStar D))⁻¹ * maxOpNorm (ι h) ^ (6 * nStar D) * ‖cP 1 1‖
  have A_le (h' : GInf D.E (1 ⊕ᵥ -1)) : ‖A h'‖ ≤ ε * maxOpNorm h' ^ (6 * nStar D) :=
    (θ_near h' (ι h)).trans_eq (by ring)
  obtain ⟨diff_int, diff_le⟩ := h_bound (by fun_prop [polyMatrixCoeff, modKernel]) A_le
  have h_diff : ∑ i, c i * choiceFn j i (g * (h, 1)) - F₀ h =
      ∫ h', φ (g₁ * (h', 1)) * A h' * m₁ h' := by
    have h_point : G.sum (g * (h, 1), 1) = G.sum (g, 1) * (ι h, 1) := by
      simp [ι, G.sum, Pi.mul_def, ← map_mul]
    rw [sum_eq, h_point, sub_eq_iff_eq_add,
      ← MeasureTheory.integral_add diff_int (F₀_bound (ι h)).1]
    simp [A, ← add_mul, ← mul_add]
  have norm_one : ‖F₀ 1‖ = J * (‖φ g₁‖ * ‖cP 1 1‖) := by simp [F₀_one, abs_of_pos J_pos]
  calc ‖∑ i, c i * choiceFn j i (g * (h, 1)) - F₀ h‖
    _ ≤ 2 * ‖φ g₁‖ * ε * D.b ^ nStar D * J := by rwa [h_diff]
    _ ≤ 2 * ‖φ g₁‖ * ((D.b ^ (20 * nStar D))⁻¹ * maxOpNorm h ^ (6 * nStar D) * ‖cP 1 1‖) *
        D.b ^ nStar D * J := by
      unfold ε
      grw [maxOpNorm_sum_one_le j h]
    _ = 2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * nStar D) := by
      rw [norm_one, ← inv_pow_twenty_mul_pow_nStar D]
      ring

end NaturalFormNear

/-!
## The proof that products span

The good form is called `F`. By the reproducing formula `New.Rows.reproducing_formula_modKernel`,
the vanishing pairings give a vanishing integral over the real group.
-/

end New.Data
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.exists_choiceFn_approx_oai := @GRHReadable.New.Data.exists_choiceFn_approx_oai
