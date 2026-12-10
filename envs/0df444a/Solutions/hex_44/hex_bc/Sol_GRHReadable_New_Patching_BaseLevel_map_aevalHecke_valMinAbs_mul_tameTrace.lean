-- Prove2me | solution 1 for GRHReadable.New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:38.914675+00:00
-- url     : https://prove2.me/submissions/e6e5204c-a5b3-4e08-9d38-e9358af03fe4

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188
import Theorems.hex_00.hex_a7.Thm_GRHReadable_New_GaloisRep_Attached_local_global_of_eigencharacter_of_pos
import Theorems.hex_79.hex_d1.Thm_GRHReadable_New_exists_sorted_isIwahoriEigen_of_diagGL_smul

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Valuation _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-! ### The module of a finite idele -/

/-! ### The generalised index as the inverse of the module -/

/-- The generalised index `genIndex` of an element of `E_wˣ`, the inverse of the factor by which it
scales Haar measure on `E_w`, is the inverse of its absolute value. -/
lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ := by
  -- A uniformiser `x` generates the maximal ideal of the local integers, so its index is the order
  -- of the residue field.
  refine eq_norm_inv_of_uniformizer (genIndex.toMonoidHom.comp (coeHom _)) fun {x} hx ↦ ?_
  change genIndex x.val = w.q
  have hx_int : x.val ∈ LocInt w := show v x.val ≤ 1 by simp +decide [hx]
  have h_max : IsLocalRing.maximalIdeal (LocInt w) = Ideal.span {⟨x.val, hx_int⟩} :=
    is_generator (π := ⟨x.val, hx_int⟩) <| show v.IsUniformizer x.val by
      simp [IsUniformizer.iff, generator_eq_exp_neg_one_of_mem_range ⟨x.val, hx⟩, hx]
  calc genIndex x.val = Nat.card (LocInt w ⧸ Ideal.span {(⟨x.val, hx_int⟩ : LocInt w)}) :=
      genIndex_eq_card (Valued.isOpen_valuationSubring _) (isCompact_LocInt w) hx_int x.isUnit
    _ = Nat.card (LocInt w ⧸ IsLocalRing.maximalIdeal (LocInt w)) := by rw [h_max]
    _ = w.q := Nat.cast_inj.2 (card_ResField w)

/-! ### Linear maps and Haar measure -/

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

lemma permGL_mem_intGL : permGL σ ∈ intGL n O := ⟨permGL σ, by aesop⟩

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

omit [CompactSpace 𝒪[F]] in
/-- `New.exists_proIwahori_coe_eq_of_residue_unitriangular`, with the conditions below and on the
diagonal as one hypothesis `hM_tri`. -/
lemma exists_proIwahori_coe_eq (M : Matrix n n F) (hM_int : ∀ i j : n, v (M i j) ≤ 1)
    (hM_tri : (∀ i j : n, j < i → v (M i j) < 1) ∧ ∀ i : n, v (M i i - 1) < 1) :
    ∃ g ∈ proIwahori, g.val = M :=
  exists_proIwahori_coe_eq_of_residue_unitriangular M hM_int hM_tri.left hM_tri.right

section

omit [CompactSpace 𝒪[F]]

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
/-- An upper unitriangular matrix lies in `New.proIwahori` exactly when its entries above the
diagonal are integral. -/
lemma mem_proIwahori_iff_of_unitriangular (hg_tri : g ∈ unitriangular id F) :
    g ∈ proIwahori ↔ ∀ i j : n, i < j → v (g i j) ≤ 1 := by
  -- On and below the diagonal `g` agrees with the identity, so only the entries above it matter.
  have hg_one : ∀ a b : n, b ≤ a → g a b = (1 : Matrix n n F) a b := hg_tri
  rw [mem_proIwahori]
  refine ⟨fun ⟨hg_int, _⟩ i j _ ↦ hg_int i j,
    fun h_above ↦ ⟨fun i j ↦ ?_, fun i j h_lt ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases lt_trichotomy i j with h_lt | rfl | h_gt
    · exact h_above i j h_lt
    · simp [hg_one i i le_rfl]
    · simp [hg_one i j h_gt.le, h_gt.ne']
  · simp [hg_one i j h_lt.le, h_lt.ne']
  · simp [hg_one i i le_rfl]

/-! ### Decompositions -/

/-! ### Conjugation by the torus and the operators `U_t` -/

end

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.LocalFormTypes
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local GL_N(E_w)-action on forms, parahoric types and labels at a split place

This file relates forms on a definite hermitian space `V` to the local theory of `GL_N(E_w)` at a
split place `w`. The action of `GL n (𝒪_w)` on a function on the finite adelic group is then
described through the finite group `GL n (k_w)`, in two ways: by parahoric types and by labels.

## Main definitions and results

* `New.Patching.localFormRep`: the local representation on forms. It is smooth, and the vectors
  fixed by the pro-`p` Iwahori subgroup `New.proIwahori` in the span of the translates of one form
  (`New.cyclicSpan`) are finite-dimensional; both are instances.
* `New.hasHeckePolyAt_iff_localFormRep`: the Hecke polynomial at `w` read in the local
  representation.
* `New.HasParahoricType`: `f` has a parahoric type: the parabolic subgroup with blocks `b` acts
  through characters of the determinant on all blocks but one, and on the remaining block through a
  character of the determinant times a function `F`.
* `New.HasProductLabel`: `f` has a label: the class function of `GL n (k_w)` built from a polynomial
  and characters does not kill `f` (`New.HasLabel`).
* `New.HasParahoricType.hasProductLabel`: a type gives a label.

Notions from other files:
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄; `New.offPartComap` is the open subgroup of G_f
  pulled back along the map replacing the components of an element of G_f at w and w̄ by 1.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.labelChar`: The multiplicative map sending `c` to the parabolic-induction product of the
  class functions attached to the monic irreducible factors of `c`, with multiplicity.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

namespace New

/-!
## The local representation on forms and its Hecke polynomials

`New.IsEigenform f P` says `f ≠ 0` and `New.HasHeckePolyAt f w hw (P w)` at almost all places of
prime norm; `New.levelSpace π K` is the space of `K`-fixed vectors.
-/

section LocalTranslates

open _root_.GRHReadable.Set _root_.Set _root_.Fintype _root_.Submodule _root_.Module _root_.Module.End _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Patching

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E} {w : FinPlace E} {hw : star w ≠ w}
  {x : localFormRep V κ hw}

variable (V κ) in
lemma Space.isUnitary_formTranslation : IsUnitary (V.formTranslation κ) (V.invariantForm κ) :=
  (V.exists_isUnitary_formTranslation κ).choose_spec

lemma isUnitary_localFormRep : IsUnitary (localFormRep V κ hw).ρ (V.invariantForm κ) := by
  obtain ⟨h_pos, h_inv⟩ := V.isUnitary_formTranslation κ
  exact ⟨h_pos, fun a ↦ h_inv (embedAtSplit hw a)⟩

/-- If a form x on V is an eigenform for the system P of Hecke polynomials, then so is every
non-zero y in the span of the translates of x under the local group GL_n(E_w) at a split
place w. -/
lemma IsEigenform.of_mem_cyclicSpan {y : localFormRep V κ hw} {P : FinPlace E → Polynomial ℂ}
    (hx_eig : IsEigenform x.val P) (hy : y ∈ cyclicSpan (localFormRep V κ hw).ρ x) (hy_ne : y ≠ 0) :
    IsEigenform y.val P := by
  -- At a place `u` other than `w` and its conjugate, translation by the local group at `w`
  -- commutes with the maximal compact subgroup and with the Hecke operators at `u`; so the
  -- translates of `x`, and with them their span, stay in the same eigenspaces.
  obtain ⟨-, hx_ev⟩ := hx_eig
  -- The exceptional places are `w` and its conjugate.
  have h_away :
      ∀ᶠ u : FinPlace E in Filter.cofinite, u ∈ (insert w (star {w}) : Set (FinPlace E))ᶜ :=
    ((toFinite {w}).star.insert w).compl_mem_cofinite
  refine ⟨by simpa using hy_ne, hx_ev.mp (h_away.mono ?_)⟩
  intro u hu hx_at hq
  obtain ⟨hsplit, hx_hecke⟩ := hx_at hq
  obtain ⟨h_fixed, t, hP, h_hecke⟩ := (hasHeckePolyAt_iff hsplit).mp hx_hecke
  rw [mem_span] at hy
  refine ⟨hsplit, (hasHeckePolyAt_iff hsplit).mpr
    ⟨hy (sphericalAt (V.formTranslation κ) u) ?_, t, hP, fun j ↦ ?_⟩⟩
  · -- an element `k` of the compact subgroup at `u` moves past the translation and fixes `x`
    rintro _ ⟨g, rfl⟩
    refine mem_levelSpace.mpr fun k ↦ ?_
    obtain ⟨-, hk_supp⟩ := k.prop
    have h_triv : embedAtSplit hw g ∈ Gf.trivialOn n {u} := by
      aesop (add simp atPlace_ofSplitPlace_of_ne)
    have h_comm : Commute k.val (embedAtSplit hw g) := commute_supportedOn_trivialOn hk_supp h_triv
    have h_swap :
        V.formTranslation κ k (V.formTranslation κ (embedAtSplit hw g) x) =
          V.formTranslation κ (embedAtSplit hw g) (V.formTranslation κ k x) := by
      rw [← mul_apply, ← map_mul, h_comm.eq, map_mul, mul_apply]
    simpa [mem_levelSpace.mp h_fixed k] using h_swap
  · -- the Hecke operators at `u` commute with the translations at `w`, so each translate of `x`
    -- is an eigenvector with eigenvalue `t j`
    have h_range : Set.range (fun g ↦ (localFormRep V κ hw).ρ g x) ⊆
        eigenspace (heckeSplit (V.formTranslation κ) hsplit j) (t j) := by
      simp_all [← heckeSplit_comm_of_trivialOn, range_subset_iff, atPlace_ofSplitPlace_of_ne]
    simpa using hy _ h_range

end LocalTranslates

/-! ## Parahoric types and labels at a split place -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quadratic relation and injectivity of U_t at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ`. This file shows that conjugation by a monomial matrix carries one parahoric
subgroup into another. With this it proves the quadratic relation for a simple transposition.
It shows that some operator `U_t` with `t` strictly dominant is injective on the vectors fixed by
`New.proIwahori`. For an exponent, it shows that the mean over `New.proIwahori` in the defining
identity can be dropped at diagonal matrices of units and at certain monomial translates.

## Main definitions and results

* `New.quadratic_relation`: the quadratic relation for a simple transposition.
* `New.exists_iwahoriHeckeHom_injective`: some operator `U_t` with `t` strictly dominant is
  injective on the vectors fixed by `New.proIwahori`. Here `U_t = New.iwahoriHeckeHom ρ t` sends
  such a vector `x` to the mean over `New.proIwahori` of `ρ(diag t) x`.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Monomial matrices and the quadratic relation

Conjugation by a monomial matrix carries one parahoric subgroup into another
(`New.conj_monomial_mem_blockParahoric`); with it the file proves the quadratic relation for a
simple transposition.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.IsLocalRing _root_.GRHReadable.Function _root_.Function _root_.Units

attribute [local instance low] Fintype.ofFinite

variable {F W : Type*} [Field F] [Valued F ℤᵐ⁰] [AddCommGroup W] [Module ℂ W]
  {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {x : ρ} {c : ℕ → ℕ} {d : ℕ → ℕ} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}

/-- If `c j < c i` forces `j < i`, as it does for monotone `c`, then the pro-`p` Iwahori subgroup
lies in the parahoric subgroup for the blocks of `c`. -/
lemma proIwahori_le_blockParahoric {c : ℕ → ℕ} (hc : ∀ i j : ℕ, c j < c i → j < i) :
    (proIwahori : Subgroup (GL (Fin N) F)) ≤ blockParahoric c := by
  intro g hg
  -- The condition for the level function `id` implies the one for `c`, by `hc`.
  obtain ⟨h_int, h_below⟩ :=
    mem_blockParahoric.mp (mem_proIwahori_iff_blockParahoric.mp hg).left
  exact mem_blockParahoric.mpr ⟨h_int, fun i j hij ↦ h_below i j (hc i j hij)⟩

/-! ### The quadratic relation -/

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/

section IwahoriInjective

open _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.OrderDual

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]
  {N : ℕ} {ϖ : Fˣ} (ρ : Rep ℂ (GL (Fin N) F)) [IsSmoothRep ρ.ρ] (hϖ : v ϖ.val = exp (-1))

variable [CompactSpace 𝒪[F]]

variable {ρ} {y z : ρ} {ξ : (Fin N → Fˣ) →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {t : Fin N → Fˣ}
  {K : Subgroup (GL (Fin N) F)} {c : ℕ → ℕ}

/-! ### Exponents -/

/-- An exponent `l` (with character `ξ`) does not change under the mean over `New.proIwahori`:
this is its defining identity at `t = 1`. -/
lemma IsExponent.apply_compactMean (hl : IsExponent ρ ξ l) :
    l (compactMean ρ.ρ proIwahori z) = l z := by simpa using hl (one_mem _) z

end New

end IwahoriInjective
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.HeckeDegrees
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Iwahori degrees, partial Hecke sums and Satake's formula

Let `F` be the completion at `w`, with ring of integers `𝒪`, uniformiser `ϖ` and residue field of
order `q`, and let `K0 = New.proIwahori` be the pro-`p` Iwahori subgroup of `GL_N(𝒪)`. An exponent
is a linear form that is an eigenform for the torus character
`New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file computes the Hecke operator of a
dominant double coset `K0 t K0` on `K0`-fixed vectors by counting its cosets. It defines partial
Hecke operators as sums over the `g` in `New.basicDoubleCoset` (`ϖ 𝒪^N ⊆ g 𝒪^N ⊆ 𝒪^N`,
colength `j`) whose lattice contains the first `r` basis vectors. A count of hyperplanes over the
residue field relates `r` and `r + 1` and gives Satake's formula for the eigenvalue on an exponent.
It also proves a duality of lattices for these operators.

## Main definitions and results

* `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`: the operator of a dominant double coset
  `K t K` (`K = proIwahori`) on `K`-fixed vectors, through the number `New.iwahoriDegree t` of its
  cosets.
* `New.partialCosets`, `New.partialHecke`: the lattices that contain the first `r` basis vectors,
  and the sum over them. It is the `j`-th Hecke operator for `r = 0`, and `0` for `r = N`, `0 < j`.
* `New.echelonRows`, `New.card_echelonRows_mem_residueKer`: the rows `(0, …, 0, 1, *, …, *)` over
  the residue field, and how many of them kill a lattice.
* `New.partialHecke_hyperplane_count`: a count of hyperplanes that relates `r` and `r + 1`.
* `New.IsExponent.apply_partialHecke`: Satake's formula for the eigenvalue on an exponent, by
  descent in `r`.

Notions from other files:
* `New.dominantTorus`: The diagonal t with `v (t i) ≤ v (t j)` for i ≤ j.
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

noncomputable section

section HeckeCounts

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.DoubleCoset _root_.GRHReadable.Ideal _root_.Ideal _root_.Pi _root_.Finset.Pi _root_.Fin _root_.Matrix.Fin _root_.Quotient _root_.Module.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Function.HasFiniteSupport

namespace New

variable {E V : Type*} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V]
  {N j : ℕ} {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ}
  {g k : GL (Fin N) (LocField w)} {m : ℕ} {x : V} (r : Fin N)

/-! ### Double cosets of the pro-`p` Iwahori subgroup -/

attribute [local simp] WithZero.exp_neg

/-- Multiplying on the left by an upper unitriangular `u` keeps the difference of the entries
`(i, l)` of two matrices whose columns `l` agree below row `i`. -/
lemma mul_apply_sub_mul_apply_of_unitriangular {u : GL (Fin N) (LocField w)}
    (hu : u ∈ unitriangular id (LocField w)) {A B : Matrix (Fin N) (Fin N) (LocField w)}
    {i l : Fin N} (h_below : ∀ a : Fin N, i < a → A a l = B a l) :
    (u.val * A) i l - (u.val * B) i l = A i l - B i l := by
  have h_entry (a : Fin N) (ha : a ≤ i) :
      u.val i a = (1 : Matrix (Fin N) (Fin N) (LocField w)) i a :=
    mem_agreeWithOneOn.mp hu i a ha
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, sum_eq_single i _ (by simp)]
  · simp [h_entry i le_rfl]
  · intro a _ ha
    obtain ha | ha := ha.lt_or_gt
    · simp [h_entry a ha.le, ha.ne']
    · simp [h_below a ha]

/-- Let `t` be a torus element and `x` be fixed by `K = proIwahori`. If the `r c * t`, for `c` in a
finite type `C` and `r c ∈ K`, represent each coset of `K t K / K` exactly once, then the operator
of the double coset `K t K` sends `x` to `#C` times the mean over `K` of `ρ t x`. -/
private lemma heckeFun_iwahoriDoubleCoset_eq_card_smul [IsSmoothRep ρ] {t : Fin N → (LocField w)ˣ}
    {C : Type*} [Fintype C] {r : C → GL (Fin N) (LocField w)} (hr_mem : ∀ c : C, r c ∈ proIwahori)
    (h_unique : ∀ k ∈ proIwahori, ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori)
    (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  set f : GL (Fin N) (LocField w) → ℂ := (iwahoriDoubleCoset t).indicator 1
  have hf : IsHeckeFunction proIwahori f := isHeckeFunction_doubleCoset isOpen_proIwahori (diagGL t)
  -- The `r c * t` represent the cosets of the double coset, each once.
  have h_distinct : Set.InjOn
      (fun c ↦ (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori)) (univ : Finset C) :=
    fun c _ d _ hcd ↦
      (h_unique (r c) (hr_mem c)).unique (by simp [one_mem]) (QuotientGroup.eq.mp hcd)
  have h_cover (g : GL (Fin N) (LocField w)) (hg : f g ≠ 0) :
      ∃ c ∈ (univ : Finset C), (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori) = g := by
    obtain ⟨k, hk, l, hl, rfl⟩ : ∃ k ∈ proIwahori, ∃ l ∈ proIwahori, g = k * diagGL t * l :=
      mem_doubleCoset.mp (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨c, hc, -⟩ := h_unique k hk
    exact ⟨c, mem_univ c,
      (QuotientGroup.eq.mpr hc).symm.trans (QuotientGroup.mk_mul_of_mem _ hl).symm⟩
  have hf_one (c : C) : f (r c * diagGL t) = 1 :=
    Set.indicator_of_mem (mem_doubleCoset.mpr ⟨r c, hr_mem c, 1, one_mem _, (mul_one _).symm⟩) 1
  have h_sum : heckeFun ρ proIwahori f x = ∑ c : C, ρ (r c) (ρ (diagGL t) x) := by
    rw [(heckeFun_eq_sum (fun g k ↦ (hf.right g k.val k.prop).left) hx h_distinct h_cover).2]
    simp [hf_one]
  -- The left side is fixed by `K`, so it equals its mean.
  calc heckeFun ρ proIwahori f x
      = compactMean ρ proIwahori (heckeFun ρ proIwahori f x) :=
        (compactMean_eq_self _ (hf.heckeFun_mem hx)).symm
    _ = ∑ _c : C, compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [h_sum, map_sum, compactMean_apply (hr_mem _)]
    _ = (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [Nat.cast_smul_eq_nsmul]

/-- Let `t` be dominant, and let `r c ∈ K = proIwahori` have the matrix `unitriangularOfClasses c`
for each family `c` of classes. Then for each `k ∈ K` exactly one `c` has `(k t)⁻¹ (r c t) ∈ K`: the
cosets `r c * t * K` are those of the double coset `K t K`, each once. -/
private lemma existsUnique_inv_mul_mem_proIwahori {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) [Finite (UnitriangularClasses t ht)]
    {r : UnitriangularClasses t ht → GL (Fin N) (LocField w)}
    (hr_mem : ∀ c : UnitriangularClasses t ht, r c ∈ proIwahori)
    (hr : ∀ c : UnitriangularClasses t ht, (r c).val = unitriangularOfClasses c)
    (hr_tri : ∀ c : UnitriangularClasses t ht, r c ∈ unitriangular id (LocField w))
    {k : GL (Fin N) (LocField w)} (hk : k ∈ proIwahori) :
    ∃! c : UnitriangularClasses t ht, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori := by
  -- Replace `k` by an upper unitriangular `u` with `k t K = u t K`, and let `Ψ c` be the classes
  -- of the entries of `u⁻¹ * r c` above the diagonal.
  obtain ⟨u, ⟨hu_tri, hu_mem⟩, huk⟩ : ∃ u ∈ unitriangular id (LocField w) ⊓ proIwahori,
      (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht hk
  have h_entry_int (c : UnitriangularClasses t ht) (p : {p : Fin N × Fin N // p.fst < p.snd}) :
      (u⁻¹ * r c).val p.val.fst p.val.snd ∈ 𝒪[LocField w] :=
    (mem_proIwahori.mp (proIwahori.mul_mem (inv_mem hu_mem) (hr_mem c))).left _ _
  let Ψ (c : UnitriangularClasses t ht) : UnitriangularClasses t ht := fun p ↦
    Ideal.Quotient.mk _ ⟨(u⁻¹ * r c).val p.val.fst p.val.snd, h_entry_int c p⟩
  have h_iff (c : UnitriangularClasses t ht) :
      (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori ↔ Ψ c = 0 := by
    have h_conj_tri : (diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t) ∈ unitriangular id (LocField w) := by
      rw [← mul_assoc]
      exact conj_mem_unitriangular (blockTriangular_diagonal _)
        (mul_mem (inv_mem hu_tri) (hr_tri c))
    rw [← mul_mem_cancel_left huk]
    -- Conjugation by `t` divides the entry `(i, j)` by `t i / t j`.
    simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [← mul_assoc u⁻¹, mem_proIwahori_iff_of_unitriangular h_conj_tri]
    simp [Ψ, UnitriangularClasses, funext_iff, Quotient.eq_zero_iff_dvd, diagGL, inv_mul_le_iff₀,
      le_div_iff₀, zero_lt_iff, (Valuation.integer.integers v).dvd_iff_le,
      Algebra.algebraMap_ofSubsemiring_apply]
  -- `Ψ` is injective: in each column compare the entries from the bottom up.
  have h_inj : Ψ.Injective := by
    refine fun c d hcd ↦ funext fun ⟨(i, j), hij⟩ ↦ ?_
    induction i using WellFoundedGT.induction with | ind i ih =>
    have h_below (a : Fin N) (ha : i < a) : (r c).val a j = (r d).val a j := by
      by_cases haj : a < j
      · simp [hr, unitriangularOfClasses, haj, ih a ha haj]
      · simp [hr, unitriangularOfClasses, haj]
    have h_sub : (r c).val i j - (r d).val i j = (u⁻¹ * r c).val i j - (u⁻¹ * r d).val i j :=
      (mul_apply_sub_mul_apply_of_unitriangular (inv_mem hu_tri) h_below).symm
    -- The representatives of `c` and `d` at `(i, j)` differ by the difference of the entries of
    -- `u⁻¹ * r c` and `u⁻¹ * r d`, which lies in the ideal as `Ψ c = Ψ d`.
    have h_out : (c ⟨(i, j), hij⟩).out - (d ⟨(i, j), hij⟩).out =
        ⟨(u⁻¹ * r c).val i j, h_entry_int c ⟨(i, j), hij⟩⟩ -
          ⟨(u⁻¹ * r d).val i j, h_entry_int d ⟨(i, j), hij⟩⟩ := by
      apply Subtype.ext
      simpa [hr, unitriangularOfClasses, show i < j from hij] using h_sub
    refine Quotient.out_equiv_out.mp ((Submodule.quotientRel_def _).mpr ?_)
    rw [h_out]
    exact Ideal.Quotient.eq.mp (congrFun hcd ⟨(i, j), hij⟩)
  exact (existsUnique_congr h_iff).mpr (h_inj.bijective_of_finite.existsUnique 0)

/-- Let `K = proIwahori` be the pro-`p` Iwahori subgroup (upper unitriangular modulo the maximal
ideal), `ρ` smooth, and `t` dominant (`v (t i) ≤ v (t j)` for `i ≤ j`). Then for `x` fixed by `K`,
the Hecke operator of the indicator of the double coset `K diag(t) K` sends `x` to `iwahoriDegree t`
times the mean over `K` of `ρ (diag t) x`. Here `iwahoriDegree t` is the product of `‖t j / t i‖`
over `i < j`, the number of cosets in `K t K / K`. -/
@[simp↓] lemma heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul [IsSmoothRep ρ]
    {t : Fin N → (LocField w)ˣ} (ht : t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  -- The cosets in `K t K / K` are those of `r c * t`, where `r c` is upper unitriangular with
  -- entries `(i, j)` running over `𝒪 / (t i / t j)`. There are `iwahoriDegree t` of them, and each
  -- contributes the same vector after the mean over `K`.
  let C : Type _ := UnitriangularClasses t ht
  have h_card : iwahoriDegree t = (Nat.card C : ℝ) := by
    -- `𝒪 / (a)` has `‖a‖⁻¹` elements.
    rw [Nat.card_pi, Nat.cast_prod]
    -- `↓` makes both rewrites fire before their subterms are simplified.
    simp [↓genIndex_eq_inv_norm, ↓← genIndex_eq_card (isOpen_integer _) (isCompact_LocInt _),
      prod_subtype _ mem_filter_univ]
  have h_card_ne : Nat.card C ≠ 0 := by
    have h_degree_ne : iwahoriDegree t ≠ 0 := by simp [prod_eq_zero_iff]
    rw [h_card] at h_degree_ne
    exact_mod_cast h_degree_ne
  have : Finite C := Nat.finite_of_card_ne_zero h_card_ne
  let : Fintype C := Fintype.ofFinite C
  -- An element `r c` of `K` with the matrix `unitriangularOfClasses c`.
  have hM_tri (c : C) : (∀ i j : Fin N, j < i → v (unitriangularOfClasses c i j) < 1) ∧
      ∀ i : Fin N, v (unitriangularOfClasses c i i - 1) < 1 := by
    simp +contextual [unitriangularOfClasses, lt_asymm, ne_of_gt]
  have h_lift (c : C) : ∃ g ∈ proIwahori, g.val = unitriangularOfClasses c :=
    exists_proIwahori_coe_eq (unitriangularOfClasses c)
      (fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).2)
      (hM_tri c)
  choose r hr_mem hr using h_lift
  have hr_tri (c : C) : r c ∈ unitriangular id (LocField w) := by
    simp +contextual [hr, unitriangularOfClasses, not_lt_of_ge, apply_ite, Matrix.one_apply]
  have h_unique (k : GL (Fin N) (LocField w)) (hk : k ∈ proIwahori) :
      ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori :=
    existsUnique_inv_mul_mem_proIwahori ht hr_mem hr hr_tri hk
  rw [heckeFun_iwahoriDoubleCoset_eq_card_smul hr_mem h_unique hx, h_card,
    Fintype.card_eq_nat_card, Complex.ofReal_natCast]

lemma coe_normAbsChar_locField (x : (LocField w)ˣ) : (normAbsChar x).val = ‖x.val‖ := by
  simp [normAbsChar, norm_locField_eq_q_zpow, ← card_ResField,
    show Nat.card 𝓀[LocField w] = Nat.card (ResField w) from rfl]

/-- For `N ≥ 1` and a uniformiser `ϖ` (`hϖ`), write `t = (ϖ, 1, …, 1)` and `K0 = proIwahori`.
Then (a) `t` is dominant; (b) on `K0`-fixed vectors the Hecke operator of `K0 t K0` is
`q ^ (N - 1)` times the mean over `K0` of `ρ t`, where `q` is the order of the residue field. -/
lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.val = exp (-1)) {x : V} [IsSmoothRep ρ] [NeZero N]
    (hx : x ∈ levelSpace ρ proIwahori) :
    let t : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
    t ∈ dominantTorus ∧
    heckeCoset ρ proIwahori (diagGL t) x =
      (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  intro t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  have h_dom : t ∈ dominantTorus := by
    simp +decide [t, dominantTorus, Monotone, hϖ, Fin.forall_fin_succ]
  -- Only the pairs `(0, j)` with `0 < j` contribute to the degree, each the factor `‖ϖ⁻¹‖ = q`.
  have h_deg : iwahoriDegree t = (w.q : ℂ) ^ n := by
    simp +decide [t, hϖ, norm_locField_eq_q_zpow, prod_filter, Fintype.prod_prod_type,
      Fin.prod_univ_succ]
  refine ⟨h_dom, ?_⟩
  rw [heckeCoset, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul h_dom hx, h_deg,
    Nat.add_sub_cancel]

/-! ### Lattices that contain the first basis vectors -/

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

end New

end HeckeCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

/-- Let K be algebraically closed of characteristic 0 and φ: K[X] → A a ring homomorphism with
φ(X)^n = 1 for some n > 0. If φ(Q) = 0, then φ(P) = 0 for every P vanishing at all roots of
Q. -/
lemma map_eq_zero_of_roots {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring A]
    (φ : K[X] →+* A) {P Q : K[X]} (h_unity : ∃ n > (0 : ℕ), φ X ^ n = 1) (hQ : φ Q = 0)
    (h_roots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by
  obtain ⟨n, hn, hX⟩ := h_unity
  -- The kernel of `φ` is generated by a divisor `G` of `X ^ n - 1`, which has simple roots.
  let G : K[X] := generator (RingHom.ker φ)
  have ker_iff (f : K[X]) : φ f = 0 ↔ G ∣ f := mem_iff_generator_dvd (RingHom.ker φ)
  have h_sep : G.Separable :=
    (X_pow_sub_one_separable_iff.mpr (mod_cast hn.ne')).of_dvd ((ker_iff _).mp (by simp [hX]))
  -- The roots of `G` are roots of `Q`, so of `P`; being simple, they give `G ∣ P`.
  rw [ker_iff] at hQ ⊢
  by_cases hP : P = 0
  · simp [hP]
  rw [IsAlgClosed.dvd_iff_roots_le_roots h_sep.ne_zero hP,
    Multiset.le_iff_subset (nodup_roots h_sep)]
  exact fun y hy ↦ (mem_roots hP).mpr (h_roots y ((isRoot_of_mem_roots hy).dvd hQ))

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep.PadicPlaceEmbedding end GRHReadable.New.GaloisRep.PadicPlaceEmbedding
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsCrystalline end GRHReadable.New.Period.IsCrystalline
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic avatars of Hecke characters and local conditions for twists and characters

The file constructs the `p`-adic avatar of an algebraic Hecke character of a totally complex field
`K`. This is a continuous character of the absolute Galois group `Γ`, defined after fixing
`ι : ℂ ≃ ℚ̄_p`. The file then studies local conditions on a Galois representation `r` at a place `A`
of `Ω`: finite type, good, Hodge–Tate jumps, and polynomials killing an element.

## Main definitions and results

* `New.AlgHeckeChar.avatar`: the continuous character of `Γ` obtained from an algebraic Hecke
  character `(θ, n)` by correcting `ι ∘ θ` at the places above `p`. It is multiplicative in
  `(θ, n)`.
* `New.GaloisRep.localConditions_twist`: how the local conditions `New.GaloisRep.IsFiniteTypeAt`
  (finite type), `New.GaloisRep.IsGoodAt` (unramified, or crystalline above `ℓ`),
  `New.GaloisRep.JumpsRelAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills
  an element) behave when a representation is multiplied by a character. It collects the four
  lemmas `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and `PolyKillsAt.twist`.
* `New.Period.isPotentiallyCrystalline_of_unramified_char`: take a continuous `p`-adic character `ν`
  of an open subgroup of `G_p`, trivial on inertia near `1`. An algebra on which `ν` acts by scalars
  is potentially crystalline (`IsPotentiallyCrystalline.of_unramified_char`) with the jumps of the
  trivial action (`jump_eq_jump_one_of_unramified_char`). Weil elements act on its Weil–Deligne
  representation through `ν` (`isKilledBy_X_sub_C_of_unramified_char`).
* `New.GaloisRep.localConditions_char_of_finite_image_inertia`: the conditions for a character with
  finite image on inertia, collected from `IsFiniteTypeAt.scalar_of_finite_image_inertia`,
  `hasJumpsAt_zero_of_finite_image_inertia` and `polyKillsAt_X_sub_C_of_finite_image_inertia`.
* `New.GaloisRep.AvatarCompatAt`: local-global compatibility for the ℓ-adic avatar
  `New.AlgHeckeChar.avatar` of an algebraic Hecke character θ of a totally complex field E;
  `New.GaloisRep.AvatarCompatAt.isSphericalAbove_of_unramified` is its consequence where θ is
  unramified.
* `New.GaloisRep.avatarCompatAt_of_type_eq_zero`: it holds at a place w of E if the infinity type
  vanishes at the embeddings over w.

Notions from other files:
* `New.AlgHeckeChar`: The type of algebraic Hecke characters of K: pairs (θ, n) of a character of
  the finite ideles and its infinity type, as in `New.algHeckeChars`.
* `New.Period.IsPotentiallyCrystalline`: the elements of `Bmax ⊗ T` fixed by all `g` near `1`
  (`New.Period.Dpcris`) span `Bmax ⊗ T` over `Bmax`.
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e`, each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)` and the embedding `γ` of `ℚ̄_ℓ` in `ℂ_ℓ` given by `g`, the Hodge–Tate jumps of
  `r` at `γ`, with multiplicity, are `J` at the embedding `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: `T` is potentially crystalline and the polynomial `P` kills
  `New.Period.linearFrob ρ s k`, the `Bmax`-linear extension of `φ ^ k s ⊗ ρ s` from `Dpcris`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. Only
the potentially unramified case of the theorem on locally algebraic characters is covered, together
with the jumps and the action of Weil elements. The period is a solution of Lang's equation for GL_1
in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad, Lifting global
representations with local properties (preprint 2011), Appendix B; J.-P. Serre, Abelian l-adic
representations (1968), III, Appendix.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and
`Lib.PadicHodge.Crystalline.Regularity`.
-/

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

/-!
## Local conditions at a place and closure properties of killing polynomials

The local conditions on a representation `r` of `Gal(Ω/E)` at a place `A` of `Ω` used here are:
* `New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
  crystalline above `ℓ`;
* `New.GaloisRep.IsGoodAt`: unramified away from `ℓ`, crystalline above `ℓ`;
* `New.GaloisRep.PolyKillsAt`: a polynomial kills `r s` away from `ℓ` and, above `ℓ`, kills
  `linearFrob` of each Weil pair `(s, k)`, its action on the Weil–Deligne representation.
-/

namespace New.GaloisRep

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.IsCrystalline _root_.GRHReadable.New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

/-- Let `A` be a place not above `ℓ`, let `r` be of finite type at `A` (trivial on inertia near
`1`), and let `s` be an inertia element killed by `P`, that is, `P (r s) = 0`. Then `Q (r s) = 0`
for every polynomial `Q` that vanishes at all roots of `P`. -/
lemma IsFiniteTypeAt.aeval_eq_zero_of_roots (hr : IsFiniteTypeAt r A) (hA : A.valuation ℓ = 1)
    {s : Gal(Ω/E)} (hs : s ∈ inertiaGroup Gal(Ω/E) A) {P : (PadicAlgCl ℓ)[X]}
    (hP : PolyKillsAt r A s P) (Q : (PadicAlgCl ℓ)[X])
    (h_roots : ∀ x : PadicAlgCl ℓ, P.IsRoot x → Q.IsRoot x) : aeval (r s).val Q = 0 := by
  -- Powers of `s` come arbitrarily close to `1` and stay in inertia, so `r s` has finite order.
  obtain ⟨n, hn, h_one⟩ : ∃ n ≥ 1, s ^ n ∈ inertiaGroup Gal(Ω/E) A → r (s ^ n) = 1 :=
    ((mapClusterPt_one_atTop_pow s).frequently (hr.1 hA)).forall_exists_of_atTop 1
  -- Hence a polynomial kills `r s` as soon as it vanishes at the roots of one that does.
  refine map_eq_zero_of_roots _ ⟨n, hn, ?_⟩ (hP.1 hA) h_roots
  simpa [Units.ext_iff] using h_one (pow_mem hs n)

end New.GaloisRep

/-! ## Local conditions of the twist of a representation by a character -/

/-!
## Potential crystallinity of p-adic characters unramified near 1

Let `Γ` be a topological group and `toGp`, from the instance `𝒥 : OverGp Γ p`, the given
homomorphism from `Γ` to `G_p`. If `toGp` is an open embedding, a continuous `p`-adic character `ν`
of `Γ` that is trivial on inertia near `1` is potentially crystalline. The monoid
`New.Period.FrobGal = ℕ × G_p` acts on `New.Period.Ainf`, the pair `(k, s)` as `φ ^ k s`.
`New.Period.IsWeilPair s k` says that `s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

* `New.Period.exists_unramified_period`: a case of Lang's theorem, a unit `y` of `A_inf ⊗ T`, for a
  finite free `ℤ_p`-algebra `T` and `a ∈ T`, with `φ ^ k s y = y` and `s y = a ^ k y` for every Weil
  pair `(s, k)`, when `1 - a` is nilpotent modulo `p`.
-/

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LevelModulus
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `New.modDatum` of indicator functions of classes. Finally it proves a lemma
of algebra: if ∏ (T - a i) = 0 with all a i ≠ 0 and ∏ (S T^k - α i a i^k) = 0 for every k > 0, then
∏ (S - α i) = 0.

## Main definitions and results

* `New.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `New.isSchwartzBruhat_residueDatum`: the function `New.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`New.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `New.Rows.liftFn_eq_residueDatum`, `New.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `New.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `New.exists_rho_finVec_vacElem_eq_sum_modDatum`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `New.modDatum` of the indicator
  functions of classes modulo `𝔪`, with values of `New.stdLattice.selfDualAddChar` as coefficients.
* `New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow`: the lemma of algebra just stated, for S and T in a
  ring that commute with the image of a ring homomorphism from a field K.

Notions from other files:
* `New.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`New.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

/-!
## Relations for S T^k in positive degree give the relation for S
-/

section PositiveDegreeDescent

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.PiTensorProduct

/-- Let `S`, `T` lie in a `K`-algebra `Z` and let `α i`, `a i` be scalars with `a i ≠ 0`. If
`∏ (T - a i) = 0`, and `∏ (S T ^ k - α i * a i ^ k) = 0` for all `k > 0`, then `∏ (S - α i) = 0`. -/
lemma New.GaloisRep.aeval_prod_eq_zero_of_mul_pow {K Z : Type*} {n : ℕ} [Field K] [Ring Z]
    [Algebra K Z] {α a : Fin n → K} (S T : Z) (hT : aeval T (∏ i : Fin n, (X - C (a i))) = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i : Fin n, (X - C (α i))) = 0 := by
  -- Work in the `n`-th tensor power of `R = K[X] / (q)`, one factor for each index `i`.
  set q : K[X] := ∏ i, (X - C (a i))
  let R : Type _ := K[X] ⧸ span {q}
  have : Module.Finite K R := (monic_prod_X_sub_C a univ).finite_quotient
  -- The class `ξ` of `X` is a unit of `R`, as it divides `q - q(0)` and `q(0) ≠ 0`.
  let ξ : R := Ideal.Quotient.mk (span {q}) X
  have hX : IsUnit ξ := by
    refine isUnit_of_dvd_unit (map_dvd _ q.X_dvd_sub_C) ?_
    have hq0 : q.coeff 0 ≠ 0 := by simp [q, ha, prod_eq_zero_iff, coeff_zero_prod]
    simpa using (hq0.isUnit.map C).map (Ideal.Quotient.mk (span {q}))
  -- So `y = X ⊗ ⋯ ⊗ X` is a unit of a finite algebra: `p(y) = 0` for some `p` with `p(0) ≠ 0`.
  let y : PiTensorProduct K fun _ : Fin n ↦ R := tprodMonoidHom K (Pi.constRingHom (Fin n) R ξ)
  have hy : IsUnit y := (hX.map (Pi.constRingHom (Fin n) R)).map (tprodMonoidHom K)
  obtain ⟨p, hp0, hp⟩ : ∃ p : K[X], p.coeff 0 ≠ 0 ∧ aeval y p = 0 :=
    (IsAlgebraic.of_finite K y).exists_nonzero_coeff_and_aeval_eq_zero hy.mem_nonZeroDivisors
  -- `ev i` sends `X` to `(T, a i)`; it is well defined on `R` as `q(T) = 0` and `q(a i) = 0`.
  have h_vanish (i : Fin n) (r : K[X]) (hr : r ∈ span {q}) : aeval (T, a i) r = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (mem_span_singleton.1 hr) <| by
      simp [aeval_prod_apply, hT, q, prod_eq_zero (mem_univ i)]
  let ev (i : Fin n) : R →ₐ[K] Z × K := liftₐ (span {q}) (aeval (T, a i)) (h_vanish i)
  have hev (i : Fin n) : ev i ξ = (T, a i) := aeval_X (T, a i)
  -- `L i` multiplies `ev i r` by `(S, -α i)` and adds the two components in `Z`.
  let L (i : Fin n) : R →ₗ[K] Z :=
    LinearMap.coprod LinearMap.id (Algebra.linearMap K Z) ∘ₗ
      LinearMap.mulLeft K (S, -α i) ∘ₗ (ev i).toLinearMap
  have hL (i : Fin n) (k : ℕ) : L i (ξ ^ k) = S * T ^ k - algebraMap K Z (α i * a i ^ k) := by
    simp [L, hev, sub_eq_add_neg]
  -- The product of the `L i` sends `y ^ k` to `∏ (S * T ^ k - α i * a i ^ k)`, which is zero for
  -- `k > 0`; in the image of `p(y) = 0` only `p(0) • ∏ (S - α i)` is left.
  have h_image (k : ℕ) : lift (MultilinearMap.mkPiAlgebraFin K n Z) (map L (y ^ k)) =
      aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) := by
    simp_rw [y, ← map_pow]
    simp [hL, ← List.prod_ofFn, map_list_prod, Function.comp_def]
  have h_smul : p.coeff 0 • aeval S (∏ i : Fin n, (X - C (α i))) = 0 := calc
    _ = lift (MultilinearMap.mkPiAlgebraFin K n Z) (map L (aeval y p)) := by
      rw [aeval_eq_sum_range (p := p) y, sum_range_succ']
      simp only [map_add, map_sum, map_smul, h_image, hST _ (Nat.succ_pos _)]
      simp
    _ = 0 := by simp [hp]
  simpa [hp0] using h_smul

/-- Let `g : K →+* A` be a ring map from a field `K`, let `S`, `T` in `A` commute with the image of
`g`, and let `α i`, `a i` in `K` with `a i ≠ 0`. If `∏ (T - g (a i)) = 0`, and
`∏ (S T ^ k - g (α i * a i ^ k)) = 0` for all `k > 0`, then `∏ (S - g (α i)) = 0`. -/
lemma New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow {K A : Type*} {n : ℕ} [Field K] [Ring A]
    {g : K →+* A} {α a : Fin n → K} {S T : A} (hS_comm : ∀ c : K, Commute (g c) S)
    (hT_comm : ∀ c : K, Commute (g c) T) (hT : (∏ i : Fin n, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), (∏ i : Fin n, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i : Fin n, (X - C (α i))).eval₂ g S = 0 := by
  -- The centralizer `Z` of the image of `g` contains `S` and `T`. It is a `K`-algebra, in which
  -- `eval₂ g` is `aeval`.
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have h_mem (x : K) : g x ∈ Z := by
    simp +contextual [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm]
  let : Algebra K Z := (g.codRestrict Z h_mem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.2 (g c) (Set.mem_range_self c))
  have h_eval (P : K[X]) (x : Z) : eval₂ g x P = 0 ↔ aeval x P = 0 := by
    have h_coe : (aeval x P : A) = eval₂ g x P := hom_eval₂ P _ Z.subtype x
    rw [← h_coe, ZeroMemClass.coe_eq_zero]
  exact (h_eval _ S').2 <| aeval_prod_eq_zero_of_mul_pow S' T' ((h_eval _ T').1 hT) ha
    fun k hk ↦ (h_eval _ (S' * T' ^ k)).1 (hST k hk)

end PositiveDegreeDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isotypic spaces of eigenforms and attached Galois representations in every positive rank

This file treats algebraic modular forms on a definite unitary group and their attached Galois
representations. The statement `New.GaloisRep.SphericalCompat` asserts the existence of an attached
Galois representation and local–global compatibility at a place where the form is spherical.

## Overview of this theory

Let `ℓ` be a prime and `ι : ℂ ≃ ℚ̄_ℓ` a fixed isomorphism. Let `E` be a CM field with `New.WeilData`
(auxiliary adelic data). Let `f` be an eigenform of weight `κ`, with Hecke polynomials `P w` at
finite places `w`, on the unitary group of the standard definite hermitian space of rank `n ≥ 1`. A
continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` with non-degenerate trace form is `New.GaloisRep.Attached` to
`P` if, for each `ε > 0`, `det (X - r s)` is coefficientwise within `ε` of `ι(P w)` for most
Frobenii `s` at places `w` (`New.mostFrobenii`).

* `New.GaloisRep.sphericalCompat_std`: such an `r` exists. If `f` has maximal level at `w`, every
  such `r` is unramified or crystalline above `w`, with the Hodge–Tate jumps of `κ`; for split `w`
  the Hecke polynomial kills geometric Frobenius. `New.GaloisRep.Attached.trace_eq`: `P` determines
  `tr r`.
* `New.GaloisRep.Attached.local_global_of_eigencharacter`: let `w` be split (`w̄ ≠ w`) and `A` a
  place above it. Let `f` be a pro-`p` Iwahori eigenvector (`p` below `w`) with character
  `ξ = (ξᵢ)`, where `‖ξᵢ(ϖ)‖` is non-increasing for the uniformiser `ϖ`. Then `r` is of finite type
  at `A` (`New.GaloisRep.IsFiniteTypeAt`) and has the jumps of `κ`. Also `∏ (X - ι ξᵢ(x))` kills, in
  the sense of `New.GaloisRep.PolyKillsAt`, each `s` in the decomposition group with `s⁻¹` the
  `q^k`-th power on the residue field (`q` the residue cardinality, `k ≥ 0`). Here `x ∈ E_wˣ` has
  order `k` and local Artin symbol the class of `s`.
* `New.GaloisRep.Attached.isLabelledAt`: the first two conclusions also hold if `f` has a
  `New.HasProductLabel` at `w`. Then a polynomial built from the values of the label's tame
  characters kills each element of inertia, in the same sense.

These replace base change to `GL_n` (Labesse), Galois representations with local–global
compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
correspondence. Local polynomials kill but need not be characteristic. No Weil–Deligne
representation is built.

Plan. `Lib.Shimura`: models of signature `(1, n - 1)`, the congruence relation and, for odd `n`,
eigenvalues of forms with a cuspidal type in cohomology. `Lib.Cohomology`: base change, fixed point
formula. `Lib.PadicComparison`: cohomology above `ℓ` is crystalline; Hodge classes give jumps.
`Main.SeedRepresentation` cuts it to rank `n` by `KillingPolynomials`. `Main.OddRank`: all forms by
`ℓ`-adic limits (`WeightCongruence`, `Pseudocharacter`, `Lib.PadicHodge.Limit`), then fields with
Weil data by `Main.QuadraticStep` and `BaseChange`. `Main.ThetaLift`, `Main.AllRanks`: two lifts to
rank `2n + 1`, then cancel characters. `LocalGlobal`: tame base change down to the spherical case.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_std`: `New.GaloisRep.SphericalCompat` holds in every positive rank
  n. The proof lifts the eigenform to the odd rank 2n + 1 along two different characters and cancels
  the n + 1 extra characters from each of the two representations.
* `New.Patching.eigenformsAt`: forms spherical at `w` with given eigenvalues (no condition if `w` is
  not split).
* `New.Patching.Isotypic`: the isotypic spaces, each the `liminf` of the `New.Patching.eigenformsAt`
  over the places. They are kept by operators supported at one place
  (`New.Patching.Isotypic.map_mem`).
* `New.Patching.Isotypic.iSupIndep_val`: the isotypic spaces are independent.
* `New.Patching.Isotypic.galRep`, `New.Patching.Isotypic.attached_galRep`: a chosen Galois
  representation of an isotypic space, attached to its Hecke polynomials when the space is nonzero
  (`New.Patching.Isotypic.exists_attached`, `New.Patching.Isotypic.attached_galRep_of_exists`).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E: ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in
  the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.AutChar.HasWeight μ e ψ`: the character μ of U(1)(𝔸) has weight e and tame part ψ, that is
  μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) when u has integral finite part. From it,
  `HasWeight.toAlgebraic k j` is the algebraic Hecke character μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}, and
  `New.heckeCoeff χ ∅ w` is the value of a Hecke character χ at the chosen uniformiser of w.
* `New.IsTraceNondeg r`: the trace form on the span of the image of r is non-degenerate.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for sources.
-/

noncomputable section

/-!
## Attached Galois representations in every positive rank

The local clauses are `New.GaloisRep.IsGoodAt` (unramified or crystalline),
`New.GaloisRep.HasJumpsAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills a
Weil element: `P(r s) = 0` if ℓ is a unit at `A`, else `P` kills the Weil pairs of `s` along each
local datum at `A`). `New.mostFrobenii` is the filter of most Frobenii of degree one; a
`FrobeniusDatum` `y` gives a place `y.place` and a Frobenius element `y.frob` at it, and
`mostFrobeniiAt E g` also lets `y.frob` tend to `g`.
-/

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

namespace New.Patching

open _root_.NumberField _root_.Filter _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Gf _root_.GRHReadable.New.GaloisRep _root_.Algebra _root_.Fintype
open scoped _root_.Classical

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

/-- The translation by an element `y` of `G_f` that is trivial at `w` commutes with every operator
`a` in the algebra generated by the translations supported at `w` and `w̄`. -/
lemma commute_of_mem_localGroupAlgebra (ha : a ∈ localGroupAlgebra w) {y : Gf E n}
    (hy : y ∈ trivialOn n {w}) :
    Commute (V.formTranslation κ y) a := by
  -- It suffices to check the generators, the translations by elements supported at `w` and `w̄`.
  refine commute_of_mem_adjoin_of_forall_mem_commute ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (commute_supportedOn_trivialOn hg hy).symm.map (V.formTranslation κ)

/-- An operator `a` in `localGroupAlgebra v`, the algebra generated by the translations supported at
one place `v` and its conjugate, maps the isotypic space `x` into itself. -/
lemma Isotypic.map_mem (ha : a ∈ localGroupAlgebra v) (hf : f ∈ x.val) : a f ∈ x.val := by
  rw [mem_iff_eventually] at hf ⊢
  -- at a place `w` away from `v`, the operator `a` commutes with the translations supported at `w`
  filter_upwards [eventually_notMem_star_notMem 1 {v}, hf] with w hw hfw
  have h_comm (g : Gf E n) (hg : g ∈ supportedOn n {w}) :
      a (V.formTranslation κ g f) = V.formTranslation κ g (a f) := by
    have hg_off : g ∈ trivialOn n {v} := by grind [mem_supportedOn, mem_trivialOn, star_star]
    exact (LinearMap.congr_fun (commute_of_mem_localGroupAlgebra ha hg_off).eq f).symm
  -- hence it keeps the vectors fixed by `maxCompactAt n w` and the eigenspaces of the `T_{w,j}`
  refine mem_eigenformsAt_iff.mpr fun hw_split ↦ ?_
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hfw hw_split
  refine ⟨?_, fun j ↦ ?_⟩
  · -- `maxCompactAt n w` is supported at `w`, so its elements commute with `a` on `f`
    simp_all [← h_comm]
  · rw [← map_heckeSplit _ _ a h_comm, hf_eig j, map_smul]

/-! ### Independence and the attached Galois representation -/

end New.Patching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SphericalExponents
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents that survive on spherical vectors, and a Hecke operator on parahoric eigenvectors

Let `F` be a field with a valuation in `ℤᵐ⁰` and compact ring of integers `𝒪`, with maximal ideal
`𝔭`, uniformiser `ϖ` and residue field of order `q`, and let `K0 = New.proIwahori` be the pro-`p`
Iwahori subgroup of `GL_N(𝒪)`. An exponent is a linear form that is an eigenform for the torus
character `New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file proves that a non-zero
exponent for `New.torusChar θ` with unramified `θ_i` and non-increasing `|θ_i(ϖ)|` is non-zero on
the vectors fixed by `GL_N(𝒪)`. The proof uses orbit sums for the parahoric subgroups
`P = New.blockParahoric (min m)`, whose columns before `m` lie in `𝔭` below the diagonal, and the
permutation matrices `New.permGL`. For `F` the completion of a number field at a finite place, it
also shows that the Hecke operator of `diag (ϖ, 1, …, 1)` keeps the `New.proIwahori`-fixed
eigenvectors, with eigenvalue depending only on the top left entry, of the stabiliser of a line,
`New.blockParahoric (min 1)`, the matrices in `GL_N(𝒪)` whose first column is in `𝔭` below the
corner.

## Main definitions and results

* `New.Patching.parahoricEigenspace`: for a level function `f` and a function `c` on the group, the
  vectors fixed by `New.proIwahori` on which each `k` in the parahoric subgroup of `f` acts by the
  scalar `c k`.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps this space when `f = min 1` and `c` is a function of the top left entry.
* `New.IsExponent.eq_zero_of_eq_zero_on_spherical`: if `l ≠ 0`, the `θ_i` are unramified and
  `|θ_i(ϖ)|` is non-increasing in `i`, then `l` is non-zero on the vectors fixed by `GL_N(𝒪)`.

Notions from other files:
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known result: exponents, U-operators and spherical vectors at pro-p Iwahori level. Here the group is
GL_n at pro-p Iwahori level with tame characters, and eigenforms of the operators U_t on fixed
vectors replace Jacquet modules. No regularity is assumed and ties between roots are allowed.
Source: Casselman, The unramified principal series of p-adic groups I, Compositio 40 (1980), Prop.
2.4, 2.5, 3.6; Haines–Kottwitz–Prasad, Iwahori–Hecke algebras (arXiv math/0309168) §1.
-/

noncomputable section

/-!
## Orbit sums for a parahoric subgroup

* `New.exists_v_entry_eq_one_of_mem_intGL`: a matrix of `GL_N(𝒪)` and its inverse have unit entries
  in matching positions of a column and a row.
* `New.sum_by_last_nonzero_coord`: the count of residue vectors by their last non-zero coordinate.
* `New.exists_compactMean_and_swap_eq_sum`: vectors whose values under an Iwahori-invariant form are
  explicit sums over the translates of `x` by the swaps `(m j)`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.IsLocalRing _root_.WithZero _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {m : Fin N} {x : ρ} {φ : ρ →ₗ[ℂ] ℂ}

/-- For `k` in `GL_N(𝒪)` there is an index `r` such that the entries `k r m` and `k⁻¹ m r` are both
units. -/
lemma exists_v_entry_eq_one_of_mem_intGL {k : GL (Fin N) F} (hk : k ∈ intGL (Fin N) 𝒪[F])
    (m : Fin N) :
    ∃ r : Fin N, v (k⁻¹ m r) = 1 ∧ v (k r m) = 1 := by
  -- The diagonal entry `∑ r, k⁻¹ m r * k r m` of `k⁻¹ * k` is 1, so not all of its terms, products
  -- of two integral elements, lie in the maximal ideal; one outside it has unit factors.
  by_contra h
  have h_term_lt (r : Fin N) : v (k⁻¹ m r * k r m) < 1 := by
    grind [mem_intGL, mul_lt_of_lt_of_le_one, v.mem_integer_iff]
  have h_lt : v (∑ r, k⁻¹ m r * k r m) < 1 := v.map_sum_lt' one_pos fun r _ ↦ h_term_lt r
  have h_sum : ∑ r, k⁻¹ m r * k r m = 1 := by rw [← mul_apply, k.inv_mul, one_apply_eq]
  rw [h_sum, map_one] at h_lt
  exact lt_irrefl 1 h_lt

end New

/-!
## A Hecke operator on eigenvectors of the stabiliser of a line

* `New.Patching.exists_clear_first_row`: one element of `New.proIwahori` clears the first row of a
  matrix in this stabiliser.
* `New.Patching.conj_diagGL_mulSingle_zero_mem_blockParahoric`: if the first row of a matrix of this
  stabiliser is cleared, its conjugate by `diag (ϖ, 1, …, 1)` lies in the stabiliser.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps the `proIwahori`-fixed vectors on which the stabiliser acts through a function of the top
  left entry.
-/

section HeckeOnLineStabiliser

open _root_.Valued _root_.WithZero _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Pi

namespace New.Patching

variable {E : Type*} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {g : GL (Fin N) (LocField w)} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]

/-- One row operation clears the first row: if `g` lies in `blockParahoric (min 1)`, some `u` in
`proIwahori` makes the first row of `u * g` vanish off the corner. -/
lemma exists_clear_first_row (hg : g ∈ blockParahoric (min 1)) :
    ∃ u ∈ proIwahori, ∀ j ≠ (0 : Fin N), (u * g :) 0 j = 0 := by
  obtain ⟨hg_int, hg_below_small⟩ := mem_blockParahoric.mp hg
  have h_int (j : Fin N) : v (g⁻¹ 0 j) ≤ 1 := (v.mem_integer_iff _).mp (hg_int.isIntMatrix_inv 0 j)
  -- some `g⁻¹ 0 r` and `g r 0` are both units, and `g r 0` is not a unit for `r ≠ 0`
  have h_unit : v (g⁻¹ 0 0) = 1 := by grind [exists_v_entry_eq_one_of_mem_intGL hg_int 0]
  have h_ne : g⁻¹ 0 0 ≠ 0 := by grind [one_ne_zero]
  -- `u` is the identity with first row replaced by that of `g⁻¹`, scaled to have corner entry `1`
  let u : Matrix (Fin N) (Fin N) (LocField w) := updateRow 1 0 ((g⁻¹ 0 0)⁻¹ • g⁻¹ 0)
  have hu : IsUnit u.det := by simpa [u, ← cramer_transpose_apply] using h_ne
  refine ⟨.mk'' u hu, ?_, fun j hj ↦ ?_⟩
  · -- `-coe_units_inv` keeps the entries of `g⁻¹` in the form of `h_unit` and `h_int`
    simp [u, mem_proIwahori, h_unit, Matrix.one_apply, apply_ite v, updateRow_apply, -coe_units_inv]
    grind [one_pos, sub_self]
  · -- the first row of `u g` is a multiple of the first row of `g⁻¹ g = 1`
    simp [u, updateRow_mul, smul_vecMul, ← mul_apply_eq_vecMul, hj.symm]

/-- For a uniformiser `ϖ` and `t = diag (ϖ, 1, …, 1)`: if `m` lies in `blockParahoric (min 1)` and
its first row vanishes off the corner, then `t⁻¹ * m * t` lies in `blockParahoric (min 1)`. -/
lemma conj_diagGL_mulSingle_zero_mem_blockParahoric {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {m : GL (Fin N) (LocField w)} (hm : m ∈ blockParahoric (min 1)) (h_row : ∀ j ≠ 0, m 0 j = 0) :
    (diagGL (mulSingle 0 ϖ))⁻¹ * m * diagGL (mulSingle 0 ϖ) ∈ blockParahoric (min 1) := by
  -- conjugation by `t` only scales row `0` and column `0`, and row `0` of `m` is cleared
  set d : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
  have h_log_le (a b : Fin N) : m a b = 0 ∨
      (v (d b).val).log + (if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0) ≤
        (v (d a).val).log + if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0 := by
    grind [Units.val_one, log_one, log_exp]
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hm, fun _ ↦ trivial⟩ h_log_le).left

/-- For a uniformiser `ϖ` (`v ϖ = exp (-1)`) and `t = diag (ϖ, 1, …, 1)`, the Hecke operator of the
double coset of `t` under `proIwahori` keeps `parahoricEigenspace ρ (min 1) (χ ∘ (· 0 0))`. This
space consists of the `proIwahori`-fixed vectors on which each `k` in the parahoric subgroup of the
level function `min 1` acts by the scalar `χ (k 0 0)`. That parahoric is the `k` in `GL_N(𝒪)` with
`k i 0` in the maximal ideal for `i ≠ 0`. -/
lemma parahoricEigenspace_mem_invtSubmodule {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {χ : LocField w → ℂ} :
    let t : GL (Fin N) (LocField w) := diagGL (mulSingle 0 ϖ)
    parahoricEigenspace ρ (min 1) (χ ∘ fun k : GL (Fin N) (LocField w) ↦ k 0 0) ∈
      (heckeCoset ρ.ρ proIwahori t).invtSubmodule := by
  -- Up to a scalar, `heckeCoset ρ.ρ proIwahori t y` is the mean of `ρ t y` over `proIwahori`. This
  -- is also the mean over the stabiliser `S` of `y` in the parahoric subgroup
  -- `blockParahoric (min 1)`, and we compute the action of the parahoric subgroup on that mean.
  intro t y ⟨hy_fixed, (hy : ∀ k ∈ blockParahoric (min 1), ρ k y = χ (k 0 0) • y)⟩
  have h_fix : ∀ u ∈ proIwahori, ρ u y = y := fun u hu ↦ by simpa using hy_fixed ⟨u, hu⟩
  set P : Subgroup (GL (Fin N) (LocField w)) := blockParahoric (min 1)
  have h_le : proIwahori ≤ P := proIwahori_le_blockParahoric (by omega)
  let Stab : Subgroup (GL (Fin N) (LocField w)) := (MulAction.stabilizer _ y).comap ρ.ρ.toHomUnits
  let S : Subgroup (GL (Fin N) (LocField w)) := P ⊓ Stab
  -- the stabiliser of `y` is open, so closed, and the parahoric subgroup is compact
  have hS_compact : CompactSpace S :=
    isCompact_iff_compactSpace.mp <| isCompact_residuePreimage.inter_right <|
      isClosed_of_isOpen Stab (isOpen_of_mem_nhds Stab (IsSmoothRep.eventually_fixed y))
  -- the parahoric subgroup acts on `y` by scalars, so it conjugates `proIwahori` into `S`
  have h_conj (k g : GL (Fin N) (LocField w)) (hk : k ∈ P) (hg : g ∈ proIwahori) :
      k⁻¹ * g * k ∈ S := by
    have h_eq : ρ g (ρ k y) = ρ k y := by simp [hy k hk, h_fix g hg]
    have h_stab : ρ (k⁻¹ * g * k) y = y := by simp [h_eq]
    exact ⟨P.mul_mem (P.mul_mem (P.inv_mem hk) (h_le hg)) hk, h_stab⟩
  -- if the first row of `m` is cleared, then `t⁻¹ * m * t` is again parahoric, with the same
  -- first entry; so both act on `y` by the same scalar
  have h_comm (m : GL (Fin N) (LocField w)) (hm : m ∈ P) (h_row : ∀ j ≠ 0, m 0 j = 0) :
      ρ m (ρ t y) = ρ t (ρ m y) := by
    have h_conj_mem : t⁻¹ * m * t ∈ P := conj_diagGL_mulSingle_zero_mem_blockParahoric hϖ hm h_row
    have h_entry : (t⁻¹ * m * t) 0 0 = m 0 0 := by simp [t, ← map_inv, mul_comm]
    calc ρ m (ρ t y) = ρ t (ρ (t⁻¹ * m * t) y) := by simp
      _ = ρ t (ρ m y) := by rw [hy _ h_conj_mem, hy _ hm, h_entry]
  have h_apply_mean (k : GL (Fin N) (LocField w)) (hk : k ∈ P) :
      ρ k (compactMean ρ.ρ S (ρ t y)) = compactMean ρ.ρ proIwahori (ρ t (ρ k y)) :=
    calc _ = compactMean ρ.ρ proIwahori (ρ k (compactMean ρ.ρ S (ρ t y))) := by
          -- the vector is fixed by `proIwahori`, since `k⁻¹ * g * k ∈ S` for `g ∈ proIwahori`
          refine (compactMean_eq_self _ fun g ↦ ?_).symm
          simpa [Representation.inv_apply_eq_iff] using
            apply_compactMean (ρ := ρ.ρ) (h_conj k g hk g.prop) (ρ t y)
      _ = compactMean ρ.ρ proIwahori (ρ t (ρ k y)) := by
          -- for `g ∈ S`, clear the first row of `k * g` by a `u ∈ proIwahori` and move it past `t`
          refine map_compactMean_of_const (compactMean ρ.ρ proIwahori ∘ₗ ρ.ρ k)
            fun g ⟨hg, (hgy : ρ g y = y)⟩ ↦ ?_
          obtain ⟨u, hu, h_row⟩ := exists_clear_first_row (mul_mem hk hg)
          have h_move : ρ (u * (k * g)) (ρ t y) = ρ t (ρ (u * (k * g)) y) :=
            h_comm _ (mul_mem (h_le hu) (mul_mem hk hg)) h_row
          simpa [hu, hgy, hy k hk, h_fix u hu] using congrArg (compactMean ρ.ρ proIwahori) h_move
  have h_avg : compactMean ρ.ρ S (ρ t y) = compactMean ρ.ρ proIwahori (ρ t y) := by
    simpa using h_apply_mean 1 (one_mem _)
  -- so a parahoric `k` multiplies the mean over `proIwahori` by `χ (k 0 0)`
  have h_eigen (k : GL (Fin N) (LocField w)) (hk : k ∈ P) :
      ρ k (compactMean ρ.ρ proIwahori (ρ t y)) =
        χ (k 0 0) • compactMean ρ.ρ proIwahori (ρ t y) := by
    simpa [h_avg, hy k hk] using h_apply_mean k hk
  -- `proIwahori` fixes the mean, and the Hecke operator is `w.q ^ (N - 1)` times it
  rw [Submodule.mem_comap, (heckeCoset_mulSingle_zero_eq (ρ := ρ.ρ) hϖ hy_fixed).right]
  exact Submodule.smul_mem _ _ ⟨compactMean_mem_levelSpace _, h_eigen⟩

end New.Patching

end HeckeOnLineStabiliser

/-!
## Unramified sorted exponents on spherical vectors

The proof descends from `GL_N(𝒪)` to the Iwahori group through the parahoric groups
`New.blockParahoric (min m)`, using the vectors built in `New.exists_compactMean_and_swap_eq_sum`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.IwahoriCompatibility
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Set.Finite end GRHReadable.Set.Finite
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-global compatibility at split places for Iwahori eigencharacters and parahoric types

Let `r` be an `ℓ`-adic Galois representation attached to an eigenform on a definite unitary group
over a CM field `E`, and let `w` be a split place. Level information on the form at `w` gives
polynomials that kill geometric Frobenius and inertia elements under `r`, in the sense of
`New.GaloisRep.PolyKillsAt`. At pro-`p` Iwahori level, with eigencharacter `New.torusChar ξ`, the
characters `ξ i` are tamely ramified and, when sorted, give the roots of such polynomials. For `w`
not above `ℓ`, when a parahoric subgroup acts by scalars there are analogous polynomials for the
Frobenius and inertia matrices. For the stabiliser in `GL_N(𝒪_w)` of a line modulo `w`, the Hecke
operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, for the matrix `T` of
an inertia element, in the sense of an identity between traces. Here `p` is the residue
characteristic of `w`.

## Main definitions and results

* `New.GaloisRep.Attached.local_global_of_eigencharacter`: the main result, for `ξ i` sorted by size
  at a uniformiser.
* `New.Patching.IsParahoricCompatible`: commuting matrices `F`, `T` are killed by polynomials read
  off given scalars and an exponent that is not zero on a given vector.
* `New.Patching.isParahoricCompatible_galRep`: the Frobenius and inertia matrices have this property
  for a non-zero pro-`p` Iwahori fixed form on which a parahoric subgroup acts by scalars that tell
  its blocks apart.
* `New.Patching.hecke_eq_frob_on_parahoricEigenspace`: for the stabiliser in `GL_N(𝒪_w)` of a line
  modulo `w`, acting by a scalar character that is not of order dividing `N !` at the unit, the
  Hecke operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, with `T` the
  inertia matrix, in the sense of an identity between traces.

Notions from other files:
* `New.GaloisRep.PolyKillsAt r A s P`: `P (r s) = 0` if `ℓ` is a unit at `A`; above `ℓ`, for every
  Weil pair `(s, k)`, `r` is potentially crystalline and `P` kills `New.Period.linearFrob`.
* `New.IsFrob A q σ`: `σ` stabilises `A` and acts as `x ↦ x ^ q` on its residue field.
* `New.Patching.localFormRep V κ hw`: the representation of `GL_N(E_w)`, with `N` the cardinality
  of `n`, on the forms of weight `κ` on `V` at the split place `w`.
* `New.IsIwahoriEigen ρ ξ x`: `x ≠ 0` is fixed by the pro-`p` Iwahori subgroup, and
  `U_t x = ξ t • x` for dominant diagonal `t`.
* `New.torusChar θ`: the character `t ↦ ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)` of the diagonal torus
  of `GL_N`.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

/-!
## Compatibility for a sorted Iwahori eigencharacter

Let `f` be an eigenform on the standard definite unitary group over the CM field `E`, `r` an
`ℓ`-adic Galois representation attached to it (`New.GaloisRep.Attached`), `w` a split place and `A`
a place of `Ω` above `w`. Suppose that at `w` the form is an eigenvector at the pro-`p` Iwahori
level (`New.IsIwahoriEigen`) for the torus character `New.torusChar ξ`, that is
`t ↦ ∏ i, ξ i (t i) * |t i| ^ (N - 1 - i)` with `N` the cardinality of `n`.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup _root_.WithZero _root_.QuotientGroup _root_.GRHReadable.New.Period _root_.GRHReadable.New.Patching _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.QZChar _root_.Int

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  {w : FinPlace E} [Fintype n] [DecidableEq n]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
  {hw : Star.star w ≠ w} {f : (stdSpace E n).forms κ}

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` are trivial on the `y` congruent to `1` modulo `w`. -/
lemma IsIwahoriEigen.apply_eq_one_of_principal_unit
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    {y : (LocField w)ˣ} (hy : v (y.val - 1) < 1) :
    normAbsChar.prod (MonoidHom.pi ξ) y = 1 := by
  obtain ⟨hf_ne, hf_fixed, hU⟩ := hf_iwahori
  have hy_val : v y.val = 1 := by simpa using v.map_one_add_of_lt hy
  -- The diagonal matrix `t` with `y` at `i` is dominant and lies in the pro-`p` Iwahori subgroup,
  -- so `U_t` is the identity on `f` and its eigenvalue is `1`.
  have h_torus_one (i : Fin (card n)) : (torusChar ξ (Pi.mulSingle i y)).val = 1 := by
    have h_dom : Pi.mulSingle i y ∈ dominantTorus := by
      simp [dominantTorus, Monotone, apply_ite, hy_val, Pi.mulSingle_apply]
    have h_mem : diagGL (Pi.mulSingle i y) ∈ proIwahori :=
      diagGL_mem_proIwahori.2 fun j ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h_smul : (torusChar ξ (Pi.mulSingle i y)).val • f = f := by
      rw [← hU _ h_dom, compactMean_apply h_mem, compactMean_eq_self _ hf_fixed]
    exact smul_left_injective ℂ hf_ne (h_smul.trans (one_smul ℂ f).symm)
  simpa [normAbsChar, hy_val, funext_iff] using h_torus_one

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` kill the `(q - 1)`-th power of every local unit, where
`q = w.q` is the size of the residue field. -/
lemma IsIwahoriEigen.char_pow_q_sub_one_eq_one
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    (y : (LocField w)ˣ) (hy : v y.val = 1) :
    normAbsChar.prod (MonoidHom.pi ξ) (y ^ (w.q - 1)) = 1 := by
  -- Fermat's little theorem in the residue field: `y ^ (w.q - 1)` is `1` modulo `w`,
  -- so `IsIwahoriEigen.apply_eq_one_of_principal_unit` applies to it.
  let a : (ResField w)ˣ :=
    .mk0 ⟦⟨y.val, hy.le⟩⟧ (mt residue_eq_iff_valuation_sub_lt_one.1 (by simp [hy]))
  have h_pow : (a : ResField w) ^ (w.q - 1) = 1 := by
    rw [← card_ResField]
    exact algebraMap_pow_card_pred_eq_one a
  exact hf_iwahori.apply_eq_one_of_principal_unit (residue_eq_iff_valuation_sub_lt_one.1 h_pow)

omit [PadicIso ℓ] [CMType E] in
/-- Let `s`, `φ` lie in the decomposition group of a place `A` above `w`, with `φ` a Frobenius. If
`∏ (X - a i)` kills `φ⁻¹`, with `a i ≠ 0`, and `∏ (X - α i * a i ^ m)` kills `s * φ⁻¹ ^ m` for all
`m > 0`, then `∏ (X - α i)` kills `s`. Here "kills" is `New.GaloisRep.PolyKillsAt` for `r`:
vanishing at the matrix away from `ℓ`, at the linear Frobenius above `ℓ`. -/
lemma GaloisRep.PolyKillsAt.of_mul_frob_pow [EmbeddedNumberField E] {r : GalRep ℓ E n}
    {A : ClosurePlace} {N : ℕ} {α a : Fin N → PadicAlgCl ℓ}
    {s φ : decompGroup Gal(Ω/E) A} (hA : IsPlaceOver A w) (hφ : IsFrob A w.q φ.val)
    (ha : ∀ i : Fin N, a i ≠ 0) (hφa : PolyKillsAt r A (φ⁻¹).val (∏ i : Fin N, (X - C (a i))))
    (hpow : ∀ m > (0 : ℕ),
      PolyKillsAt r A (s * φ⁻¹ ^ m).val (∏ i : Fin N, (X - C (α i * a i ^ m)))) :
    PolyKillsAt r A s.val (∏ i : Fin N, (X - C (α i))) := by
  -- Both clauses are `eval₂_prod_eq_zero_of_mul_pow`, the same statement for two elements of a
  -- ring: for the matrices `r s` and `r φ⁻¹` away from `ℓ`, and for `linearFrob` at `s` and at
  -- `φ⁻¹` above `ℓ`.
  refine ⟨fun hℓ ↦ ?_, ?_⟩
  · refine eval₂_prod_eq_zero_of_mul_pow (Algebra.commutes · (r s).val)
      (Algebra.commutes · (r φ⁻¹.val).val) (hφa.1 hℓ) ha fun m hm ↦ ?_
    change aeval ((r s).val * (r φ⁻¹.val).val ^ m) (∏ i : Fin N, (X - C (α i * a i ^ m))) = 0
    simpa using (hpow m hm).1 hℓ
  intro L _ d hs
  -- Above `ℓ` we have `w.q = ℓ ^ deg`, and `φ⁻¹` is a Weil element of degree `deg`.
  have hℓ_lt : A.valuation ℓ < 1 := by
    rw [show A = (intQpBar ℓ).comap L.e from L.inducesPlace.1.1.symm]
    exact valuation_comap_intQpBar_lt_one L.e
  obtain ⟨deg, hq, -⟩ := w.exists_q_eq_pow (hA.valuation_natCast_lt_one_iff.mp hℓ_lt)
  have hφW : IsWeilPair (L.toGp φ⁻¹) deg := by simpa [IsWeilPair, L.isFrob_iff, ← hq]
  obtain ⟨hpcr, hφ_kill⟩ := hφa.2 hφW
  refine ⟨hpcr, eval₂_prod_eq_zero_of_mul_pow (commute_coeffEnd_linearFrob hpcr hs)
    (commute_coeffEnd_linearFrob hpcr hφW) hφ_kill ha fun m hm ↦ ?_⟩
  -- `linearFrob` is multiplicative on Weil pairs.
  rw [← linearFrob_pow hpcr hφW, ← linearFrob_mul hpcr hs (hφW.pow m)]
  exact ((hpow m hm).2 (hs.mul (hφW.pow m))).2

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. If
`‖ξ i (uniformizer w)‖` is antitone in `i`, so is `‖ξ i x‖` for `x` of order `k ≥ 0`. -/
lemma IsIwahoriEigen.antitone_norm
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E]
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    {x : (LocField w)ˣ} {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖ := by
  intro i j hij
  -- `x / uniformizer w ^ k` is a unit, so `ξ i` kills its `(q - 1)`-th power.
  have h_unit : v (x / uniformizer w ^ k).val = 1 := by simp [hx_val]
  have h_killed : MonoidHom.pi ξ ((x / uniformizer w ^ k) ^ (w.q - 1)) = 1 :=
    congrArg Prod.snd (hf_iwahori.char_pow_q_sub_one_eq_one _ h_unit)
  have pow_eq : ∀ i : Fin (card n),
      (ξ i x).val ^ (w.q - 1) = (ξ i (uniformizer w)).val ^ (k * (w.q - 1)) := by
    simpa [div_pow, div_eq_iff, ← pow_mul, funext_iff, Units.ext_iff] using h_killed
  refine le_of_pow_le_pow_left₀ w.q_sub_one_pos.ne' (norm_nonneg _) ?_
  simpa [← norm_pow, pow_eq] using pow_le_pow_left₀ (norm_nonneg _) (hξ_antitone hij) _

variable [Nonempty n] [WeilData E]

/-- Local-global compatibility at a split place with a sorted pro-`p` Iwahori eigencharacter. Let
`r` be attached to the eigenform `f`, which at the split place `w` is a pro-`p` Iwahori eigenvector
for `New.torusChar ξ`, with `‖ξ i ϖ‖` antitone in `i` for the uniformiser `ϖ = New.uniformizer w`.
Let `A` lie above `w`, let `s⁻¹` act as the `q ^ k`-th power map on the residue field of `A`, and
let `x`, of order `k`, have the class of `s` as local Artin symbol. Then (a) `r` is of finite type
at `A` (`New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
crystalline above `ℓ`), (b) it has the Hodge–Tate jumps of `κ`, and (c)
`∏ i, (X - ιℓ (ξ i x))` kills `s` (`New.GaloisRep.PolyKillsAt`). Parts (a) and (b) do not involve
`s`, `x`, `k`; they stand here because one induction proves all three. Here `q = w.q` is the size
of the residue field at `w` and `ιℓ` is the fixed isomorphism of `ℂ` with `ℚ̄_ℓ`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  obtain hk_pos | rfl : 0 < k ∨ k = 0 := k.eq_zero_or_pos.symm
  · exact hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA s x k hs_frob hx_artin hx_val
      hk_pos (hf_iwahori.antitone_norm hξ_antitone hx_val)
  -- For `k = 0`, multiply `s` by positive powers of the symbol `φ⁻¹` of the uniformiser.
  obtain ⟨φ, hφ, hϖ⟩ : ∃ φ : decompGroup Gal(Ω/E) A,
      IsFrob A w.q φ.val ∧ localArtin Gal(Ω/E) A w (uniformizer w) = ↑φ⁻¹ :=
    hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(Ω/E)) (v_uniformizer w)
  obtain ⟨hfin, hjump, hφ_kill⟩ : IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (card n)) ∧
      PolyKillsAt r A (φ⁻¹).val (∏ i : Fin (card n), (X - C (ιℓ (ξ i (uniformizer w))))) :=
    hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA φ⁻¹ (uniformizer w) 1 (by simpa) hϖ
      (by simp) one_pos hξ_antitone
  refine ⟨hfin, hjump, .of_mul_frob_pow hA hφ (by simp) hφ_kill fun m hm ↦ ?_⟩
  have h_frob : IsFrob A (w.q ^ m) (s * φ⁻¹ ^ m).val⁻¹ := by
    simpa using (hφ.pow m).mul_iff.2 hs_frob
  have h_art : localArtin Gal(Ω/E) A w (x * uniformizer w ^ m) = ↑(s * φ⁻¹ ^ m) := by
    simp [hx_artin, hϖ]
  have h_val : v (x * uniformizer w ^ m).val = WithZero.exp (-m : ℤ) := by simp [hx_val]
  obtain ⟨-, -, h_kill⟩ := hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA _ _ m h_frob
    h_art h_val hm (hf_iwahori.antitone_norm hξ_antitone h_val)
  simpa using h_kill

end New

/-!
## Frobenius and inertia for parahoric types

At a finite place `w ≠ w̄` of `E` not above `ℓ`, the action of `GL_N(E_w)`, with `N` the cardinality
of `n`, on a form `y` of an isotypic space `x` (`New.Patching.localFormRep`) is compared with the
Galois representation `x.galRep` attached to `x`. A place `A` of the algebraic closure above `w` is
fixed. `New.proIwahori` is the pro-`p` Iwahori subgroup and `ιℓ : ℂ ≃+* ℚ̄_ℓ`.
-/

section TypeFrobenius

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.Pi _root_.Finset.Pi _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Algebra _root_.Fintype

namespace New.Patching

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n : Type} [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] [Nonempty n]
  {V : Space E n 1} {κ : Weight E} [V.IsStd] [WeilData E]
  {w : FinPlace E} {hw : star w ≠ w} {A : ClosurePlace}
  {ϖ u : (LocField w)ˣ} {s τ : decompGroup Gal(Ω/E) A} {x : Isotypic V κ} {y : V.forms κ}

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y ≠ 0` in the isotypic
space `x` be fixed by the pro-`p` Iwahori subgroup at `w`, let the parahoric subgroup with blocks
`f` act on `y` by scalars `c`, and write `d i` for the scalar of the diagonal matrix with `u` in
slot `i` and `1` elsewhere. Assume that slots with the same `d` lie in one block. Then the matrices
`F` of `s` and `T` of `τ` commute, and `T` is killed by every polynomial that vanishes at all
`ιℓ (d i)`. Also, there are characters `θ i` and an exponent for `New.torusChar θ` (a linear
functional as in `New.IsExponent`) that is not zero on `y`, such that
`∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b` for every natural number `b`
(`New.Patching.IsParahoricCompatible`). -/
lemma isParahoricCompatible_galRep (hA : IsPlaceOver A w) (hϖ : v ϖ.val = WithZero.exp (-1))
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s) (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu : v u.val = 1) (hu_artin : localArtin Gal(Ω/E) A w u = τ)
    (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val)
    (hy_ne : y ≠ 0) (f : ℕ → ℕ) {c : GL (Fin (card n)) (LocField w) → ℂ}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) f c)
    (h_blocks : ∀ i k : Fin (card n),
      c (diagGL (mulSingle i u)) = c (diagGL (mulSingle k u)) → f i = f k) :
    IsParahoricCompatible (localFormRep V κ hw) y ϖ
      (fun i : Fin (Fintype.card n) ↦ c (diagGL (mulSingle i u))) (x.galRep s).val
      (x.galRep τ).val := by
  -- `exists_sorted_isIwahoriEigen_of_diagGL_smul` gives characters `θ` with an exponent and, for a
  -- sorted rearrangement of them, an eigenvector `z` in the system `x`; local-global compatibility
  -- at `z` gives the polynomials.
  cases Space.IsStd.eq_stdSpace V
  let ρ := localFormRep (stdSpace E n) κ hw
  obtain ⟨y_fixed, h_par⟩ := hy_type
  have hℓ_unit : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.2 hℓ
  -- a permutation that keeps the `d i` keeps the blocks, so its matrix is in the parahoric group
  have h_perm (σ : Equiv.Perm (Fin (card n)))
      (hσ : ∀ i, c (diagGL (mulSingle i u)) = c (diagGL (mulSingle (σ i) u))) :
      permGL σ ∈ blockParahoric (F := LocField w) f := by
    refine ⟨permGL_mem_intGL σ, fun i j hij ↦ ?_⟩
    rw [h_blocks j (σ j) (hσ j)] at hij
    simp [σ.symm_apply_eq, Fin.ext_iff, ne_of_apply_ne f hij.ne']
  obtain ⟨θ, h_exp, hθ, σ, h_anti, z, z_mem, z_eig⟩ :
      ∃ θ : Fin (card n) → (LocField w)ˣ →* ℂˣ,
        (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l y ≠ 0) ∧
        (∀ i (ε : (LocField w)ˣ), v ε.val = 1 → θ i ε = c (diagGL (mulSingle i ε))) ∧
        ∃ σ : Equiv.Perm (Fin (card n)), Antitone ((fun i ↦ ‖(θ i (uniformizer w) : ℂ)‖) ∘ σ) ∧
          ∃ z ∈ cyclicSpan ρ.ρ y, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) z :=
    exists_sorted_isIwahoriEigen_of_diagGL_smul (v_uniformizer w) y_fixed
      (fun t ht ↦ h_par _ ⟨ht, fun i j hij ↦ by simp [Fin.ext_iff, ne_of_apply_ne f hij.ne']⟩)
      (fun σ hσ ↦ ⟨c (permGL σ), h_par _ (h_perm σ fun i ↦ hσ i u hu)⟩) isUnitary_localFormRep hy_ne
  have z_form : IsEigenform z.val x.heckePolyAt :=
    (x.isEigenform hy hy_ne).of_mem_cyclicSpan z_mem z_eig.1
  -- if `g⁻¹` acts as the `w.q ^ k`-th power on the residue field and `g` is the local Artin symbol
  -- of `ε`, of order `k`, then `∏ i, (X - ιℓ (θ (σ i) ε))` kills `g`
  have h_poly (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ) (k : ℕ)
      (hg : IsFrob A (w.q ^ k) g.val⁻¹) (h_art : localArtin Gal(Ω/E) A w ε = g)
      (hε : v ε.val = WithZero.exp (-(k : ℤ))) : GaloisRep.IsFiniteTypeAt x.galRep A ∧
      GaloisRep.PolyKillsAt x.galRep A g.val (∏ i, (X - C (ιℓ (θ (σ i) ε)))) :=
    ((x.attached_galRep hy hy_ne).local_global_of_eigencharacter z_eig z_form h_anti hA g ε k
      hg h_art hε).imp_right And.right
  -- inertia has finite image, so an inertial `g` that comes from a unit `ε` is semisimple, with
  -- eigenvalues among the `ιℓ (θ i ε)`
  have h_inertia (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ)
      (hg : g.val ∈ inertiaGroup Gal(Ω/E) A) (h_art : localArtin Gal(Ω/E) A w ε = g)
      (hε : v ε.val = 1) (p : (PadicAlgCl ℓ)[X]) (hp : ∀ i, p.IsRoot (ιℓ (θ (σ i) ε))) :
      aeval (x.galRep g).val p = 0 := by
    obtain ⟨h_fin, h_kill⟩ := h_poly g ε 0 (inv_mem hg) h_art hε
    exact h_fin.aeval_eq_zero_of_roots hℓ_unit hg h_kill p
      (by simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero] using hp)
  refine ⟨fun p hp ↦ ?_, ?_, θ, h_exp, fun b ↦ ?_⟩
  · exact h_inertia τ u hτ hu_artin hu p fun i ↦ by simpa only [hθ _ u hu] using hp (σ i)
  · -- the commutator of `s` and `τ` is inertial and comes from the unit `1`
    have h_conj : IsFrob A 1 (s.val * τ.val * s.val⁻¹) := by
      convert IsFrob.conj hτ s.val
      exact s.prop.symm
    have h_comm : aeval (x.galRep (s * τ / s / τ)).val (X - 1 : (PadicAlgCl ℓ)[X]) = 0 :=
      h_inertia (s * τ / s / τ) 1 (div_mem h_conj hτ) (by simp) (by simp) (X - 1) (by simp)
    simpa [commute_iff_eq, div_eq_iff_eq_mul, Units.ext_iff, sub_eq_zero] using h_comm
  · -- `s * τ ^ b` is a geometric Frobenius that comes from `ϖ * u ^ b`
    have h_frob : IsFrob A (w.q ^ 1) (s * τ ^ b).val⁻¹ := by
      simpa using (zpow_mem hτ (-b)).mul_iff.2 hs_frob
    obtain ⟨-, h_kill, -⟩ :=
      h_poly (s * τ ^ b) (ϖ * u ^ b) 1 h_frob (by simp [hϖ_artin, hu_artin]) (by simp [hϖ, hu])
    rw [← Equiv.prod_comp σ]
    simpa [hθ _ u hu] using h_kill hℓ_unit

omit [Nonempty n] in
/-- Let `F` and `T` commute, let `T` be semisimple with eigenvalues among `d 0, 1, …, 1`, where
`d 0 ≠ 0` and `d 0 ^ N ! ≠ 1`, and let `∏ i, (X - α i * d i ^ b)` kill `F * T ^ b` for every `b`,
with all `α i ≠ 0`. Then `F * (T - 1) = α 0 • (T - 1)`: `F` is the scalar `α 0` on the image of
`T - 1`. -/
lemma mul_sub_one_eq_smul_sub_one {k : Type*} {N : ℕ} [Field k] [NeZero N] {F T : Matrix n n k}
    {α d : Fin N → k} (hd : ∀ i : Fin N, i ≠ 0 → d i = 1) (hd_ne : d 0 ≠ 0) (hζ : d 0 ^ N ! ≠ 1)
    (hα : ∀ i : Fin N, α i ≠ 0) (hFT : Commute F T)
    (hT : ∀ p : k[X], (∀ i : Fin N, p.IsRoot (d i)) → aeval T p = 0)
    (hF : ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (α i * d i ^ b))) = 0) :
    F * (T - 1) = α 0 • (T - 1) := by
  -- Put `ζ = d 0` and `q = ∏_{i ≠ 0} (X - α i)`. On the image of `T - 1` the matrix `T` acts as
  -- `ζ`, so `hF` gives `∑ i, (ζ ^ b) ^ i • (q.coeff i • F ^ i * (F - α 0) * (T - 1)) = 0`. The
  -- `ζ ^ b` are distinct, so every coefficient is zero (Vandermonde); `i = 0` is the claim.
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let q : k[X] := ∏ i : Fin N, (X - C (α i.succ))
  have hq_zero : q.coeff 0 ≠ 0 := by simp [q, hα, coeff_zero_prod, prod_eq_zero_iff]
  -- `(T - 1) * T = ζ • (T - 1)`, because `(X - 1) * (X - ζ)` vanishes at every `d i`
  have hT_semi : SemiconjBy (T - 1) T (d 0 • 1) := by
    have h_roots (i : Fin (N + 1)) : ((X - 1) * (X - C (d 0))).IsRoot (d i) := by
      by_cases hi : i = 0 <;> simp [hi, hd]
    simpa [SemiconjBy, mul_sub (T - 1), sub_eq_zero, algebraMap_eq_smul_one] using hT _ h_roots
  have h_semi (b : ℕ) : SemiconjBy (T - 1) (F * T ^ b) (d 0 ^ b • F) := by
    simpa [_root_.smul_pow] using
      (hFT.sub_right (.one_right F)).symm.semiconjBy.mul_right (hT_semi.pow_right b)
  -- moving `T - 1` across `hF b` replaces `F * T ^ b` by `ζ ^ b • F`; the factor for `i = 0` is
  -- `ζ ^ b • (F - α 0)`, and `ζ ^ b ≠ 0` cancels
  have h_sum (b : ℕ) : ∑ i : Fin (N + 1),
      (d 0 ^ b) ^ i.val • (q.coeff i • F ^ i.val * (F - α 0 • 1) * (T - 1)) = 0 := by
    have h_prod : ∏ i, (X - C (α i * d i ^ b)) = q * (X - C (α 0 * d 0 ^ b)) := by
      simp [Fin.prod_univ_succ, hd, q, mul_comm]
    have h_move : aeval (d 0 ^ b • F) q * (d 0 ^ b • (F - α 0 • 1)) * (T - 1) = 0 := by
      rw [← mul_zero (T - 1), ← hF b, aeval_semiconj (h_semi b), h_prod, map_mul]
      simp [smul_sub, _root_.smul_pow, smul_smul, mul_comm, algebraMap_eq_smul_one]
    rw [aeval_eq_sum_range, show q.natDegree = N by simp [q], sum_range] at h_move
    simpa [hd_ne, sum_mul, _root_.smul_pow, ← smul_sum, smul_comm (q.coeff _)] using h_move
  -- `ζ ^ i = ζ ^ j` with `i < j ≤ N` gives `ζ ^ (j - i) = 1`, and `j - i` divides `(N + 1)!`
  have h_inj : Function.Injective fun b : Fin (N + 1) ↦ d 0 ^ b.val := by
    refine .of_lt_imp_ne fun i j hij (h_eq : d 0 ^ i.val = d 0 ^ j.val) ↦ hζ ?_
    have h_pow : d 0 ^ (j.val - i.val) = 1 := by simp [pow_sub₀ _ hd_ne hij.le, ← h_eq, hd_ne]
    exact orderOf_dvd_iff_pow_eq_one.1
      ((orderOf_dvd_of_pow_eq_one h_pow).trans (dvd_factorial (by lia) (by lia)))
  have h_zero : q.coeff 0 • F ^ 0 * (F - α 0 • 1) * (T - 1) = 0 := by
    ext r c
    refine congrFun (eq_zero_of_forall_index_sum_pow_mul_eq_zero h_inj (v := fun i ↦
      (q.coeff i • F ^ i.val * (F - α 0 • 1) * (T - 1)) r c) fun b ↦ ?_) 0
    simpa [Matrix.sum_apply] using congrFun₂ (h_sum b) r c
  simpa [hq_zero, sub_mul, sub_eq_zero] using h_zero

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y` in the isotypic space
`x` be fixed by the pro-`p` Iwahori subgroup at `w`, and let the stabiliser in `GL_N(𝒪_w)` of the
first coordinate line modulo `w` act on `y` by `χ` of the top left entry
(`New.Patching.parahoricEigenspace`), where `χ u ≠ 0` and `χ u ^ (card n)! ≠ 1`. Let `U` be the
Hecke operator of `diag (ϖ, 1, …, 1)`, `F` the matrix of `s` and `T` that of `τ` minus `1`. Then
`tr (T M) • G(U) y = tr (G(F) T M) • y` through `ιℓ`, for every complex polynomial `G` and every
matrix `M`: `U` acts like `F` on the image of `T`. -/
lemma hecke_eq_frob_on_parahoricEigenspace (hA : IsPlaceOver A w)
    (hϖ : v ϖ.val = WithZero.exp (-1)) (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹) (hu : v u.val = 1)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ) (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A)
    (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val) (χ : LocField w → ℂ) (hχ : χ u ≠ 0)
    (hζ : χ u ^ (card n)! ≠ 1) (G : ℂ[X]) {M : Matrix n n (PadicAlgCl ℓ)}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) (min 1)
      (χ ∘ fun g : GL (Fin (card n)) (LocField w) ↦ g 0 0)) :
    let U := heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))
    let F := (x.galRep s).val
    let T := (x.galRep τ).val - 1
    ιℓ.symm (T * M).trace • aeval U G y =
      ιℓ.symm (aeval F (G.map ιℓ.toRingHom) * T * M).trace • y := by
  intro U F T
  let ρ := localFormRep V κ hw
  let S : Submodule ℂ (V.forms κ) := x.val ⊓ parahoricEigenspace ρ (min 1) (χ ∘ fun g ↦ g 0 0)
  -- Degree one. If the difference `z` of the two sides is not zero, `isParahoricCompatible_galRep`
  -- gives it an exponent `l` with characters `θ` and `l z ≠ 0`. But both `U` (seen by `l`) and `F`
  -- (on the image of `T`) act by `θ 0 ϖ`, so `l z = 0`.
  have degree_one (B : Matrix n n (PadicAlgCl ℓ)) :
      ιℓ.symm (B * T * M).trace • U y = ιℓ.symm (B * F * T * M).trace • y := by
    let z := ιℓ.symm (B * T * M).trace • U y - ιℓ.symm (B * F * T * M).trace • y
    refine eq_of_sub_eq_zero (by_contra fun z_ne : z ≠ 0 ↦ ?_)
    have Uy_mem : U y ∈ S := ⟨x.map_mem (heckeFun_mem_localGroupAlgebra hw _) hy,
      parahoricEigenspace_mem_invtSubmodule ρ hϖ hy_type⟩
    obtain ⟨hz, z_type⟩ : z ∈ S := sub_mem (S.smul_mem _ Uy_mem) (S.smul_mem _ ⟨hy, hy_type⟩)
    have χ_one : χ 1 = 1 :=
      smul_left_injective ℂ z_ne (by simpa using (z_type.2 1 (one_mem _)).symm)
    -- the unit `u` gives `χ u ≠ 1` in slot `0` and `1` in the others: it separates the two blocks
    have χ_ne : χ u ≠ 1 := fun h ↦ hζ (by rw [h, one_pow])
    have χ_slot (i : Fin (card n)) : χ (diagGL (mulSingle i u) 0 0) = 1 ↔ i ≠ 0 := by
      by_cases hi : i = 0 <;> simp [hi, χ_ne, χ_one, eq_comm]
    have blocks (i k : Fin (card n))
        (h_eq : χ (diagGL (mulSingle i u) 0 0) = χ (diagGL (mulSingle k u) 0 0)) :
        min 1 i.val = min 1 k.val := by
      have h_iff : i ≠ 0 ↔ k ≠ 0 := by rw [← χ_slot, ← χ_slot, h_eq]
      grind [Fin.val_ne_zero_iff]
    obtain ⟨τ_roots, comm, θ, ⟨l, hl, lz_ne⟩, sτ_roots⟩ :
        IsParahoricCompatible ρ z ϖ (fun i ↦ χ (diagGL (mulSingle i u) 0 0)) F (x.galRep τ).val :=
      isParahoricCompatible_galRep hA hϖ hϖ_artin hs_frob hu hu_artin hτ hℓ hz z_ne _ z_type blocks
    have l_U : l (U y) = θ 0 ϖ * l y := by
      -- `U y` is `w.q ^ (card n - 1)` times the mean over `proIwahori` of
      -- `ρ (diag (ϖ, 1, …, 1)) y`, and this degree cancels the modulus factor in `torusChar`
      obtain ⟨dominant, U_eq⟩ : mulSingle 0 ϖ ∈ dominantTorus ∧ U y = (w.q : ℂ) ^ (card n - 1) •
          compactMean ρ.ρ proIwahori (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) :=
        heckeCoset_mulSingle_zero_eq hϖ hy_type.1
      have l_diag : l (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) = torusChar θ (mulSingle 0 ϖ) * l y := by
        simpa only [compactMean_eq_self (ρ := ρ.ρ) y hy_type.1] using hl dominant y
      rw [U_eq, map_smul, hl.apply_compactMean, l_diag]
      simp [coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, field]
    have F_mul_T : F * T = ιℓ (θ 0 ϖ) • T :=
      mul_sub_one_eq_smul_sub_one (α := fun i ↦ ιℓ (θ i ϖ))
        (fun i hi ↦ by simp only [(χ_slot i).2 hi, map_one])
        (by simpa using hχ) (by simpa using (ιℓ.injective.ne_iff' (map_one ιℓ)).2 hζ) (by simp)
        comm τ_roots (by simpa only [map_mul, map_pow] using sτ_roots)
    exact lz_ne (by simp [z, l_U, mul_assoc B F T, F_mul_T, mul_left_comm, mul_assoc])
  -- Horner induction on `G`: the step from `p` to `p * X` applies `U` and uses degree one
  induction G using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih => simp [ih, add_mul, add_smul, smul_smul, mul_comm, algebraMap_eq_smul_one]
  | MX p _ ih =>
    nth_rw 1 [← X_mul]
    simpa [degree_one] using congrArg U ih

end New.Patching

end TypeFrobenius
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

Base data `D` consist of a finite set `D.places` of places and a space `D.forms` of forms of a fixed
type at `D.places`. The forms of principal level at finitely many further places make up a
finite-dimensional space with an integral lattice. Functions on the systems of eigenvalues act on
this space, by a scalar on the forms of each system. Those that keep integral forms make up a closed
integral Hecke algebra. At the auxiliary places, translations and the action of `GL_N` over the
residue fields give operators that commute with this algebra.

## Main definitions and results

* `New.Patching.TaylorWilesPlaces`: Frobenius data at places `w j` whose residue fields have
  order ≡ 1 mod m.
* `New.Patching.BaseLevel.formsOfLevel`: the forms of that type and principal level at `L`, with the
  lattice `New.Patching.BaseLevel.ellIntegralForms` of integral forms and the algebra
  `New.Patching.BaseLevel.integralEnd` that keeps it.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the functions whose
  operator keeps integral forms, and their action; `New.Patching.BaseLevel.isClosed_heckeAlgebra`:
  they form a closed set for the product topology on functions from systems to `PadicAlgCl ℓ`.
* `New.Patching.BaseLevel.localOperators`: the operators that come from translations at one place
  `w j`. They commute with the Hecke algebra.
* `New.Patching.BaseLevel.residueRep`: the action of the groups `GL_N` over the residue fields,
  `N = |n|`; its fixed forms are those of base level
  (`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`).
* `New.Patching.BaseLevel.exists_higman_operator`: for a finite group `Δ` embedded in the product of
  the groups `GL_N` over the residue fields at the places `w j` (all off level), an operator `Ψ`
  with `∑ g⁻¹ Ψ g = c`.

Notions from other files:
* `New.levelOf`: The elements of K₀ = `stdLevel E n` whose reductions modulo the places w_i lie in a
  subgroup H of ∏_i GL_n(k_{w_i}); for H = ⊥ this is the principal level at these places.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Patching.Isotypic`: An isotypic space of forms: for a system t of Hecke eigenvalues at the
  finite places, the forms that are Hecke eigenforms with eigenvalues t at almost all places.
* `New.Patching.localFormRep`: The action of GL_N(E_w), N = |n|, on forms at a split place w.

## Relation to the literature

Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers. Here
the setting is integral forms of principal level on a definite unitary group, with any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness holds
only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles, Ann. Math.
141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008), §3.
-/

noncomputable section

/-!
## Auxiliary places, base level and integral forms

* `New.Patching.TaylorWilesPlaces`, `New.Patching.BaseLevel`: the auxiliary places and the base
  data.
* `New.Patching.BaseLevel.ellIntegralForms`, `New.Patching.BaseLevel.formsOfLevel`,
  `New.Patching.BaseLevel.integralEnd`: the integral forms, the forms of level `L`, and the
  endomorphisms of the latter that keep integral forms.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of
  eigenvalues that occur, and the places at which all of them have their eigenvalues.
-/

namespace New.Patching

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Module _root_.Algebra _root_.NormedField

/-! ### The base level and deeper levels -/

end New.Patching

/-!
## Scalar action of systems and the integral Hecke algebra

For base data `D` (`New.Patching.BaseLevel`) and finitely many places `L`,
`New.Patching.BaseLevel.formsOfLevel` is the space of forms in `V.forms κ` with two properties. At
`D.places` they satisfy the level condition of `D`. Off `D.places` and its conjugates they have
principal level at `L` and maximal level elsewhere.

* The space has finite dimension and is spanned by its isotypic parts
  (`New.Patching.BaseLevel.formsOfLevel_le_of_eigensystem`), so operators can be compared there
  (`New.Patching.BaseLevel.formEnd_ext`).
* The space has only finitely many systems, and almost every place is off the level
  (`New.Patching.BaseLevel.eventually_isOffLevel`).
* `New.Patching.BaseLevel.diagOp`, `New.Patching.BaseLevel.systemAction`: a function `t` from
  systems to `PadicAlgCl ℓ` acts on the part `x` by the scalar `ιℓ.symm (t x)`.
-/

/-!
## Operators at the auxiliary places

Fix base data `D : New.Patching.BaseLevel` (a type of forms at a finite set of places, a multiple
`c` of the orders of all stabilisers) and auxiliary split places `w j` given by
`Q : New.Patching.TaylorWilesPlaces`.
-/

section AuxPlaceOperators

namespace New.Patching.BaseLevel

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Algebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.Module

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] {ν c : ℕ}
  (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

/-! ### Operators at one place and the action of the finite groups -/

variable {D Q j}

/-! ### Auxiliary places off the level

In the results below, the hypothesis `hQ`, where it is assumed, says that every place `w j` is off
the base level: `w j` and its conjugate are not in `D.places`, `w j` is not above `ℓ`, and the forms
of base level in each system have its eigenvalues at `w j` (`New.Patching.BaseLevel.IsOffLevel`).
-/

/-- Let the places `w j` be off the base level. For an integral matrix `k` at `w j`, its reduction
placed at the index `j` acts on a form `y` of principal level as `k` does in the representation
`New.Patching.localFormRep` of GL_N(E_{w j}) on forms. -/
lemma residueRep_mulSingle [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (k : localIntGL (Fin (card n)) (Q.place j)) (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q (Pi.mulSingle j (reduceGL k))).val y).val =
      localFormRep V κ (Q.apart.star_ne j j) k y := by
  -- `k'` is `k` with indices in `n`; `x` has component `k'` at `w j` and is `1` off `w j` and
  -- its conjugate, so `D.repOff` does not cut it
  have hk'_int : (reindexGL (equivFin n)).symm (k : GL (Fin (card n)) (LocField (Q.place j))) ∈
      localIntGL n (Q.place j) := by
    obtain ⟨m, hm⟩ := k.prop
    exact ⟨reindexGL (equivFin n).symm m, by rw [← hm]; rfl⟩
  let k' : localIntGL n (Q.place j) := ⟨(reindexGL (equivFin n)).symm k, hk'_int⟩
  let x : stdLevel E n := ⟨ofSplitPlace (Q.apart.star_ne j j) k', by simp⟩
  have x_red : reduceFamily Q.place x = reindexResidueGL Q (mulSingle j (reduceGL k)) :=
    (reduceFamily_ofSplitPlace j k').trans (Function.update_eq_iff.2 (by aesop))
  obtain ⟨h_w_notMem, h_star_w_notMem, -, -⟩ := hQ j
  have x_off : (x : Gf E n) ∈ trivialOn n D.places :=
    supportedOn_compl.le (supportedOn_mono (by simp [h_w_notMem, h_star_w_notMem])
      (ofSplitPlace_mem_supportedOn _ _))
  calc _ = D.repOff x y :=
        apply_liftResidue_eq (χ := 1) ⟨_, (Submodule.mem_inf.1 y.prop).2⟩ x x_red
    _ = V.formTranslation κ x y := by rw [repOff_eq_of_mem_trivialOn _ x_off]

/-- Let the places `w j` be off the base level. An element `g` of GL_N(k_{w j}), placed at the
index `j`, acts by an operator at `w j`. -/
lemma residueRep_mem_localOperators [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (g : GL (Fin (card n)) (ResField (Q.place j))) :
    D.residueRep Q (Pi.mulSingle j g) ∈ D.localOperators Q j := by
  -- `g` is the reduction of an integral `k`, and acts as the translation by `k` at `w j`
  obtain ⟨k, rfl⟩ := reduceGL_surjective g
  exact ⟨⟨localFormRep V κ (Q.apart.star_ne j j) k, subset_adjoin ⟨_, by simp, rfl⟩⟩,
    residueRep_mulSingle hQ k⟩

end New.Patching.BaseLevel

end AuxPlaceOperators

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.SpecialLinearGroup _root_.Matrix.SpecialLinearGroup

namespace New.Patching

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

/-- A unit `x` of the residue field `ResField w` that is the reduction of a local integer
`y : LocInt w` equals `residueUnit z`, where `z : LocField w` is `y` seen in `E_w`. -/
lemma eq_residueUnit {x : (ResField w)ˣ} {y : LocInt w} {z : LocField w}
    (hx : x = residue (LocInt w) y) (hy : (y : LocField w) = z) : x = residueUnit z := by
  have x_eq : (x : ResField w) = residueOrZero z := by rw [hx, ← hy, residueOrZero_coe]
  rw [residueUnit, dite_eq_left (by simp [← x_eq])]
  exact Units.ext x_eq

/-- If the reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector, then its
first entry is the reduction of the first entry of `g`. -/
lemma firstEntry_reduceGL {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : reduceGL g ∈ residueLineStabilizer (ResField w) N) :
    firstEntry ⟨reduceGL g, hg⟩ = residueUnit ((g : GL (Fin N) (LocField w)) 0 0) :=
  eq_residueUnit rfl rfl

/-- If `g ∈ GL_N(O_w)` lies in the pro-`p` Iwahori subgroup (its reduction is upper triangular with
ones on the diagonal), then the reduction has determinant `1` and first entry `1`. -/
lemma det_firstEntry_reduceGL_eq_one_of_mem_proIwahori {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : (g : GL (Fin N) (LocField w)) ∈ proIwahori) :
    GeneralLinearGroup.det (reduceGL g) = 1 ∧
      ∀ h_mem : reduceGL g ∈ residueLineStabilizer (ResField w) N,
        firstEntry ⟨reduceGL g, h_mem⟩ = 1 := by
  have entries : ∀ i j : Fin N, j ≤ i →
      reduceGL g i j = (1 : Matrix (Fin N) (Fin N) (ResField w)) i j :=
    (reduceGL_mem_iff_mem_residuePreimage.2 hg : reduceGL g ∈ unitriangular id (ResField w))
  exact ⟨Units.ext (det_eq_one_of_unitriangular entries),
    fun _ ↦ Units.ext ((entries 0 0 le_rfl).trans (one_apply_eq 0))⟩

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]

variable {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

variable {H : Subgroup Γ} [Fintype H]

/-- Let `σ` be a reduction modulo `m / (2 k)`, that is, let it kill every `x` with `2 k x ∈ m R`.
If an additive map `C` on weights `ℤ/m → ℤ` kills every `f (· - k) - f`, then `σ` kills its value
at the weight `valMinAbs`. -/
lemma map_valMinAbs_eq_zero_of_shift {k : ℕ} (hσ : IsReductionMod σ m (2 * k))
    (C : (ZMod m → ℤ) →+ R) (hC : ∀ f : ZMod m → ℤ, C ((fun x : ZMod m ↦ f (x - k)) - f) = 0) :
    σ (C valMinAbs) = 0 := by
  -- For `f x = x (x + k)` we have `f (x - k) - f x ≡ -2 k x` modulo `m`.
  let f (x : ZMod m) : ℤ := valMinAbs x * (valMinAbs x + k)
  have f_dvd (x : ZMod m) : ∃ d : ℤ, f (x - k) - f x + 2 * k * valMinAbs x = m * d :=
    (intCast_zmod_eq_zero_iff_dvd _ m).1 (by push_cast [f, coe_valMinAbs]; ring)
  choose d hd using f_dvd
  have f_diff : (fun x ↦ f (x - k)) - f + (2 * k) • valMinAbs = m • d :=
    funext fun x ↦ by simpa using hd x
  refine hσ (C valMinAbs) (C d) ?_
  rw [← map_nsmul, ← map_nsmul, ← f_diff, map_add, hC, zero_add]

end New.Patching

end Logarithms
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TiedTraces
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied traces and the dictionary at one auxiliary place

Forms of the base data `D` are taken at principal level at the auxiliary places `Q.place j`. Each
isotypic space `x` has a Galois representation `N x`. This is the twist of `x.galRep` by a character
`a` that is trivial at the tame generators. This file shows that the coefficients of the
characteristic polynomials of the `N x` lie in the Hecke algebra, and so does the indicator function
of the systems congruent to a given one. It defines traces as members of the Hecke algebra, and the
ideal of the tied relations. At one place it gives the dictionary between Galois elements and
operators on forms: the tame generator acts as a diamond operator, and the Frobenius element acts
through the polynomial `p(Ũ)` in a normalised Hecke operator.

## Main definitions and results

* `New.Patching.BaseLevel.charpoly_coeff_mem_heckeAlgebra`,
  `New.Patching.BaseLevel.exists_indicator_isCongruent`: the coefficients of characteristic
  polynomials, and the indicator function of the systems congruent to a given one, lie in the Hecke
  algebra.
* `New.Patching.BaseLevel.traceElement`, `New.Patching.BaseLevel.tiedIdeal`: traces as members of
  the Hecke algebra, and the ideal generated by the traces of the tied relations.
* `New.Patching.BaseLevel.tameTrace_smul_eq_diamond_sub_one`,
  `New.Patching.BaseLevel.tameTrace_smul_eq_aevalHecke`: operators on forms for the tame generator
  and for Frobenius.

Notions from other files:
* `New.Patching.BaseLevel.formsOfLevel`: the forms of the type fixed by `D` that have principal
  level at the places `L j` and maximal level at other places off `D.places` and its conjugate. The
  empty family `L = ![]` gives the base level.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of level
  `L`, that is, the isotypic spaces (`New.Patching.Isotypic`, spaces of forms with given Hecke
  eigenvalues at almost all places) that contain a nonzero form of level `L`. For such an `x`,
  `(x : Isotypic V κ).val` is the space of forms. `w` is off level `L` if it lies off `D.places`,
  its conjugate and `ℓ`, and the forms of level `L` in each system are Hecke eigenforms at `w`.
* `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.localOperators`: the endomorphisms
  of the forms of level `L` that preserve the integral forms, and those among them that come from
  integral combinations of translations supported at `Q.place j` and its conjugate.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the `ℓ`-adic
  functions `t` on systems such that scaling each system `x` by `ιℓ.symm (t x)` preserves the
  integral forms, and the operator that such a function defines.
* `New.Patching.weightedSum`: `weightedSum ρ ind g = ∑ γ, g (ind γ) • ρ γ` for `g : ZMod m → ℤ`.

## Relation to the literature

See `New.Congruences.FirstOrder.AuxiliaryPrimeTie` for related work.
-/

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Nat _root_.Nat _root_.Group _root_.Submodule _root_.ComplexOrder

attribute [local instance low] Fintype.ofFinite

-- Ring homomorphisms are additive and multiplicative: the direct instances are tried first.
attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

section Parahoric

variable {Q}

/-- Let the auxiliary places be off the base level. An element `k` of the parahoric subgroup
of the line in `GL_n(E_w)`, `w = Q.place j` (blocks of sizes `1` and `n - 1`), acts on forms of
principal level through its reduction, which stabilises the line. On the left, `localFormRep` is
the action of `GL_n(E_w)` on all forms; on the right, `lineRep` is that of the stabiliser. -/
lemma localFormRep_apply_eq_lineRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] {j : J} {k : GL (Fin (card n)) (LocField (Q.place j))}
    (hk : k ∈ blockParahoric (min 1)) (y : D.formsOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.lineRep Q j ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩).1 y :=
  (residueRep_mulSingle hQ ⟨k, hk.1⟩ y).symm

/-- Let `V` be the standard hermitian space (`IsStd`), let `E` carry Weil representation data
(`WeilData`), and let the auxiliary places be off the base level. If the elements of the stabiliser
of the line in `GL_n(𝔽_w)`, `w = Q.place j`, with first entry and determinant `1` fix a form `y` of
weight `κ`, then the pro-unipotent Iwahori subgroup `proIwahori` of `GL_n(E_w)` fixes it: `y` lies
in the space `levelSpace` of its fixed vectors for the action `localFormRep` of `GL_n(E_w)` on
forms. -/
lemma mem_levelSpace_proIwahori (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd] [WeilData E]
    {j : J} {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      firstEntry k = 1 → Matrix.GeneralLinearGroup.det k.1 = 1 →
      (D.lineRep Q j k).1 y = y) :
    y.1 ∈ levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by
  rintro ⟨g, hg_iw⟩
  have hg : g ∈ blockParahoric (min 1) := proIwahori_le_blockParahoric (by omega) hg_iw
  obtain ⟨det_one, entry_one⟩ :=
    det_firstEntry_reduceGL_eq_one_of_mem_proIwahori (g := ⟨g, hg.1⟩) hg_iw
  have fixed : localFormRep V κ (Q.apart.star_ne j j) g y = y :=
    (localFormRep_apply_eq_lineRep hQ hg y).trans
      (congrArg Subtype.val (hy _ (entry_one _) det_one))
  simpa using fixed

/-- Let `V` be the standard hermitian space, let `E` carry Weil representation data, let the
auxiliary places be off the base level, and let `P` be a local choice at `w = Q.place j`: it has a
logarithm `P.ind` modulo `ℓ ^ ν` on `𝔽_wˣ`, and `P.indLine g = P.ind g₁₁`. A form `y` of weight `κ`
on which the stabiliser of the line in `GL_n(𝔽_w)` acts by `ψ ∘ P.indLine` is fixed by `proIwahori`,
and the parahoric subgroup of the line in `GL_n(E_w)` acts on it by `k ↦ ψ (P.ind k₁₁)`. -/
lemma mem_parahoricEigenspace_line (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E]
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).1 y = ψ (P.indLine k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1)
      ((fun s : LocField (Q.place j) ↦ ψ (P.ind (residueUnit s)).toAdd) ∘
        fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ k 0 0) := by
  refine ⟨mem_levelSpace_proIwahori hQ fun k entry_one _ ↦ by simp [hy, entry_one],
    fun k hk ↦ ?_⟩
  have entry : firstEntry ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩ =
      residueUnit (k 0 0) :=
    firstEntry_reduceGL (g := ⟨k, hk.1⟩) _
  rw [localFormRep_apply_eq_lineRep hQ hk, hy, MonoidHom.comp_apply, entry]
  simp

end Parahoric

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/
section Traces

variable {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

/-! ### One place: the dictionary between Galois elements and operators on forms -/

omit [Nonempty n] [DecidableEq J] [V.IsStd] [WeilData E] in
/-- Let a finite group `Γ` act through `ρ` by operators supported at the place `Q.place j`, let
`W = ∑ γ, weight (χ γ) • ρ γ` and `BW = B ∘ W`, and let `r`, `s` lie in the Hecke algebra. Suppose
that the weight is `f (· - shift) - root f`, and that `r x • z = s x • B z` for every form `z` of a
system `x` on which `Γ` acts by `ψ ∘ χ` for a character `ψ` with `ψ shift ≠ root`. Then
`W r = BW s`. -/
lemma weightedSum_mul_heckeAction_eq_of_eigen {j : J} {r s : D.heckeAlgebra Q.place} {Γ : Type*}
    [Group Γ] [Fintype Γ] {ρ : Γ →* D.integralEnd Q.place} {χ : Γ →* Multiplicative (ZMod (ℓ ^ ν))}
    {weight : ZMod (ℓ ^ ν) → ℤ} {BW : D.integralEnd Q.place}
    (shift : ZMod (ℓ ^ ν)) (root : ℂ) (B : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ)
    (hρ : ∀ γ : Γ, ρ γ ∈ D.localOperators Q j)
    (h_BW : ∀ y : D.formsOfLevel Q.place,
      (BW.val y : V.forms κ) = B ((weightedSum ρ χ weight).val y))
    (f : ZMod (ℓ ^ ν) → ℂ)
    (h_eigen : ∀ (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place), (z : V.forms κ) ∈ (x : Isotypic V κ).val →
      (∀ γ : Γ, (ρ γ).val z = ψ (χ γ).toAdd • z) → ψ shift ≠ root →
      ιℓ.symm (r.val x) • (z : V.forms κ) = ιℓ.symm (s.val x) • B z)
    (h_weight : ∀ x : ZMod (ℓ ^ ν), f (x - shift) - root * f x = weight x) :
    weightedSum ρ χ weight * heckeAction r = BW * heckeAction s := by
  -- Test on a form `y` of one system `x`. For F : Z/ℓ^ν → ℂ let T F be the sum of the terms
  -- (F (χ γ - shift) - root F (χ γ)) • ρ γ y; T f is the weighted sum applied to `y`. The claim is
  -- linear in F, so it may be checked on characters ψ, where T ψ is an eigenvector or zero.
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  let T : (ZMod (ℓ ^ ν) → ℂ) →ₗ[ℂ] D.formsOfLevel Q.place :=
    ∑ γ : Γ, LinearMap.smulRight (.proj ((χ γ).toAdd - shift) - root • .proj (χ γ).toAdd :
      (ZMod (ℓ ^ ν) → ℂ) →ₗ[ℂ] ℂ) ((ρ γ).1 y)
  have hT (F : ZMod (ℓ ^ ν) → ℂ) :
      T F = ∑ γ : Γ, (F ((χ γ).toAdd - shift) - root * F (χ γ).toAdd) • (ρ γ).1 y := by simp [T]
  have hT_mem (F : ZMod (ℓ ^ ν) → ℂ) : (T F : V.forms κ) ∈ (x : Isotypic V κ).val := by
    have hρ_mem (γ : Γ) : ((ρ γ).val y : V.forms κ) ∈ (x : Isotypic V κ).val := by
      obtain ⟨⟨A, hA_local⟩, hA⟩ := hρ γ
      simpa [hA] using Isotypic.map_mem hA_local hy
    simp [hT, sum_mem, smul_mem, hρ_mem]
  -- Shifting the summation index by γ: T ψ is an eigenvector with character ψ⁻¹ ∘ χ.
  have hT_eigen (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) (γ : Γ) :
      (ρ γ).1 (T ψ) = ψ⁻¹ (χ γ).toAdd • T ψ := by
    rw [hT, map_sum, Finset.smul_sum]
    refine sum_equiv (.mulLeft γ) _ _ fun δ ↦ ?_
    simp [← ψ.map_add_eq_mul, smul_smul, mul_left_comm, mul_sub, add_sub]
  -- The weights of T ψ carry the factor ψ (-shift) - root.
  have hT_zero (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) (hψ : ψ⁻¹ shift = root) : T ψ = 0 := by
    simp [← hψ, hT, sub_eq_neg_add, ψ.map_add_eq_mul]
  -- The characters are a basis of the functions on Z/ℓ^ν.
  have key : ιℓ.symm (r.1 x) • (formsOfLevel Q.place).subtype ∘ₗ T = ιℓ.symm (s.1 x) • B ∘ₗ T := by
    refine (AddChar.complexBasis _).ext fun ψ ↦ ?_
    by_cases h₀ : T ψ = 0
    · simp [h₀]
    · simpa using h_eigen x ψ⁻¹ _ (hT_mem ψ) (hT_eigen ψ) (mt (hT_zero ψ) h₀)
  have hT_f : T f = (weightedSum ρ χ weight).1 y := by
    simp [hT, weightedSum, h_weight, Int.cast_smul_eq_zsmul]
  -- Both Hecke operators act on `y` by scalars.
  have h_scalar (t : D.heckeAlgebra Q.place) : (heckeAction t).val y = ιℓ.symm (t.val x) • y :=
    Subtype.ext (diagOp_apply t.val x hy)
  simpa [h_BW, hT_f, h_scalar] using LinearMap.congr_fun key f

end Traces

end BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

/-- Dictionary for the Frobenius element `φ`. Let the auxiliary places be off the base level (`hQ`),
let `N x` be the twist of `x.galRep` by `a` (`hN`), let `a` be `1` at the tame generators (`ha`),
and let `P` be a local choice at `w = Q.place j`, with uniformiser `ϖ` and logarithm `P.ind` modulo
`ℓ ^ ν` on `𝔽_wˣ`; put `P.indLine g = P.ind g₁₁`. If the stabiliser of a line in `GL_n(𝔽_w)` acts on
a form `y` of the system `x` through `ψ ∘ P.indLine`, where `ψ ((card n)!) ≠ 1`, then
`tr[(γ - 1) g p(φ)] = p(Ũ) tr[(γ - 1) g]` on `y`. Here `γ` is the tame generator at `w`,
`tr[(γ - 1) g p(φ)]` is `tameTrace`, and `p(Ũ)` is `aevalHecke`, for `Ũ = a(φ) U` with `U` the Hecke
operator of `diag (ϖ, 1, …, 1)` for the pro-unipotent Iwahori subgroup. -/
lemma tameTrace_smul_eq_aevalHecke (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} {ψ : AddChar (ZMod (ℓ ^ ν)) ℂ} (hψ : ψ (card n)! ≠ 1)
    {y : D.formsOfLevel Q.place} (hx : (y : V.forms κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).val y = ψ (P.indLine k).toAdd • y) :
    ιℓ.symm ((tameTrace Q hN j p g).val x) • (y : V.forms κ) =
      ιℓ.symm ((tameTrace Q hN j 1 g).val x) • aevalHecke V κ P a p (y : V.forms κ) := by
  let θ : FrobeniusDatum E := Q.frobData j
  obtain ⟨-, -, hℓ, -⟩ := hQ j
  have large_order : ψ (P.ind (residueUnit P.tameUnit)).toAdd ^ (card n)! ≠ 1 := by
    simp [P.ind_tameUnit, hψ, ← ψ.map_nsmul_eq_pow]
  let pTwist : EllAdicIntegers[X] := p.comp (C (a θ.frob) * X)
  let T : Matrix n n (PadicAlgCl ℓ) := (x.1.galRep θ.isPlaceOver.tameGenerator).1 - 1
  have iota_comp : ιℓ.toRingHom.comp (algebraMap EllAdicIntegers ℂ) = algebraMap _ _ :=
    RingHom.ext iota_ell_algebraMap
  -- In traces against `T`, polynomials in `U` on `y` act like those in the Frobenius matrix.
  have frob : ιℓ.symm (T * (N x.1 g).1).trace • aevalHecke V κ P a p y.1 =
      ιℓ.symm (aeval (x.1.galRep θ.frob).1 pTwist * T * (N x.1 g).1).trace • y.1 := by
    simpa only [map_map, iota_comp, aeval_map_algebraMap] using
      hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver P.v_ϖ P.localArtin_ϖ θ.isFrob_inv
        P.v_tameUnit
        P.localArtin_tameUnit (by simp) hℓ hx (fun s ↦ ψ (P.ind (residueUnit s)).toAdd)
        (ψ.val_isUnit _).ne_zero large_order (pTwist.map (algebraMap _ ℂ))
        (mem_parahoricEigenspace_line hQ P ψ hy)
  have hN_tame : (N x.1 θ.isPlaceOver.tameGenerator).1 = T + 1 := by simp [hN.coe_apply, ha, θ, T]
  simpa [θ, pTwist, tameTrace, traceElement, hN_tame, hN.coe_apply x.1 θ.frob, mul_add, add_mul,
    mul_assoc, aeval_comp, ← Algebra.smul_def] using frob.symm

variable {P : Q.LocalChoice j} {p : EllAdicIntegers[X]}
  {B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place}

/-- Let the auxiliary places be off the base level (`hQ`), and let `N x` be the twist of `x.galRep`
by `a`, which is `1` at the tame generators (`hN`, `ha`). Fix an index `j` and a local choice `P`
at `Q.place j`, with tame generator `γ` and Frobenius element `φ`. Let `B f` be `p(Ũ)`
(`aevalHecke V κ P a p`: forms on `V` of weight `κ`, `Ũ = a(φ) U`, `U` the Hecke operator of
`diag (P.ϖ, 1, …, 1)`) after the norm over the stabiliser of the line with weight `f ∘ P.indLine`
(`hB`). Then `p(Ũ) L tr[(γ - 1) g]` and `L tr[(γ - 1) g p(φ)]` have the same image under a ring map
`σ` on `𝒜 = D.integralEnd Q.place` that kills each `T` with `2 (card n)! T ∈ ℓ ^ ν 𝒜` (`hσ`).
The traces are `tameTrace`, and `L` is the norm whose weight is the logarithm `P.indLine` lifted to
`ℤ` by `valMinAbs`. -/
lemma map_aevalHecke_valMinAbs_mul_tameTrace_oai (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)) (g : Gal(Ω/E)) :
    σ (B ZMod.valMinAbs * heckeAction (tameTrace Q hN j 1 g)) =
      σ (weightedSum (D.lineRep Q j) P.indLine ZMod.valMinAbs *
        heckeAction (tameTrace Q hN j p g)) := by
  -- `ℰ f` is the difference of the two operators, taken at the weight `f`. The operator
  -- `p(Ũ) tr[(γ - 1) g] - tr[(γ - 1) g p(φ)]` vanishes on the eigenforms of the stabiliser for the
  -- characters `ψ ∘ P.indLine` with `ψ (n!) ≠ 1`. Their sum contains the values of the weighted
  -- norms for the weights `f (· - n!) - f`, so `ℰ` vanishes at these weights.
  let ℰ : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place :=
    (AddMonoidHom.mulRight (heckeAction (tameTrace Q hN j 1 g))).comp B -
      (AddMonoidHom.mulRight (heckeAction (tameTrace Q hN j p g))).comp
        (weightedSum (D.lineRep Q j) P.indLine)
  rw [← sub_eq_zero, ← σ.map_sub]
  refine map_valMinAbs_eq_zero_of_shift hσ ℰ fun f ↦ sub_eq_zero.2 (Eq.symm ?_)
  -- The eigenvectors to be tested are those with `ψ (n!) ≠ 1`, where the dictionary applies.
  have lineRep_mem (k : residueLineStabilizer (ResField (Q.place j)) (card n)) :
      D.lineRep Q j k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ _
  let U : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ :=
    LinearMap.domRestrict (aevalHecke V κ P a p) _
  have dict (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place) (hz : (z : V.forms κ) ∈ (x : Isotypic V κ).val)
      (hz_eigen : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
        (D.lineRep Q j k).val z = ψ (P.indLine k).toAdd • z)
      (hψ : ψ ((card n)! : ZMod (ℓ ^ ν)) ≠ 1) :
      ιℓ.symm ((tameTrace Q hN j p g).val x) • (z : V.forms κ) =
        ιℓ.symm ((tameTrace Q hN j 1 g).val x) • U z :=
    tameTrace_smul_eq_aevalHecke hQ hN ha P p g hψ hz hz_eigen
  exact weightedSum_mul_heckeAction_eq_of_eigen Q (shift := ((card n)! : ZMod (ℓ ^ ν))) (root := 1)
    (B := U) lineRep_mem (hB _) (f := fun s ↦ (f s : ℂ)) dict (by simp)

end OnePlace

end New.Patching.BaseLevel
end GRHReadable
end

theorem solution.{u_1} : type_of% @GRHReadable.New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace_oai.{u_1} := @GRHReadable.New.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_tameTrace_oai.{u_1}
