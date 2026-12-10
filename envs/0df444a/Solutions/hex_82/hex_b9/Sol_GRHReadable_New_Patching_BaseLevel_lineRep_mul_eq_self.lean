-- Prove2me | solution 1 for GRHReadable.New.Patching.BaseLevel.lineRep_mul_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:58:35.529745+00:00
-- url     : https://prove2.me/submissions/11542ba9-e0e9-416f-812e-6e8166f07353

import Mathlib
import Definitions.hex_84.hex_6e.Def_GRHReadableT156

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

end New.Patching.BaseLevel

end AuxPlaceOperators

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.HeckeDegrees
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SphericalExponents
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma weightedSum_apply (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) :
    weightedSum ρ c f = ∑ g : Γ, f (c g).toAdd • ρ g := rfl

/-- Left multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma mul_weightedSum (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    ρ g * weightedSum ρ c f = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  have shift (h : Γ) :
      ρ g * f (c h).toAdd • ρ h = f ((c (g * h)).toAdd - (c g).toAdd) • ρ (g * h) := by
    rw [map_mul c, map_mul ρ, toAdd_mul, add_sub_cancel_left, mul_smul_comm]
  rw [weightedSum_apply, weightedSum_apply, mul_sum]
  exact Fintype.sum_equiv (.mulLeft g) _ _ shift

end New.Patching

end Logarithms
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TiedTraces
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

end Parahoric

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/

end BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

/-- Let the auxiliary places be off the base level and `w = Q.place j`. The norm over the stabiliser
of a line in `GL_n(𝔽_w)` (acting by `lineRep`) with weight `f ∘ P.indLine` has values fixed by the
pro-unipotent Iwahori subgroup of `GL_n(E_w)`. -/
lemma weightedSum_indLine_mem_levelSpace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place) :
    ((weightedSum (D.lineRep Q j) P.indLine f).val y : V.forms κ) ∈
      levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori :=
  mem_levelSpace_proIwahori hQ fun k hk _ ↦ by
    change (D.lineRep Q j k * weightedSum (D.lineRep Q j) P.indLine f).1 y = _
    rw [mul_weightedSum]
    simp [hk]

variable {P : Q.LocalChoice j} {p : EllAdicIntegers[X]}
  {B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place}

/-- Let the auxiliary places be off the base level (`hQ`), let `P` be a local choice at
`w = Q.place j` for an index `j`, `p` a polynomial and `a` a character. Let `B f` be
`p(Ũ) = aevalHecke V κ P a p` after the norm over the stabiliser of the line in `GL_n(𝔽_w)` with
weight `f ∘ P.indLine` (`hB`). Then the stabiliser fixes the values of `B 1`. -/
lemma lineRep_mul_eq_self_oai (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (k : residueLineStabilizer (ResField (Q.place j)) (card n)) : D.lineRep Q j k * B 1 = B 1 := by
  obtain ⟨k₀, hk⟩ := k
  obtain ⟨g₀, rfl⟩ := reduceGL_surjective k₀
  have hg₀ : g₀.1 ∈ blockParahoric (min 1) := reduceGL_mem_residueLineStabilizer_iff.1 hk
  ext y : 3
  have norm_fixed : ((weightedSum (D.lineRep Q j) P.indLine 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    refine ⟨weightedSum_indLine_mem_levelSpace hQ P 1 y, fun g hg ↦ ?_⟩
    rw [localFormRep_apply_eq_lineRep hQ hg, ← Module.End.mul_apply, ← Subalgebra.coe_mul,
      mul_weightedSum]
    simp [Pi.one_def]
  -- `U` preserves the forms fixed by the parahoric subgroup, hence so does `p(Ũ)`.
  obtain ⟨-, B_fixed⟩ : ((B 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    rw [hB, aevalHecke, ← aeval_map_algebraMap ℂ]
    exact aeval_apply_smul_mem_of_le_comap norm_fixed _ _
      (parahoricEigenspace_mem_invtSubmodule (localFormRep V κ (Q.apart.star_ne j j)) P.v_ϖ
        (χ := 1))
  -- On forms, an element of the stabiliser acts through any of its lifts to the parahoric subgroup.
  simpa [← localFormRep_apply_eq_lineRep hQ hg₀] using B_fixed g₀ hg₀

end OnePlace

end New.Patching.BaseLevel
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Patching.BaseLevel.lineRep_mul_eq_self_oai := @GRHReadable.New.Patching.BaseLevel.lineRep_mul_eq_self_oai
