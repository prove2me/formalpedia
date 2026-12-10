-- Prove2me | solution 1 for GRHReadable.New.Filling.exists_isFillingData
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:53:35.203221+00:00
-- url     : https://prove2.me/submissions/90575041-0f8e-40e2-bd79-78a8590da158

import Mathlib
import Definitions.hex_c9.hex_ca.Def_GRHReadableT075
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-- A finite adele lies in `integralOff S` if and only if its components at the places outside `S`
have valuation at most `1`. -/
lemma mem_integralOff {x : 𝔸f E} :
    x ∈ integralOff S ↔ ∀ w : FinPlace E, w ∉ S → v (x w) ≤ 1 := by
  simp [integralOff, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]

lemma isOpen_integralOff : IsOpen (integralOff S : Set (𝔸f E)) :=
  AddSubgroup.isOpen_mono (H₁ := (Ô E).toAddSubgroup) (H₂ := (integralOff S).toAddSubgroup)
    (fun _ hx ↦ (mem_integralOff S).2 fun w _ ↦ mem_Ô.1 hx w) isOpen_Ô

@[simp]
lemma adeleOfLocal_mem_integralOff (x : LocProd S) : adeleOfLocal S x ∈ integralOff S :=
  (mem_integralOff S).2 fun w hw ↦ by simp [adeleOfLocal_apply, hw]

/-- Extension by zero is linear over the finite adeles, which act on `LocProd S` through the
projection `evalPlaces S`. -/
lemma adeleOfLocal_evalPlaces_mul (a : LocProd S) (b : 𝔸f E) :
    adeleOfLocal S (evalPlaces S b * a) = b * adeleOfLocal S a := by
  rw [← evalPlaces_adeleOfLocal S a, ← map_mul, adeleOfLocal_evalPlaces, adeleOfLocal_evalPlaces,
    mul_left_comm]

/-- A finite adele is integral at all places if and only if its projection to the places in `S` lies
in the ring of integers `O` of `LocProd S` and it is integral outside `S`. -/
lemma mem_Ô_iff {x : 𝔸f E} :
    x ∈ Ô E ↔ evalPlaces S x ∈ (O : Subring (LocProd S)) ∧ x ∈ integralOff S := by
  rw [mem_O_locProd, mem_integralOff, mem_Ô]
  refine ⟨fun hx ↦ ⟨fun w ↦ hx w, fun w _ ↦ hx w⟩, fun ⟨h_in, h_off⟩ w ↦ ?_⟩
  by_cases hw : w ∈ S
  exacts [h_in ⟨w, hw⟩, h_off w hw]

/-- The ring of integers `O` of `LocProd S` is the projection of the ring `Ô E` of integral finite
adeles. -/
lemma locProd_O_eq_map_evalPlaces : (O : Subring (LocProd S)) = (Ô E).map (evalPlaces S) := by
  ext x
  refine ⟨fun hx ↦ ⟨adeleOfLocal S x, by simpa [mem_Ô_iff S] using hx,
    evalPlaces_adeleOfLocal S x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ((mem_Ô_iff S).1 hy).left

/-! ### Zeta function and measure -/

/-- For a number field `E` and a finite set `S` of finite places of `E`, `LocProd S` is the product
of the completions `E_w` over the places `w` in `S`. The ideal zeta sum `∑ [R : I]⁻¹ ^ μ` (valued in
`[0, ∞]`) over the ideals `I` of finite index is at most as large for the ring of integers `R = O`
of `LocProd S` as for the integral finite adeles `R = Ô E`. -/
lemma idealZeta_locProd_le (μ : ℕ) : idealZeta (O : Subring (LocProd S)) μ ≤ idealZeta (Ô E) μ := by
  -- Pulling back along the surjection `f : Ô E → R` is injective on ideals and keeps the index.
  let R : Subring (LocProd S) := O
  let f : Ô E →+* R := (evalPlaces S).restrict (Ô E) R fun x hx ↦ ((mem_Ô_iff S).1 hx).left
  have hf : Surjective f := fun ⟨x, hx⟩ ↦
    let ⟨y, hy, hyx⟩ := (locProd_O_eq_map_evalPlaces S).le hx
    ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have index_comap (I : Ideal R) : (I.comap f).cardQuot = I.cardQuot :=
    I.toAddSubgroup.index_comap_of_surjective (f := f.toAddMonoidHom) hf
  let pull : {I : Ideal R // I.cardQuot ≠ 0} → {I : Ideal (Ô E) // I.cardQuot ≠ 0} :=
    Subtype.map (.comap f) fun I hI ↦ (index_comap I).trans_ne hI
  calc idealZeta R μ
    _ = ∑' I : {I : Ideal R // I.cardQuot ≠ 0}, ((pull I).val.cardQuot : ℝ≥0∞)⁻¹ ^ μ :=
      tsum_congr fun I ↦ by simp [pull, index_comap]
    _ ≤ idealZeta (Ô E) μ := tsum_comp_le_tsum_of_injective
      (Subtype.map_injective _ (Ideal.comap_injective_of_surjective f hf))
      fun I ↦ (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ μ

/-- Let `a` in the completion at `w` have norm greater than `1`, and let `0 < t`. The level set of
the `x` with `√(‖x‖⁻¹ - 1) ≥ t`, that is with `0 < ‖x‖ ≤ (1 + t ^ 2)⁻¹`, has volume at most
`(1 + t ^ 2)⁻¹ * ‖a‖`. -/
lemma volume_setOf_le_sqrt_inv_norm_sub_one_le {w : FinPlace E} {a : LocField w} (ha : 1 < ‖a‖)
    {t : ℝ} (ht : 0 < t) :
    volume {x : LocField w | t ≤ ‖√(‖x‖⁻¹ - 1)‖} ≤ .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) := by
  -- `d` has norm between `(1 + t ^ 2) / ‖a‖` and `1 + t ^ 2`, and multiplication by `d` maps the
  -- level set into `LocInt w`.
  obtain ⟨d, hd, hd_lt, hd_inv⟩ :
      ∃ d : LocField w, d ≠ 0 ∧ ‖d‖ < 1 + t ^ 2 ∧ ‖d‖⁻¹ ≤ (1 + t ^ 2)⁻¹ * ‖a‖ := by
    obtain ⟨d, hd, hd_lt, -, hd_inv⟩ :=
      rescale_to_shell ha (by positivity : 0 < 1 + t ^ 2) (one_ne_zero' (LocField w))
    exact ⟨d, hd, by simpa using hd_lt, by simpa using hd_inv⟩
  let u : (LocField w)ˣ := Units.mk0 d hd
  have h_subset : {x : LocField w | t ≤ ‖√(‖x‖⁻¹ - 1)‖} ⊆ u⁻¹ • (LocInt w : Set (LocField w)) := by
    intro x hx
    have hx_sq : t ^ 2 ≤ ‖x‖⁻¹ - 1 := by simpa [abs_of_nonneg, Real.le_sqrt' ht] using hx
    have hd_le : ‖d‖ ≤ ‖x‖⁻¹ := by linarith
    have h_norm : ‖d * x‖ ≤ 1 := by grw [norm_mul, hd_le, inv_mul_le_one]
    exact Set.mem_inv_smul_set_iff.2 (toNormedField.norm_le_one_iff.1 h_norm)
  calc volume {x : LocField w | t ≤ ‖√(‖x‖⁻¹ - 1)‖}
    _ ≤ volume (u⁻¹ • (LocInt w : Set (LocField w))) := measure_mono h_subset
    _ = .ofReal (genIndex u.val) := by
      simp [← distribHaarChar_mul, coe_nnreal_eq, ← genIndex_eq_inv_distribHaarChar]
    _ = .ofReal ‖d‖⁻¹ := by rw [genIndex_eq_inv_norm, Units.val_mk0]
    _ ≤ .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) := ofReal_le_ofReal hd_inv

/-- The function `1 + √(‖x‖⁻¹ - 1)` is locally integrable on the completion at `w`; note that `√`
vanishes on negative numbers, so the root is zero for `‖x‖ ≥ 1`. -/
lemma locallyIntegrable_one_add_sqrt_inv_norm_sub_one (w : FinPlace E) :
    LocallyIntegrable fun x : LocField w ↦ 1 + √(‖x‖⁻¹ - 1) := by
  -- Layer cake formula: the volume of the set where `√(‖x‖⁻¹ - 1) ≥ t` is at most
  -- `(1 + t ^ 2)⁻¹ * ‖a‖`, which is integrable in `t`.
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm (LocField w)
  suffices h_int : Integrable fun x : LocField w ↦ √(‖x‖⁻¹ - 1) from
    (locallyIntegrable_const 1).add h_int.locallyIntegrable
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  calc ∫⁻ x : LocField w, .ofReal ‖√(‖x‖⁻¹ - 1)‖
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), volume {x : LocField w | t ≤ ‖√(‖x‖⁻¹ - 1)‖} :=
      lintegral_eq_lintegral_meas_le _ (.of_forall fun x ↦ norm_nonneg _) (by fun_prop)
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), .ofReal ((1 + t ^ 2)⁻¹ * ‖a‖) :=
      setLIntegral_mono' measurableSet_Ioi fun t ht ↦ volume_setOf_le_sqrt_inv_norm_sub_one_le ha ht
    _ < ∞ := (integrable_inv_one_add_sq.mul_const ‖a‖).restrict.lintegral_lt_top

/-! ### The generalized index and the product formula -/

/-- The generalized index `genIndex x` of `x` in the product of the completions at `S` (the inverse
of the factor by which `x` scales Haar measure) is the inverse of the product of the local norms of
`x`. Both sides are `0` if a component of `x` is zero. -/
lemma genIndex_eq_inv_prod_norm (x : LocProd S) : genIndex x = (∏ w : S, ‖x w‖)⁻¹ := by
  by_cases hx : IsUnit x
  · -- Both sides are the factor by which `u⁻¹` scales the volume of `∏ w, LocInt w`.
    obtain ⟨u, rfl⟩ := hx
    let B : ∀ w : S, Set (LocField w.val) := fun w ↦ LocInt w.val
    have h_scale : u⁻¹ • Set.univ.pi B = Set.univ.pi fun w : S ↦ MulEquiv.piUnits u⁻¹ w • B w :=
      Set.piMap_image_univ_pi (fun w x ↦ MulEquiv.piUnits u⁻¹ w • x) B
    calc genIndex u.val
      _ = (volume (u⁻¹ • Set.univ.pi B)).toReal := by
        simp [B, ← distribHaarChar_mul, volume_pi_pi, ← genIndex_eq_inv_distribHaarChar]
      _ = ∏ w : S, genIndex (MulEquiv.piUnits u w).val := by
        simp [h_scale, B, ← distribHaarChar_mul, volume_pi_pi, ← genIndex_eq_inv_distribHaarChar]
      _ = (∏ w : S, ‖u.val w‖)⁻¹ := (prod_congr rfl fun w _ ↦
        genIndex_eq_inv_norm (MulEquiv.piUnits u w)).trans (Finset.prod_inv_distrib _)
  · -- A non-unit has a zero component, and both sides vanish.
    obtain ⟨w, hw⟩ : ∃ w : S, x w = 0 := by simpa [Pi.isUnit_iff] using hx
    rw [genIndex.map_nonunit hx,
      prod_eq_zero (f := fun w : S ↦ ‖x w‖) (mem_univ w) (norm_eq_zero.2 hw), _root_.inv_zero]

/-! ### The involution -/

variable [IsCMField E] [S.StarStable]

-- `O` is the image of `Ô E` under `evalPlaces S`, which commutes with `star`; the witnesses for
-- `Ô E` project to witnesses for `O`.
instance instIsAdelicLocProdOOfHasPrimitiveRoot5040 [HasPrimitiveRoot5040 E] : IsAdelic (O : Subring (LocProd S)) where
  isOpen_isCompact := ⟨isOpen_O, isCompact_O⟩
  isValuationPair := SemilocalField.isValuationPair
  star_mem := by
    rw [locProd_O_eq_map_evalPlaces]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, IsStarStable.star_mem ha, (star_evalPlaces S a).symm⟩
  exists_skew_unit := by
    obtain ⟨i, hi, τ, hτ, hi_sq, hi_star, hτ_trace⟩ := (isAdelic_Ô (E := E)).exists_skew_unit
    exact ⟨evalPlaces S i, ((mem_Ô_iff S).1 hi).left, evalPlaces S τ, ((mem_Ô_iff S).1 hτ).left,
      by rw [← map_neg, ← map_mul, hi_sq, map_one], by rw [star_evalPlaces, hi_star, map_neg],
      by rw [star_evalPlaces, ← map_add, hτ_trace, map_one]⟩
  exists_norm_neg_one := by
    obtain ⟨c, hc, hc_norm⟩ := (isAdelic_Ô (E := E)).exists_norm_neg_one
    exact ⟨evalPlaces S c, ((mem_Ô_iff S).1 hc).left,
      by rw [star_evalPlaces, ← map_mul, hc_norm, map_neg, map_one]⟩

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-! ### Conjugation and projections -/

/-! ### Leading minors of the products of the frame vectors -/

/-! ### Action on coordinates of vectors -/

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

export Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

/-- Let `h` and `h'` lie in `H`. If `u * (h * y)` and `u' * (h' * y)` lie in the congruence subgroup
`K(g)` (`New.unitaryLevel`) for some `u` and `u'` in `𝖴`, then so does `h' / h`. So the `h` in `H`
with `h * y` in `𝖴 K(g)` lie in one right coset of `H ∩ K(g)`. -/
lemma div_mem_unitaryLevel_of_besselU_mul {h h' u u' y : T.G} (hh : h ∈ T.besselH)
    (hh' : h' ∈ T.besselH) (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (h_level : u * (h * y) ∈ unitaryLevel Q g T.splitGram)
    (h_level' : u' * (h' * y) ∈ unitaryLevel Q g T.splitGram) :
    h' / h ∈ unitaryLevel Q g T.splitGram := by
  -- `H` normalises `𝖴`, so the quotient of the two elements of `K(g)` lies in `𝖴 (h' / h)`.
  have h_div : h' / h ∈ T.besselH := div_mem hh' hh
  have h_conj : h' / h * u⁻¹ * (h' / h)⁻¹ ∈ T.besselU :=
    (besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup h_div) u⁻¹).1
      (inv_mem hu)
  have h_eq : u' * (h' / h * u⁻¹ * (h' / h)⁻¹) * (h' / h) = u' * (h' * y) / (u * (h * y)) := by
    simp [div_eq_mul_inv, mul_assoc]
  exact mem_unitaryLevel_of_besselU_mul (mul_mem hu' h_conj) h_div
    (by simpa only [h_eq] using div_mem h_level' h_level)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.FinitePlaceDensity
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAdelicLocProdOOfHasPrimitiveRoot5040 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Adelic.Adeles.Basic` and
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The matrix of `topEichler` is `topEichlerMatrix`. -/
lemma coe_topEichler : (topEichler hu_dual hu_last e).val.val = topEichlerMatrix T u e := rfl

/-- If the entries of `e` of floor below `𝔰.ϱ` vanish, the scaled Eichler map along `u` attached to
`e` fixes every basis vector of floor below `𝔰.ϱ`. -/
lemma topEichler_mem_floorGroup (he : ∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) :
    topEichler hu_dual hu_last e ∈ T.floorGroup 𝔰.ϱ := by
  -- The basis vectors of floor below `𝔰.ϱ` are orthogonal to `e - z` and to `u`, so they are fixed.
  simp +contextual [mem_floorGroup, coe_topEichler, topEichlerMatrix, hu_dual, vecMulVec_apply, he]

/-- The scaled Eichler map takes `e` to `z` if `e` has the norm of `z` and its coordinate at `z` is
a unit. -/
lemma orbitPoint_topEichler (h_norm : star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z)
    (h_unit : IsUnit (e (𝔰.besselFrame 𝔰.top))) :
    orbitPoint 𝔰.top (topEichler hu_dual hu_last e) = e := by
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by simp [dotProduct_mulVec, hu_dual]
  -- Put `v = e - z`. As `h(e, e) = h(z, z)`, the coefficient of `u` in the image of `e` cancels,
  -- and `e` goes to `e - v = z`.
  refine orbitPoint_eq_iff.2 ?_
  have norm_z : star (Pi.single 𝔰.z 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ Pi.single 𝔰.z 1 =
      T.splitGram 𝔰.z 𝔰.z := by simp
  -- The rules that would evaluate `h(·, z)` (`mulVec_single`, `Pi.star_single`) are switched off.
  have h_image : topEichlerMatrix T u e *ᵥ e =
      e + inverse (e 𝔰.z) • e 𝔰.z • (Pi.single 𝔰.z 1 - e) := by
    simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul, pair_left,
      -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec, h_norm, norm_z]
    module
  simp [coe_topEichler, h_image, smul_smul, inverse_mul_cancel _ (by simpa using h_unit)]

/-- The scaled Eichler map depends measurably on `e`. -/
lemma measurable_topEichler : Measurable (topEichler hu_dual hu_last) := by
  refine measurable_unitary_of_coe ?_
  simp only [coe_topEichler, topEichlerMatrix]
  fun_prop

end Eichler

/-! ### Cosets of congruence subgroups -/

omit [IsHermitianUnit T.splitGram] in
lemma measurableSet_unitaryLevel {g : Aˣ} :
    MeasurableSet (unitaryLevel integers g T.splitGram : Set T.G) :=
  unitaryLevel_open_compact.1.measurableSet

end IntegralPlace

/-! ### Fourier inversion for local densities -/

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.StandardLevel
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAdelicLocProdOOfHasPrimitiveRoot5040 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data and gauges at a finite place from the lattice of integral vectors

The estimates on the tower of unitary groups are proved for an abstract place `A` (a
`New.Floors.Place`) with a place datum (`New.Floors.PlaceData`) and a gauge (`New.Floors.Gauge`).
This file supplies these data at a finite place `New.Floors.IntegralPlace`, whose ring of integers
is `integers`, from the lattice of integral vectors. A finite place in this sense may be a finite
set of finite places read as one ring.

* `New.Floors.IntegralPlace.IsLatticeData`, `New.Floors.IntegralPlace.exists_isLatticeData`: the
  lattice datum, and its existence.
* `New.Floors.IntegralPlace.IsLargeLatticeData`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: such a datum with rank bounds, a character
  trivial on traces and a unimodular group, and its gauges.
* `New.Floors.IntegralPlace.IsLargeLatticeData.heisenbergMeasure_eq_floorModulus`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.ascConv_mconv_unitaryLevel_coset`: masses of the
  congruence subgroup `K(g)` and its cosets.
* `New.Floors.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.le_partialGroupMeasure_boxSet`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure`: bounds for the mass of
  the group of integral isometries, and the fact that `F.groupMeasure` is a Haar measure.

The form `h` has Gram matrix `T.splitGram`: `ϱ` hyperbolic planes and a middle block `T`. The number
`ϱ` comes from the shape `𝔰`. `New.unitaryLevel integers g J` is the congruence subgroup `K(g)` of
the unitary group (integral elements congruent to `1` modulo `g`), `P.modulus u` is the factor by
which a unit `u` scales the volume, and `z` is the last vector of the frame e_0, …, e_(ϱ-1), z.

Notions from other files:
* `New.latticeMiddleGram`: The Gram matrix of X₀ ⊕ Az in the basis x_i (i ≠ k₀), v, z, where
  v = x_{k₀}/p̄ + z/N and N = p p̄.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Floors.HyperbolicBasis`: A basis of the middle block made of a first hyperbolic pair, `m`
  more pairs and an orthonormal part indexed by `ι`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselH`: The block upper unitriangular isometries, and
  the isometries that fix all basis vectors outside X₀.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.FloorGroups _root_.Pointwise _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.Finset _root_.Finset

/-! ### The vector `x - (π π̄)⁻¹ t z` in the lattice basis -/

/-! ### The lattice datum of integral vectors -/

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

/-- For a unit `g` of the finite place `A`, the set `P.congruentPairs 𝔰 g` of the pairs (ω₁, ω₂)
with ω₁ and g⁻¹ (ω₁ - ω₂) integral is open, contains 0 and has compact closure. -/
lemma IntegralPlace.isOpen_congruentPairs_and_isCompact_closure :
    IsOpen (P.congruentPairs 𝔰 g) ∧ 0 ∈ P.congruentPairs 𝔰 g ∧
      IsCompact (closure (P.congruentPairs 𝔰 g)) := by
  obtain ⟨h_open, h_compact, -⟩ := isOpen_isCompact_volume_intVectors (A := A) (ι := 𝔰.BesselIndex)
  refine ⟨.inter (h_open.preimage continuous_fst) (h_open.preimage (by fun_prop)), by simp, ?_⟩
  -- The set lies in the image of the pairs of integral vectors under (ω, δ) ↦ (ω, ω - g δ).
  have h_image : IsCompact ((fun ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) ↦
      (ω.1, ω.1 - g.val • ω.2)) ''
        (intVectors P.integers 𝔰.BesselIndex ×ˢ intVectors P.integers 𝔰.BesselIndex)) :=
    (h_compact.prod h_compact).image (by fun_prop)
  exact h_image.closure_of_subset fun ω hω ↦ ⟨(ω.1, g⁻¹.val • (ω.1 - ω.2)), hω, by simp [smul_smul]⟩

omit [IsHermitianUnit T.splitGram] in
/-- Let `T.G` be the unitary group of the form with middle block `T` over the finite place `A`, and
K = `unitaryLevel integers 1 T.splitGram` its subgroup of isometries over the ring of integers.
Let H = `T.besselH` be the fixer of the basis vectors outside `𝔰.κ`, and 𝖴 = `T.besselU` the group
of block upper unitriangular isometries. There is an s-finite measure on `T.G`, carried by H and
invariant under right translation by H, that gives K mass `1` and, for every `y`, gives the set
𝖴 K y⁻¹ mass at most `1`. -/
lemma IntegralPlace.exists_right_invariant_measure_besselH :
    ∃ η : Measure T.G,
      SFinite η ∧
      η (unitaryLevel integers 1 T.splitGram) = 1 ∧
      (∀ᵐ x : T.G ∂η, x ∈ T.besselH) ∧
      (∀ s ∈ T.besselH, η ∗ₘ dirac s = η) ∧
      ∀ y : T.G, η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ unitaryLevel integers 1 T.splitGram} ≤
        1 := by
  -- `ν` is the right Haar measure on the closed subgroup `H` with ν (H ∩ K) = 1, and `η` its
  -- image in the whole group
  let K : Subgroup (U T.splitGram) := unitaryLevel integers 1 T.splitGram
  let H : Subgroup T.G := T.besselH
  have h_closed : IsClosed (H : Set T.G) := isClosed_of_entries_eq_one mem_floorGroup
  have h_emb : MeasurableEmbedding (Subtype.val : H → T.G) :=
    .subtype_coe h_closed.measurableSet
  have h_open : IsOpen (K : Set T.G)⁻¹ := IsOpen.inv unitaryLevel_open_compact.1
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Subtype.val ⁻¹' (K : Set T.G)⁻¹, unitaryLevel_open_compact.2.inv.preimage_val h_closed⟩,
      1, by rw [h_open.preimage_val.interior_eq]; simp⟩
  let ν : Measure H := (haarMeasure K₀).inv
  let η : Measure T.G := ν.map Subtype.val
  have η_apply (S : Set T.G) : η S = ν (Subtype.val ⁻¹' S) := h_emb.map_apply ν S
  have η_box : η K = 1 :=
    calc η K = haarMeasure K₀ (Subtype.val ⁻¹' (K : Set T.G))⁻¹ := by rw [η_apply, inv_apply]
      _ = 1 := haarMeasure_self
  have η_right (s : T.G) (hs : s ∈ H) : η ∗ₘ dirac s = η := by
    have h_pres : MeasurePreserving (· * s) η η :=
      (h_emb.measurable.measurePreserving ν).of_semiconj (measurePreserving_mul_right ν ⟨s, hs⟩)
        (fun _ ↦ rfl) (by fun_prop)
    rw [mconv_dirac, h_pres.map_eq]
  -- the `h` in H with `h y ∈ besselU · K` lie in one right coset of H ∩ K
  have η_le (y : T.G) : η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ K} ≤ 1 := by
    rw [← η_box, η_apply, η_apply]
    exact measure_le_of_div_mem fun h ⟨u, hu, huh⟩ ↦ ⟨h, fun k ⟨w, hw, hwk⟩ ↦
      div_mem_unitaryLevel_of_besselU_mul h.prop k.prop hu hw huh hwk⟩
  exact ⟨η, inferInstance, η_box, h_emb.ae_map_iff.mpr (by simp), η_right, η_le⟩

/-- Let `N` in `P.integers` be self-conjugate and let the rank `𝔰.k` of X₀ be `|ι| + 2 m + 1`. Then
the middle block `latticeMiddleGram 𝔰 N` has an integral hyperbolic basis in which the coordinate
at z (the index `inr ()`) of a vector is its coefficient at the second vector `inl 1` of the first
pair. -/
lemma IntegralPlace.exists_isIntMatrix_hyperbolicBasis {N : A} (hN : N ∈ P.integers)
    (hN_star : star N = N) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ B : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m,
      IsIntMatrix P.integers B.basisMatrix ∧ B.basisMatrix (inr ()) = Pi.single (inl 1) 1 := by
  -- `E` makes the plane of `𝔰.k₀` and z hyperbolic, turns `2 * m` orthonormal vectors into `m`
  -- hyperbolic pairs by means of `c` with `star c * c = -1`, and keeps the others.
  obtain ⟨c, hc, hc_norm⟩ : ∃ c ∈ P.integers, star c * c = -1 := P.isAdelic.exists_norm_neg_one
  have f : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.element * c) • 1))
  let E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
    inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (f i)) *
      fromBlocks !![-1, -N * P.element; 0, 1] 0 0 C
  have E_int : IsIntMatrix P.integers E :=
    .mul (by simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]) (by
      simp [C, hc, hN, IsIntMatrix, data_normalised, mul_mem, Matrix.one_apply, ite_mem,
        IsStarStable.star_mem])
  have E_form : Eᴴ * latticeMiddleGram 𝔰 N * E = planeSumGram (hyperbolicGram (Fin m) 1) := by
    have h_ne (i : SplitIndex m ι) : (f i : 𝔰.κ) ≠ 𝔰.k₀ := (f i).prop.symm
    have h_trace : P.element + star P.element = 1 := P.element_add_star
    rw [gram_mul, gram_inclMatrix]
    -- each entry reduces to `hc_norm`, `h_trace` or `hN_star`
    simp [← Matrix.ext_iff, Matrix.mul_apply, C, latticeMiddleGram, diagonal, h_ne,
      Subtype.val_inj, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_assoc, mul_add, mul_sum,
      sum_add_distrib, Matrix.one_apply]
    grind
  obtain ⟨V, hV, hV_eq⟩ : ∃ V ∈ intGL 𝔰.MiddleIndex P.integers, V.val = latticeMiddleGram 𝔰 N :=
    (isUnimodular_latticeMiddleGram 𝔰 ⟨hN, hN_star⟩).2
  have h_det : P.modulus (latticeMiddleGram 𝔰 N).det = 1 := by rw [← hV_eq, modulus_det_eq_one hV]
  refine ⟨⟨E, E_form, by lia, h_det⟩, E_int, ?_⟩
  simp [E, funext_iff, Matrix.mul_apply, inclMatrix, Matrix.one_apply]

omit [IsHermitianUnit T.splitGram] in
/-- If a hyperbolic basis of the middle block is integral, so is the basis of each floor. -/
lemma IntegralPlace.isIntMatrix_floorBasis {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix) (b : Fin 𝔰.n) :
      IsIntMatrix P.integers (B.floorBasis b) := by
  refine .mul (.mul ?_ ?_) ?_
  · simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]
  · simp [IsIntMatrix, hB _, diagonal, ite_mem]
  · simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]

omit [IsHermitianUnit T.splitGram] in
/-- A combination of the columns of `B.floorBasis b`, the basis of the space of the floor `b`,
vanishes at every basis index whose floor (`floorOf`) is below `b`. -/
lemma HyperbolicBasis.floorBasis_mulVec_eq_zero (B : HyperbolicBasis ι T m) {b : Fin 𝔰.n}
    (v : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) {i : 𝔰.BesselIndex}
    (hi : floorOf i < b) : (B.floorBasis b *ᵥ v) i = 0 := by
  have hb : (b : ℕ) < 𝔰.ϱ + 1 := b.is_lt
  -- the columns of `floorBasis b` involve only basis indices of floor at least `b`
  simp only [floorBasis, ← mulVec_mulVec]
  refine sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (one_apply_ne ?_) _
  rintro rfl
  rcases j with (j | j) | ⟨j, hj⟩ | ⟨j, hj⟩
  · -- an index of X₀ has floor `ϱ + 1`
    exact absurd (hi.trans hb) (lt_irrefl (𝔰.ϱ + 1))
  · -- the index of z has floor `ϱ`
    exact absurd hb (Nat.not_lt.2 hi)
  · exact absurd hi (Nat.not_lt.2 hj)
  · exact absurd hi (Nat.not_lt.2 hj)

omit [DecidableEq ι] in
/-- An integral form `J` takes values in `P.integers` on integral vectors. -/
lemma IntegralPlace.star_dotProduct_mulVec_mem_integers {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : star v ⬝ᵥ J *ᵥ w ∈ P.integers :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hv i)) (hJ.mulVec hw i)

omit [DecidableEq ι] in
/-- For an integral form `J` and integral vectors `v` and `w`, the matrix of the rank one map
`y ↦ h(w, y) v` is integral, where `h` is the form of `J`. -/
lemma IntegralPlace.isIntMatrix_vecMulVec_star_vecMul {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : IsIntMatrix P.integers (vecMulVec v (star w ᵥ* J)) :=
  fun i j ↦ mul_mem (hv i)
    (sum_mem fun k _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hw k)) (hJ k j))

omit [DecidableEq ι] in
/-- The flat chart `flatChart J β` of the quadric `h(v, v) = δ⁻¹ β` in a hyperbolic plane plus an
integral form `J`, with integral parameter `β`, maps `((t, w), a)` to an integral vector if `t` is a
unit of `P.integers` and `w` and `a` are integral. -/
lemma IntegralPlace.flatChart_mem_intVectors {J : Matrix ι ι A} (hJ : IsIntMatrix P.integers J)
    {β a : skewAdjoint A} (hβ : (β : A) ∈ P.integers) (ha : (a : A) ∈ P.integers)
    {t : Aˣ} (ht : t.val ∈ P.integers) (ht_inv : t⁻¹.val ∈ P.integers)
    {w : ι → A} (hw : w ∈ intVectors P.integers ι) :
    flatChart J β ((t, w), a) ∈ intVectors P.integers (Fin 2 ⊕ ι) := by
  obtain ⟨h_element, -, h_skew_inv, -⟩ := data_normalised (A := A)
  have h_norm : P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w ∈ P.integers :=
    sub_mem (mul_mem h_skew_inv hβ) (star_dotProduct_mulVec_mem_integers hJ hw hw)
  have h_inv : Ring.inverse (star t.val) ∈ P.integers := by
    simpa using isAdelic.toIsStarStable.star_mem ht_inv
  have h_first : Ring.inverse (star t.val) * P.element *
      (P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w) + t * a ∈ P.integers :=
    add_mem (mul_mem (mul_mem h_inv h_element) h_norm) (mul_mem ht ha)
  rintro (i | i)
  · fin_cases i
    · exact h_first
    · exact ht
  · exact hw i


/-- Let `T.splitGram` be unimodular over `P.integers`. Let `u` be an integral vector with
`star u ᵥ* T.splitGram` equal to the dual of the last frame vector z, and with z-coordinate `0`. Let
`e` be integral with z-coordinate `r`, a unit of `P.integers`. Then the scaled Eichler map along `u`
attached to `e` lies in `unitaryLevel P.integers 1 T.splitGram`, the group of integral
isometries. -/
lemma IntegralPlace.topEichler_mem_unitaryLevel_one (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {e : 𝔰.BesselIndex → A}
    (he : e ∈ intVectors P.integers 𝔰.BesselIndex) {r : Aˣ} (hr_inv : r⁻¹.val ∈ P.integers)
    (he_last : e 𝔰.z = r) :
    topEichler hu_dual hu_last e ∈ unitaryLevel P.integers 1 T.splitGram := by
  -- The map is `1 + r⁻¹ (r u h(v, ·) - (v + s u) h(u, ·))` with `r⁻¹`, `v` and `s` integral.
  let z : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame 𝔰.top) 1
  let s : A := star (e - z) ⬝ᵥ T.splitGram *ᵥ e -
    P.element * (star e ⬝ᵥ T.splitGram *ᵥ e - star z ⬝ᵥ T.splitGram *ᵥ z)
  have hJ : IsIntMatrix P.integers T.splitGram := hT.isIntMatrix
  have hz : z ∈ intVectors P.integers 𝔰.BesselIndex := single_mem_intVectors _
  have hv : e - z ∈ intVectors P.integers 𝔰.BesselIndex := sub_mem he hz
  have hs : s ∈ P.integers :=
    sub_mem (star_dotProduct_mulVec_mem_integers hJ hv he) (mul_mem data_normalised.1
      (sub_mem (star_dotProduct_mulVec_mem_integers hJ he he)
        (star_dotProduct_mulVec_mem_integers hJ hz hz)))
  have hru : e 𝔰.z • u ∈ intVectors P.integers 𝔰.BesselIndex := fun i ↦ mul_mem (he 𝔰.z) (hu i)
  have hvs : e - z + s • u ∈ intVectors P.integers 𝔰.BesselIndex :=
    fun i ↦ add_mem (hv i) (mul_mem hs (hu i))
  have h_inv : Ring.inverse (e 𝔰.z) ∈ P.integers := by rwa [he_last, Ring.inverse_unit]
  have h_int : IsIntMatrix P.integers (Ring.inverse (e 𝔰.z) •
      (vecMulVec (e 𝔰.z • u) (star (e - z) ᵥ* T.splitGram) -
        vecMulVec (e - z + s • u) (star u ᵥ* T.splitGram))) :=
    .smul h_inv (.sub (isIntMatrix_vecMulVec_star_vecMul hJ hru hv)
      (isIntMatrix_vecMulVec_star_vecMul hJ hvs hu))
  refine hT.mem_unitaryLevel (one_mem _) ?_
  rw [inv_one, one_smul, coe_topEichler, topEichlerMatrix, add_sub_cancel_left]
  have h_last : e (𝔰.besselFrame 𝔰.top) = e 𝔰.z := by simp
  rw [h_last]
  exact h_int

/-- Let the form be unimodular, let `u` be an integral isotropic vector dual to the last frame
vector z, and let `B` be an integral hyperbolic basis in which the z-coordinate is the coefficient
at the second vector of the first pair. Then there is a measure `θ` on the group of the top floor
(`T.floorGroup 𝔰.ϱ`) that `orbitPoint`, the map `σ ↦ σ⁻¹ z`, carries to the measure
`B.floorQuadricMeasure` of the top quadric, and that gives the group of integral isometries mass at
least the volume of `P.intUnits`, the set of units of the ring of integers. -/
lemma IntegralPlace.exists_measure_floorGroup_top (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    ∃ θ : Measure T.G,
      SFinite θ ∧
      (∀ᵐ x : T.G ∂θ, x ∈ T.floorGroup 𝔰.ϱ) ∧
      θ.map (orbitPoint 𝔰.top) = B.floorQuadricMeasure 𝔰.top ∧
      volume P.intUnits ≤ θ (unitaryLevel P.integers 1 T.splitGram) := by
  -- `θ` is the image of the chart measure under the Eichler maps `Φ p` attached to the points
  -- `φ p` of the quadric through z
  let J : Matrix (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m)
      (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m) A := hyperbolicGram (FloorPairs 𝔰.top m) 1
  let β : skewAdjoint A :=
    P.skewUnitMul (T.splitGram (𝔰.besselFrame 𝔰.top) (𝔰.besselFrame 𝔰.top))
  let φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) :
      𝔰.BesselIndex → A := B.floorBasis 𝔰.top *ᵥ flatChart J β p
  let Φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) : T.G :=
    topEichler hu_dual hu_last (φ p)
  have φ_last (t : A) (w) (a : skewAdjoint A) : φ ((t, w), a) 𝔰.z = t := by
    simp [φ, Matrix.mul_apply, mulVec, dotProduct, HyperbolicBasis.floorBasis, inclMatrix,
      flatChart, Matrix.one_apply, hB_last]
  have Φ_meas : Measurable Φ := (measurable_topEichler hu_dual hu_last).comp (by fun_prop)
  have Φ_orbit (t : A) (w) (a : skewAdjoint A) (ht : IsUnit t) :
      orbitPoint 𝔰.top (Φ ((t, w), a)) = φ ((t, w), a) := by
    have hJ : Jᴴ = J := by
      simp [J, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
    refine orbitPoint_topEichler hu_dual hu_last ?_ (by simpa [φ_last])
    rw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, B.gram_floorBasis,
      form_flatChart hJ ht]
    simp [β]
  -- integral parameters whose first coordinate is a unit of `integers` give integral isometries
  have Φ_box : (intUnits ×ˢ SetLike.coe (intVectors P.integers _)) ×ˢ
      {a : skewAdjoint A | a.val ∈ P.integers} ⊆ Φ ⁻¹' unitaryLevel P.integers 1 T.splitGram := by
    rintro ⟨⟨_, w⟩, a⟩ ⟨⟨⟨ht, t, ht_inv, rfl⟩, hw⟩, ha⟩
    have hJ : IsIntMatrix P.integers J := by simp [J, IsIntMatrix, Matrix.one_apply, ite_mem]
    obtain ⟨-, h_skew, -⟩ := data_normalised (A := A)
    have hβ : (β : A) ∈ P.integers := mul_mem h_skew (hT.isIntMatrix _ _)
    have φ_int : φ ((t, w), a) ∈ intVectors P.integers 𝔰.BesselIndex :=
      (isIntMatrix_floorBasis hB _).mulVec (flatChart_mem_intVectors hJ hβ ha ht ht_inv hw)
    exact topEichler_mem_unitaryLevel_one hT hu hu_dual hu_last φ_int ht_inv (φ_last t w a)
  refine ⟨(volume.prod P.skewMeasure).map Φ, inferInstance, ?_, ?_, ?_⟩
  · refine (ae_map_iff Φ_meas.aemeasurable measurableSet_floorGroup).2 (.of_forall fun p ↦ ?_)
    exact topEichler_mem_floorGroup hu_dual hu_last fun i hi ↦ B.floorBasis_mulVec_eq_zero _ hi
  · have h_chart : B.floorQuadricMeasure 𝔰.top = (volume.prod P.skewMeasure).map φ :=
      Measure.map_map (by fun_prop) (by fun_prop)
    rw [Measure.map_map (by fun_prop) Φ_meas, h_chart]
    -- the first coordinate is almost always a unit
    refine map_congr ?_
    filter_upwards [quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)]
      with ⟨⟨t, w⟩, a⟩ ht using Φ_orbit t w a ht
  · grw [← le_map_apply Φ_meas.aemeasurable, ← Φ_box]
    simp [volume_eq_prod, isOpen_isCompact_volume_intVectors, data_normalised]


/-- At the finite place `P`, let `N` be in `P.integers` with `star N = N`, let `g` be a unit of `A`
in `P.integers` with `star g = g`, and let the rank `𝔰.k` of X₀ be `|ι| + 2 m + 1`. Then the matrix
`latticeMiddleGram 𝔰 N` has a place datum `F : PlaceData ι (latticeMiddleGram 𝔰 N) m` with
`P.IsLatticeData F` and `F.levelUnit = g`. -/
theorem IntegralPlace.exists_isLatticeData {N : A}
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram] (hN : N ∈ integers ∧ star N = N)
    (hg : g.val ∈ integers ∧ star g.val = g) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    ∃ F : PlaceData ι (latticeMiddleGram 𝔰 N) m, P.IsLatticeData F ∧ F.levelUnit = g := by
  let T : 𝔰.Form A := latticeMiddleGram 𝔰 N
  let K : Subgroup T.G := unitaryLevel integers 1 T.splitGram
  have h_unimod : IsUnimodular integers T.splitGram :=
    (isUnimodular_latticeMiddleGram 𝔰 hN).splitGram
  -- pairing with `x` reads the coordinate at z
  let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  have hx : x ∈ intVectors integers 𝔰.BesselIndex := fun i ↦ by simp [x, Pi.single_apply, ite_mem]
  have hx_dual : star x ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 := by
    simp [x, T, splitGram, latticeMiddleGram, diagonal, funext_iff]
  have hx_last : x (𝔰.besselFrame 𝔰.top) = 0 := by simp [x]
  obtain ⟨B, hB, hB_last⟩ := exists_isIntMatrix_hyperbolicBasis hN.1 hN.2 hm
  obtain ⟨θ, _, θ_mem, θ_map, θ_box⟩ :=
    exists_measure_floorGroup_top h_unimod hx hx_dual hx_last hB hB_last
  obtain ⟨η, _, η_box, η_spec⟩ := exists_right_invariant_measure_besselH (T := T)
  let F : PlaceData ι T m :=
    { B with
      topFloorMeasure := θ
      measureH := η
      levelUnit := g
      closePairs := P.congruentPairs 𝔰 g
      boxSet := K
      positions := {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * unitaryLevel integers g T.splitGram
      neZero_measureH := ⟨fun h ↦ by simp [h] at η_box⟩
      topFloorMeasure_mem_and_map_eq := ⟨θ_mem, θ_map⟩
      measureH_mem_and_invariant_and_le_one := η_spec
      star_levelUnit := hg.2
      isOpen_closePairs_and_zero_mem_and_isCompact_closure :=
        isOpen_congruentPairs_and_isCompact_closure
      isCompact_boxSet_and_measurableSet_positions :=
                                            ⟨unitaryLevel_open_compact.2,
                                              unitaryLevel_open_compact.1.mul_left.measurableSet⟩ }
  exact ⟨F, ⟨⟨h_unimod, hB, hg⟩, ⟨θ_box, rfl, η_box, rfl, rfl⟩, x, hx_dual, hx_last⟩, rfl⟩

/-! ### Large lattice data: gauges and masses -/

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.FillingLevel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The place and level of a set of primes, orbit sums and the set of entries

This file sets up the local theory at a finite set `T` of finite places, stable under conjugation.
It defines the projection `New.Filling.toPlaces` of the finite adelic unitary group to `T` and the
condition `New.Filling.IsIntegralOff` of being integral off `T`. It also defines the orbit sums
`New.Filling.cosetAmplitude`, the finite set `New.Filling.entrySet` of entries and the condition
`New.Filling.IsFillingData`. It shows that the product `New.LocProd T` of the completions at `T` is
a finite place that carries such a datum.

## Main definitions and results

* `New.Filling.exists_isIntegralOff_toPlaces_eq`: every point of the unitary group at `T` is the
  projection of a finite adelic point that is integral off `T`.
* `New.Filling.exists_isFillingData`: `New.LocProd T` is a finite place (`New.Floors.IntegralPlace`)
  with a place datum satisfying `New.Filling.IsFillingData`.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums, the set of entries and the projection to `T` -/

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

/-- Every element `y` of the unitary group over the completions at `T` is the projection of a finite
adelic element `x` that is integral off `T`. Moreover, `x` lies in the unipotent group
`New.Shape.Form.besselU` if `y` does. It lies in `New.Shape.Form.besselH` if `y` does. -/
theorem exists_isIntegralOff_toPlaces_eq (y : U (S.latticeMiddle (LocProd T)).splitGram) :
    ∃ x : U (S.latticeMiddle (𝔸f E)).splitGram,
      S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
      (y ∈ besselU → x ∈ besselU) ∧
      (y ∈ besselH → x ∈ besselH) := by
  -- The lift of `y` is `1 + φ (y - 1)`, where `φ` extends each entry by zero.
  let φ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) →ₙ+*
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) :=
    { toFun M := M.map (adeleOfLocal T)
      map_mul' := by simp
      map_zero' := by simp
      map_add' := Matrix.map_add _ (map_add _) }
  have hφ (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) (i j : 𝔰.BesselIndex) :
      φ M i j = adeleOfLocal T (M i j) := rfl
  let f : GL 𝔰.BesselIndex (LocProd T) →* GL 𝔰.BesselIndex (𝔸f E) := unitsMapNonUnital φ
  have hf (g : GL 𝔰.BesselIndex (LocProd T)) (i j : 𝔰.BesselIndex) :
      (f g).val i j = (1 : Matrix _ _ (𝔸f E)) i j +
        adeleOfLocal T (g.val i j - (1 : Matrix _ _ (LocProd T)) i j) := rfl
  have h_unitary : f y ∈ S.GFin := by
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
    have h_left (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) :
        φ (J.map (evalPlaces T) * M) = J * φ M := by
      ext i j : 1
      simp only [hφ, mul_apply, _root_.map_sum, Matrix.map_apply, adeleOfLocal_evalPlaces_mul]
    have h_right (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) :
        φ (M * J.map (evalPlaces T)) = φ M * J := by
      ext i j : 1
      simp only [hφ, mul_apply, _root_.map_sum, Matrix.map_apply, mul_comm (M _ _),
        mul_comm (adeleOfLocal T _), adeleOfLocal_evalPlaces_mul]
    have h_star (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) : φ Mᴴ = (φ M)ᴴ := by
      ext i j : 1
      simp only [hφ, conjTranspose_apply, adeleOfLocal_star]
    -- For `y = 1 + z` the condition on `y` reads `zᴴ J z + zᴴ J + J z = 0`; apply `φ` to it.
    obtain ⟨z, hz⟩ : ∃ z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T), 1 + z = y.val.val :=
      add_left_surjective 1 y.val.val
    have hy : (1 + z)ᴴ * J.map (evalPlaces T) * (1 + z) = J.map (evalPlaces T) := by
      rw [hz, S.map_splitGram_latticeMiddle (evalPlaces T)]
      exact mem_U.1 y.prop
    have h_zero : zᴴ * (J.map (evalPlaces T) * z) + zᴴ * J.map (evalPlaces T) +
        J.map (evalPlaces T) * z = 0 := by
      rw [conjTranspose_add, conjTranspose_one] at hy
      linear_combination (norm := noncomm_ring) hy
    have h_map : (φ z)ᴴ * (J * φ z) + (φ z)ᴴ * J + J * φ z = 0 := by
      rw [← h_star, ← h_left, ← h_right, ← map_mul, ← map_add, ← map_add, h_zero, map_zero]
    have hfy : (f y).val = 1 + φ z := by simp [f, ← hz]
    change (f y).valᴴ * J * (f y).val = J
    rw [hfy, conjTranspose_add, conjTranspose_one]
    linear_combination (norm := noncomm_ring) h_map
  have h_int (g : GL 𝔰.BesselIndex (LocProd T)) : IsIntMatrix (integralOff T) (f g).val :=
    IsIntMatrix.one.add fun _ _ ↦ adeleOfLocal_mem_integralOff T _
  refine ⟨⟨f y, h_unitary⟩, ?_, mem_intGL.2 ⟨h_int y, h_int y⁻¹⟩, ?_⟩
  · ext i j : 3
    change evalPlaces T ((f y).val i j) = y.val.val i j
    simp [hf, Matrix.one_apply]
  · -- Both subgroups ask certain entries to be those of `1`, and `f` keeps this.
    have h_entry (i j : 𝔰.BesselIndex) (h : y.val.val i j = (1 : Matrix _ _ (LocProd T)) i j) :
        (f y).val i j = (1 : Matrix _ _ (𝔸f E)) i j := by
      rw [hf, h, sub_self, map_zero, add_zero]
    exact ⟨fun hy ↦ mem_besselU.2 fun i j h ↦ h_entry i j (mem_besselU.1 hy i j h),
      fun hy ↦ mem_floorGroup.2 fun i j h ↦ h_entry i j (mem_floorGroup.1 hy i j h)⟩

/-- Let `u` be a finite idele with `u⁻¹` integral off `T`. A finite adelic point `x` is integral and
congruent to `1` modulo `u` if and only if it is integral off `T` and its projection to `T` is
integral and congruent to `1` modulo the projection of `u`. -/
theorem mem_unitaryLevel_iff {u : (𝔸f E)ˣ} (hu : u⁻¹.val ∈ integralOff T) :
    x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
  have h_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val.val i j = evalPlaces T (x.val.val i j) := rfl
  have h_inv_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val⁻¹.val i j = evalPlaces T (x.val⁻¹.val i j) := rfl
  -- By `mem_Ô_iff` each condition splits into one at `T` and one off `T`.
  have h_split : x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      (S.IsIntegralOff T x ∧ IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1))) ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
    simp [unitaryLevel, mem_intGL, IsIntMatrix, mem_Ô_iff T, Units.smul_def, forall_and,
      Matrix.one_apply, Subgroup.copy, h_entry, h_inv_entry, -Sum.forall, -coe_units_inv]
    -- The two sides are now the same conditions on entries, in another order.
    tauto
  -- Off `T` the congruence modulo `u` follows from integrality, as `u⁻¹` is integral there.
  have h_cong (hx : S.IsIntegralOff T x) :
      IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1)) :=
    (hx.isIntMatrix.sub .one).smul hu
  rw [h_split, and_iff_left_of_imp h_cong]

/-- A finite adelic point `x` lies in the group `K` of integral points if and only if it is integral
off `T` and its projection to `T` is integral. -/
lemma mem_latticeStabilizer_iff :
    x ∈ S.latticeStabilizer ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram := by
  simp [latticeStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

end

/-! ### The product of the completions at `T` as a finite place -/

/-- Let `i` and `τ` be integral at `T`, with `i² = -1`, `star i = -i` and `τ + star τ = 1`. There is
a Haar measure `ν` on the skew elements, of mass one on the integral ones, such that
`(a, b) ↦ τ i a + b` takes `ν.prod ν` to the volume. -/
lemma exists_isAddHaarMeasure_skewAdjoint {i τ : LocProd T} (hi : i ∈ O) (hτ : τ ∈ O)
    (h_sq : -i * i = 1) (h_skew : star i = -i) (h_tr : τ + star τ = 1) :
    ∃ ν : Measure (skewAdjoint (LocProd T)),
      ν.IsAddHaarMeasure ∧
      ν {b : skewAdjoint (LocProd T) | b.val ∈ O} = 1 ∧
      MeasurePreserving
        (fun p : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) ↦ τ * i * p.1.val + p.2.val)
        (ν.prod ν) := by
  -- The map `π` is onto and `π ⁻¹' O = B ×ˢ B`, for `B` the set of integral skew elements. So it
  -- takes `ν.prod ν` to the Haar measure that gives `O` mass one.
  let B : Set (skewAdjoint (LocProd T)) := {b : skewAdjoint (LocProd T) | b.val ∈ O}
  let ν : Measure (skewAdjoint (LocProd T)) :=
    addHaarMeasure ⟨⟨B, isCompact_O.preimage_val isClosed_skewAdjoint⟩, 0,
      isOpen_O.preimage_val.interior_eq.ge O.zero_mem⟩
  have hν : ν B = 1 := addHaarMeasure_self
  let π : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) →+ LocProd T :=
    .mk' (fun p ↦ τ * i * p.1.val + p.2.val) fun p q ↦ by simp [mul_add, add_add_add_comm]
  have h_lift : HasAddStableLifts π univ := by
    refine fun x ↦ ⟨(skewPart (-i * x), skewPart (star τ * x)), ?_, by simp⟩
    change τ * i * (-i * x - star (-i * x)) + (star τ * x - star (star τ * x)) = x
    simp only [star_mul', star_neg, star_star, h_skew]
    linear_combination τ * (x + star x) * h_sq + x * h_tr
  have h_pre : π ⁻¹' (O : Subring (LocProd T)) = B ×ˢ B := by
    ext ⟨a, b⟩
    let x : LocProd T := τ * i * a + b
    change x ∈ O ↔ a.val ∈ O ∧ b.val ∈ O
    refine ⟨fun hx ↦ ?_, fun ⟨ha, hb⟩ ↦ add_mem (mul_mem (mul_mem hτ hi) ha) hb⟩
    -- The trace of `x = π (a, b)` gives back `a`, so `x ∈ O` forces `a ∈ O`, then `b ∈ O`.
    have h_trace : a = -i * (x + star x) := by
      simp only [x, star_add, star_mul', h_skew, skewAdjoint.star_val_eq]
      linear_combination -(τ + star τ) * a.val * h_sq - a.val * h_tr
    have ha : a.val ∈ O :=
      mem_of_eq_of_mem h_trace (mul_mem (neg_mem hi) (add_mem hx (IsStarStable.star_mem hx)))
    exact ⟨ha, (add_mem_cancel_left (mul_mem (mul_mem hτ hi) ha)).1 hx⟩
  have h_map : (ν.prod ν).map π = volume := by
    simpa [h_pre, SemilocalField.volume_O, hν] using measure_smul_map_restrict_eq_smul_neg
      (ν.prod ν) volume (by measurability) .univ h_lift isCompact_O.measurableSet
  exact ⟨ν, inferInstance, hν, by fun_prop, h_map⟩

/-- If the integers at `T` are self-dual for the character `ψ`, then there is a kernel `G` for
Plancherel's inequality. It is continuous, integrable and nonnegative, with `G 0 = 1`, and its
transform has mass at most one. -/
lemma exists_plancherel_kernel {ψ : AddChar (LocProd T) ℂ}
    (h_dual : ∀ a : LocProd T, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) :
    ∃ G : LocProd T → ℝ,
      Continuous G ∧ Integrable G ∧ 0 ≤ G ∧ G 0 = 1 ∧
      ∫⁻ z : LocProd T, ‖∫ v : LocProd T, G v * ψ (star v * z)‖ₑ ≤ 1 := by
  classical
  let G : LocProd T → ℝ := (O : Subring (LocProd T)).carrier.indicator 1
  -- Orthogonality of characters and self-duality: `G` is its own transform.
  have h_transform (z : LocProd T) : ∫ v : LocProd T, G v * ψ (star v * z) = G z := by
    have h_star : (∀ v ∈ O, ψ (star v * z) = 1) ↔ z ∈ O :=
      ⟨fun h ↦ (h_dual z).1 fun r hr ↦ by simpa using h _ (IsStarStable.star_mem hr),
        fun h v hv ↦ (h_dual z).2 h _ (IsStarStable.star_mem hv)⟩
    calc
      _ = ∫ v in (O : Subring (LocProd T)), ψ (star v * z) := by
        simp [G, ← integral_indicator isCompact_O.measurableSet, indicator_apply,
          apply_ite Complex.ofReal]
      _ = if ∀ v ∈ O, ψ (star v * z) = 1 then 1 else 0 := by
        simpa [real_def, volume_O] using setIntegral_char (ν := volume) (M := O.toAddSubgroup)
          isOpen_O (χ := fun v ↦ ψ (star v * z)) (by simp [add_mul, AddChar.map_add_eq_mul])
      _ = G z := by simp [G, h_star, indicator_apply, apply_ite Complex.ofReal]
  refine ⟨G, IsClopen.continuous_indicator ⟨isCompact_O.isClosed, isOpen_O⟩ continuous_one, ?_,
    fun _ ↦ indicator_nonneg (by simp) _, by simp [G], ?_⟩
  · simp [G, integrable_indicator_iff, isCompact_O.measurableSet, Pi.one_def, volume_O]
  · calc
      _ = ∫⁻ z : LocProd T, (O : Subring (LocProd T)).carrier.indicator 1 z := by
        simp_rw [h_transform]
        simp [G, indicator_apply, apply_ite enorm, apply_ite Complex.ofReal]
      _ ≤ 1 := (lintegral_indicator_one_le _).trans_eq volume_O

section

omit [WeilData E] [T.StarStable]

/-- The integers at `T` are self-dual for the character `charOnPlaces`: `a` is integral if and only
if the character is trivial on the integral multiples of `a`. -/
lemma forall_charOnPlaces_mul_eq_one_iff (a : LocProd T) :
    (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O :=
  -- Extension by zero reduces this to the self-duality of `Ô E`.
  calc
    _ ↔ ∀ r : Ô E, S.selfDualChar (r * adeleOfLocal T a) = 1 := by
      simp [locProd_O_eq_map_evalPlaces, charOnPlaces, adeleOfLocal_evalPlaces_mul, -map_mul]
    _ ↔ adeleOfLocal T a ∈ Ô E := S.forall_selfDualChar_mul_eq_one_iff _
    _ ↔ a ∈ O := by simp [mem_Ô_iff T]

open _root_.Valued in
/-- The product over the places `w` of `T` of the functions `1 + √(‖x w‖⁻¹ - 1)` is locally
integrable. -/
lemma locallyIntegrable_prod_one_add_sqrt :
    LocallyIntegrable fun x : LocProd T ↦ ∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) := fun x ↦ by
  have h_loc (w : T) :
      ∃ C ∈ nhds (x w), IntegrableOn (fun y : LocField w.val ↦ 1 + √(‖y‖⁻¹ - 1)) C :=
    locallyIntegrable_one_add_sqrt_inv_norm_sub_one w.val (x w)
  choose C hC hC_int using h_loc
  exact ⟨Set.univ.pi C, set_pi_mem_nhds finite_univ fun w _ ↦ hC w,
    (Integrable.fintype_prod_dep hC_int).mono_measure (restrict_pi_pi _ C).le⟩

open _root_.Valued in
/-- Let `x` lie in the product `LocProd T` of the completions of `E` at the places `w` of `T`. The
generalized index of `x`, the inverse of `∏ w, ‖x w‖`, is at most the square of the product over
`w ∈ T` of the numbers `1 + √(‖x w‖⁻¹ - 1)`. -/
lemma ofReal_genIndex_le_enorm_prod_sq (x : LocProd T) :
    ENNReal.ofReal (genIndex x) ≤ ‖∏ w : T, (1 + √(‖x w‖⁻¹ - 1))‖ₑ ^ 2 := by
  have h_real (r : ℝ) : r ≤ (1 + √(r - 1)) ^ 2 := by grind [Real.sqrt_nonneg]
  calc
    _ = ENNReal.ofReal (∏ w : T, ‖x w‖⁻¹) := by
      rw [genIndex_eq_inv_prod_norm, Finset.prod_inv_distrib]
    _ ≤ ENNReal.ofReal (∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) ^ 2) := by
      gcongr with w
      exact h_real _
    _ ≤ ‖∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) ^ 2‖ₑ := Real.ofReal_le_enorm _
    _ = _ := by rw [Finset.prod_pow, enorm_pow]

end

variable (S T) in
open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset in
/-- The product of the completions of `E` at `T` carries the structure of a finite place whose
additive character is `S.charOnPlaces T`. This is `x ↦ ψ_f(-x / ϖ)` read at `T` through extension by
zero, where `ψ_f = ψf E` is the standard character of the finite adeles and `ϖ = S.deltaE` is the
generator of the different of `E` in the data `S`. -/
theorem exists_integralPlace : ∃ P : IntegralPlace (LocProd T), P.ψ = S.charOnPlaces T := by
  obtain ⟨i, hi, τ, hτ, h_sq, h_skew, h_tr⟩ :
      ∃ i ∈ O, ∃ τ ∈ O, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1 :=
    IsAdelic.exists_skew_unit (A := LocProd T)
  obtain ⟨ν, _, hν, h_split⟩ := exists_isAddHaarMeasure_skewAdjoint hi hτ h_sq h_skew h_tr
  let : TraceOne (LocProd T) := TraceOne.mk τ h_tr
  have h_dual (a : LocProd T) : (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O :=
    forall_charOnPlaces_mul_eq_one_iff a
  -- The modulus is the inverse of the index, that is `∏ w, ‖x w‖` for a unit `x`.
  let modulus : LocProd T →* ℝ≥0∞ :=
    { toFun x := (ENNReal.ofReal (genIndex x))⁻¹
      map_one' := by simp
      map_mul' x y := by
        rw [map_mul]
        simp [ENNReal.mul_inv, genIndex_eq_inv_prod_norm, prod_nonneg] }
  have h_det (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n (LocProd T))
      (hM : IsUnit M.det) :
      volume.map (M *ᵥ ·) = (modulus M.det)⁻¹ • volume := by
    refine (map_smul_eq_inv_distribHaarChar_smul (GeneralLinearGroup.mk'' M hM)).trans ?_
    simp [modulus, inv_distribHaarChar_GL_eq_genIndex_det isOpen_O isCompact_O
      SemilocalField.isValuationPair]
  -- A locally integrable majorant of `modulus⁻¹ᐟ²`, as a product over the places.
  have h_le (u : (LocProd T)ˣ) : (modulus u)⁻¹ ≤ ‖∏ w : T, (1 + √(‖u.val w‖⁻¹ - 1))‖ₑ ^ 2 :=
    (inv_inv _).trans_le (ofReal_genIndex_le_enorm_prod_sq u.val)
  let P₀ : Floors.Place (LocProd T) :=
    { skewUnit := .mkOfMulEqOne _ _ h_sq
      skewMeasure := ν
      modulus := modulus
      ψ := S.charOnPlaces T
      kernelBound := 1
      continuous_psi := continuous_ψf.subtype_val.comp ((continuous_adeleOfLocal T).const_mul _)
      measurable_modulus := by
        simp [modulus, genIndex_eq_inv_prod_norm]
        fun_prop
      star_skewUnit := by simp [h_skew]
      measurePreserving_split := h_split
      modulus_star_and_neg := by
        simp [modulus]
        simp [genIndex_eq_inv_prod_norm]
      map_mulVec_volume := h_det
      ae_isUnit := by simpa [Pi.isUnit_iff, -Subtype.forall] using! fun w ↦ ae_eval_ne _ w 0
      exists_locallyIntegrable_bound := ⟨_, locallyIntegrable_prod_one_add_sqrt, h_le⟩
      norm_psi := by simp [charOnPlaces]
      exists_plancherel_kernel := exists_plancherel_kernel h_dual }
  exact ⟨{
      toPlace := P₀
      element_mem := hτ
      skewUnit_mem := neg_mem hi
      skewUnit_inv_mem := hi
      kernelBound_eq_one := rfl
      skewMeasure_setOf_mem := hν
      self_dual := h_dual
      modulus_eq_inv_genIndex := fun _ ↦ rfl }, rfl⟩

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
variable (S T) in
/-- Let `(S.latticeMiddle (LocProd T)).G` be the unitary group, over the product of the completions
at `T`, of `ϱ` hyperbolic planes plus the space `X₀ ⊕ E z` with its Gram matrix `S.latticeMiddle` in
the lattice basis. This group is unimodular: the inverse of a left Haar measure is left invariant.
Here `P` is any structure of a finite place on that product; its character plays no part. -/
theorem isMulLeftInvariant_haar_inv [P : IntegralPlace (LocProd T)] :
    (haar (G := (S.latticeMiddle (LocProd T)).G)).inv.IsMulLeftInvariant := by
  -- An orthonormal basis `k` over `Ô E` identifies the adelic group with `Gf E _`, whose measure is
  -- bi-invariant; push this measure forward from the points integral off `T`
  -- (`isMulLeftInvariant_measure_smul_inv`).
  obtain ⟨k, hk, hkJ⟩ :
      ∃ k ∈ intGL 𝔰.BesselIndex (Ô E), k.valᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k.val = 1 :=
    exists_orthonormal_Ô (E := E) S.isUnimodular_latticeMiddle.splitGram
  let c : Gf E 𝔰.BesselIndex ≃* S.GFin := U.conj k hkJ
  have hc : Continuous c := .subtype_mk (by fun_prop) _
  have h_pr : Continuous (S.toPlaces T) := U.continuous_map
  let π : Gf E 𝔰.BesselIndex →* (S.latticeMiddle (LocProd T)).G := (S.toPlaces T).comp c.toMonoidHom
  let X : Set (Gf E 𝔰.BesselIndex) := {g | S.IsIntegralOff T (c g)}
  have hX : IsOpen X := (isOpen_intGL (isOpen_integralOff T)).preimage_val.preimage hc
  -- Each point at `T` has a lift that is integral off `T`.
  have h_lift : HasStableLifts π X := by
    intro y
    obtain ⟨x, hx, hx_off, -⟩ := exists_isIntegralOff_toPlaces_eq y
    refine ⟨c.symm x, ?_⟩
    simp [X, π, IsIntegralOff, mul_mem_cancel_left, mul_mem_cancel_right, hx, hx_off]
  -- Integral at `T` and off `T` means integral, and `k` normalizes the integral points.
  have h_int : π ⁻¹' unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram ∩ X =
      stdLevel E 𝔰.BesselIndex := by
    ext g
    exact (and_comm.trans mem_latticeStabilizer_iff.symm).trans (Subgroup.le_normalizer hk _).symm
  -- The measure `volume (stdLevel E _) • haar.inv` is left invariant, and `stdLevel E _` has volume
  -- one.
  have h_inv :
      (volume (stdLevel E 𝔰.BesselIndex : Set (Gf E 𝔰.BesselIndex)) •
        (haar (G := (S.latticeMiddle (LocProd T)).G)).inv).IsMulLeftInvariant := by
    rw [← h_int]
    exact isMulLeftInvariant_measure_smul_inv volume haar (h_pr.comp hc).measurable
      hX.measurableSet h_lift P.measurableSet_unitaryLevel
  simpa using h_inv

section

omit [WeilData E]

/-- The image in the finite adeles `𝔸f E` of `-ϖ⁻¹`, where `ϖ = S.deltaE`, is skew: its conjugate
under `star` is its negative. -/
lemma star_neg_inv_deltaE :
    star ((-S.deltaE.val⁻¹ : E) : 𝔸f E) = -((-S.deltaE.val⁻¹ : E) : 𝔸f E) := by
  simp [← coe_star_ringOfIntegers, S.star_deltaE]

omit [T.StarStable] in
/-- The character `S.charOnPlaces T` at `x` is `ψf E`, the standard character of the finite adeles,
at `-ϖ⁻¹` times `adeleOfLocal T x`, the extension of `x` by zero. Here `ϖ = S.deltaE`. -/
lemma charOnPlaces_apply_eq_ψf (x : LocProd T) :
    S.charOnPlaces T x = (ψf E ((-S.deltaE.val⁻¹ : E) * adeleOfLocal T x) : ℂ) := rfl

/-- The character `S.charOnPlaces T` is trivial on the traces `x + star x` for `x` in `LocProd T`.
This is because it reads a fixed character of the finite adeles through multiplication by the skew
element -ϖ⁻¹. -/
lemma charOnPlaces_add_star (x : LocProd T) : S.charOnPlaces T (x + star x) = 1 := by
  -- ϖ is skew and `ψf` takes the same value at conjugate adeles.
  have h_neg : ψf E ((-S.deltaE.val⁻¹ : E) * star (adeleOfLocal T x)) =
      ψf E (-((-S.deltaE.val⁻¹ : E) * adeleOfLocal T x)) := by
    rw [← ψf_star, star_mul', star_star, star_neg_inv_deltaE, neg_mul]
  rw [charOnPlaces_apply_eq_ψf, map_add, adeleOfLocal_star, mul_add, AddChar.map_add_eq_mul, h_neg,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one]

end

variable (T) in
open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset in
/-- Let `ϱ = 𝔰.ϱ` be the number of hyperbolic planes, `k = 𝔰.k` the dimension of the definite
summand `X₀`, and `S.latticeMiddle` the Gram matrix of `X₀ ⊕ E z` in the lattice basis. The product
of the completions at a conjugation-stable finite set `T` is a finite place `P` with a place datum
`F`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`, that
satisfies `New.Filling.IsFillingData`. -/
theorem exists_isFillingData_oai :
    ∃ _ : IntegralPlace (LocProd T),
      ∃ F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
      S.IsFillingData T F := by
  obtain ⟨P, hψ⟩ := S.exists_integralPlace T
  -- The lower bound on `𝔰.k` makes the subtraction of natural numbers exact.
  have h_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
  have h_card : 𝔰.k =
      Fintype.card (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) + 2 * (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5) + 1 := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨F, hF, hg⟩ :
      ∃ F : PlaceData _ (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
        P.IsLatticeData F ∧ F.levelUnit = S.ideleM.map (evalPlaces T) :=
    P.exists_isLatticeData (by simp) (by simp [ideleM_val, -Nat.cast_mul]) h_card
  -- The zeta value at `T` is at most the global one.
  have h_zeta : idealZeta P.integers (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 4) ^ 𝔰.n ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) := by
    grw [idealZeta_locProd_le, idealZeta_intAdeles_pow_le _ S.mul_finrank_le_pow]
  have : P.IsLargeLatticeData F := by
    refine ⟨hF, ⟨h_zeta, ?_⟩, hψ ▸ charOnPlaces_add_star, haar.inv, ?_, inferInstance⟩
    · simp
      lia
    · exact { toIsMulLeftInvariant := S.isMulLeftInvariant_haar_inv T }
  exact ⟨P, F, { psi_eq := hψ, levelUnit_eq := hg }⟩

end New.Filling
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.exists_isFillingData_oai := @GRHReadable.New.Filling.exists_isFillingData_oai
