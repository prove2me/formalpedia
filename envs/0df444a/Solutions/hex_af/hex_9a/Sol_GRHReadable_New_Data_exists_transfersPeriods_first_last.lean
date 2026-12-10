-- Prove2me | solution 1 for GRHReadable.New.Data.exists_transfersPeriods_first_last
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:37.454202+00:00
-- url     : https://prove2.me/submissions/70a945aa-d0fa-45c9-bc60-95677635a0dd

import Mathlib
import Definitions.hex_3b.hex_d7.Def_GRHReadableT180
import Definitions.hex_68.hex_58.Def_GRHReadableT184
import Theorems.hex_a4.hex_2b.Thm_GRHReadable_New_Data_exists_columnLineKernel_eq
import Theorems.hex_bb.hex_be.Thm_GRHReadable_New_Exchange_one_square_identity_of_isEdgeFamily

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change of U(1) and Hecke characters, their L-functions and parallel twists

Let `E` be a CM field with CM type `Φ`. A character `ν` of `U(1)(𝔸)` trivial on rational points
gives by base change the Hecke character `x ↦ ν(x / x̄)` of `E`. For `e ≠ 0` and `S` finite, its
`L`-function without the factors at `S ∪ S̄` does not vanish at real `s ≥ 1`. Algebraic Hecke
characters are also base changed along the norm.

## Main definitions and results

* `New.AutChar.L`: the Euler product of the base change, without the factors at `S ∪ S̄`.
* `New.AutChar.HasWeight.L_ne_zero`: for `e ≠ 0` and `S` finite, this `L`-function does not vanish
  at real `s ≥ 1`.
* `New.AutChar.HasWeight.toAlgebraic`: the algebraic Hecke character
  `ν(x / x̄) υ(x)^{-k} |x|^{j - k/2}`, with `υ` the splitting character of `New.SplittingChar`.
* `New.Variety.exists_twist_algHeckeChar`: twisting ρ by ω, controlled at the places w where ω is
  unramified and its type is one natural number d. The twist is by χ^d·μ, with χ the cyclotomic
  character and μ the ℓ-adic avatar of ω|·|^(−d), whose type vanishes over w.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.HeckeChar`: The group of unitary Hecke characters of E: continuous circle-valued characters
  of the idele group trivial on principal ideles.
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.heckeCoeff` φ S: the value of φ at the chosen uniformiser at v for v outside S, and 0 for v
  in S; `New.eulerProd` a is the Euler product ∏_v (1 - a_v q_v^(-s))⁻¹.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne`,
`Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Global.CMSplittingCharacters`
for sources.
-/

noncomputable section

namespace New

/-!
## Base change of U(1) characters: L-function and algebraicity

Conventions: `ν.HasWeight e ψ` says that `ν` has weight `e` at infinity and tame part `ψ` (one
character `ψ w` of each residue field). `star` is complex conjugation, also on places. `χ.finPart`
is the restriction to finite ideles, and `χ.atUniformizer w` is the value at the chosen uniformiser
at `w`.
-/

section AutCharLFunction

open _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Real _root_.GRHReadable.New.Variety

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} (ν : AutChar E)

namespace AutChar.HasWeight

variable {ν} {S : Set (FinPlace E)}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

/-- Let `ν` have weight `e` and tame part `ψ`, with `ψ w` and `ψ w̄` trivial. Then the Hecke
character `x ↦ ν (x / x̄)` takes mutually inverse values at the chosen uniformisers at `w̄` and at
`w`. -/
lemma atUniformizer_star (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    ν.baseChange.atUniformizer (star w) = (ν.baseChange.atUniformizer w)⁻¹ := by
  have h_unr : CharUnramifiedAt ν.baseChange.finPart (star w) :=
    h.charUnramifiedAt hψ_star (by rwa [star_star])
  -- Conjugation inverts `x / x̄`, so it inverts the value of the base change.
  have h_div (x : (𝔸f E)ˣ) :
      divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) (star x) : (𝔸 E)ˣ) =
        (divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) x))⁻¹ :=
    Subtype.ext (Prod.ext (star_mul_star _ _) (star_mul' _ _)).symm
  have h_star (x : (𝔸f E)ˣ) : ν.baseChange.finPart (star x) = (ν.baseChange.finPart x)⁻¹ := by
    simp [HeckeChar.finPart, baseChange_apply_coe_toFun, h_div, Units.ext_iff]
  -- The conjugate of the uniformiser at `w` is a uniformiser at `star w`, where `ν.baseChange` is
  -- unramified.
  simpa [star_locIdele, h_unr.apply_locIdele_eq_zpow (.map _ _), HeckeChar.atUniformizer,
    Units.ext_iff]
    using h_star (locIdele w (uniformizer w))

/-- Let ν be a continuous circle-valued character of the norm-one adeles of the CM field E that is
trivial on E. Suppose ν has weight `e` and tame part `ψ`: almost all residue characters ψ_w are
trivial, and ν(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part. If
ψ_v = 1 for all v ∉ S, then `ν⁻¹` and `ν` have the same `L`-function without the factors at
`S ∪ S̄`. -/
theorem L_inv (hS : ∀ v : FinPlace E, v ∉ S → ψ v = 1) : ν⁻¹.L S = ν.L S := by
  -- The Euler factor of `ν⁻¹` at `v` is that of `ν` at `star v`: both coefficients are `0` on
  -- `S ∪ S̄`, and outside it conjugation of the prime inverts the value of the base change.
  let c : FinPlace E → ℂ := heckeCoeff ν.baseChange.finPart S.conjClosure
  have h_coeff (v : FinPlace E) :
      heckeCoeff ν⁻¹.baseChange.finPart S.conjClosure v = c (star v) := by
    have hv_star : star v ∈ S.conjClosure ↔ v ∈ S.conjClosure := by simp [Set.conjClosure, or_comm]
    unfold c heckeCoeff
    by_cases hv : v ∈ S.conjClosure
    · rw [Set.indicator_of_notMem (not_not.mpr hv),
        Set.indicator_of_notMem (not_not.mpr (hv_star.mpr hv))]
    · obtain ⟨hv_out, hv_star_out⟩ : v ∉ S ∧ star v ∉ S := by
        simpa [Set.conjClosure, not_or] using hv
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem (mt hv_star.mp hv)]
      simpa [HeckeChar.atUniformizer] using
        (h.atUniformizer_star (hS v hv_out) (hS (star v) hv_star_out)).symm
  -- Reindex the sum over the primes by conjugation, which preserves the norm `q`.
  have h_sum (s : ℝ) :
      ∑' v : FinPlace E, Complex.log (1 + -(c (star v) * (v.q : ℂ) ^ (-s : ℂ))) =
        ∑' v : FinPlace E, Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ))) := by
    simpa [q_star] using (Function.Involutive.toPerm star star_involutive).tsum_eq
      fun v : FinPlace E ↦ Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ)))
  unfold AutChar.L eulerProd
  simp only [h_coeff, h_sum]
  rfl

end AutChar.HasWeight

end AutCharLFunction

/-!
## Base change of algebraic Hecke characters and twists of parallel type

An element ω of `New.AlgHeckeChar` E is a pair (θ, n). Here θ = ω.1.1 is a character of the finite
ideles with open kernel, n = ω.1.2.toAdd is its type, and θ(x) = ∏_σ σ(x)^(−n_σ) on E^×.
`New.GaloisRep.IsSphericalAbove` ρ R J w P says that above w, ρ is unramified or crystalline, its
jump multiplicities are related to J by R, and P kills every geometric Frobenius.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open _root_.NumberField _root_.CompactlySupported _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-- Suppose the parameters `negIf d l`, `negIf d l'` (that is `±l`, `±l'`, with the sign `-` for
`d = true`) correspond for the weights `γ`, `γ'` (`New.ParamsCorrespond`). Suppose the characters
`a i n` have the weight `γ`, the characters `a i n'` have the weight `γ'`, and both have the tame
part `ψ i`. Then the `a i` form an edge family: the types are the kernels of `±l`, `±l'`, and the
polynomial is the product over the infinite places of chosen joint harmonics. -/
theorem isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    {ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ} (d : Bool)
    (hγ : ∀ i : I, (a i n).HasWeight γ (ψ i)) (hγ' : ∀ i : I, (a i n').HasWeight γ' (ψ i))
    (h_corr : ParamsCorrespond γ γ' (negIf d l) (negIf d l') s s') :
    IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic γ γ' (negIf d l) (negIf d l') s s') := by
  have h_gap (w : InfinitePlace E) : (toHCParam s (negIf d l w)).HasLargeGap 0 := by
    -- matching gives the gap for the negative of this parameter
    simpa [HCParam.HasLargeGap] using ((h_corr.isMatch w).swap.hasLargeGap (Nat.zero_le _)).neg
  have h_gap' (w : InfinitePlace E) : (toHCParam s' (negIf d l' w)).HasLargeGap 0 :=
    (h_corr.isMatch w).hasLargeGap (Nat.zero_le _)
  exact ⟨isConjKernelPair_kernelPair h_gap, isConjKernelPair_kernelPair h_gap', γ, γ', ψ, hγ, hγ',
    h_corr.isEdge_jointHarmonic⟩

/-! ### Pairs with two separately given characters -/

section Pair

variable {a b : I → AutChar E} {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}

/-- An edge family (`New.Exchange.IsEdgeFamily`) of characters `c` with polynomial `P` is an edge
(`New.Exchange.IsPairEdge`) between `k d` and `k' d` for the characters that `c` attaches to the
index types `n`, `n'`. -/
lemma IsEdgeFamily.isPairEdge {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (k d) (k' d) P :=
  have ⟨_, _, γ, γ', ψ, hγ, hγ', h_edge⟩ := hP
  ⟨γ, γ', fun i ↦ ⟨ψ i, hγ i⟩, fun i ↦ ⟨ψ i, hγ' i⟩, h_edge⟩

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` to forms of type `e'`, and its
transposed lift takes forms of the conjugate type of `e'` to the conjugate type of `e`. -/
lemma IsPairEdge.isArrow (hP : IsPairEdge a b e e' P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  obtain ⟨γ, γ', ha, hb, h_edge⟩ := hP
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  exact h_edge.isArrow (a i) (b i) (schrodingerOp_mem_finitePart _ _)

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` on `S` to forms of type `e'`
on `T`. -/
lemma IsPairEdge.isArrow_lift (hP : IsPairEdge a b e e' P) (S : Space E n s) (T : Space E n' s')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).left

/-- Along an edge from `e` to `e'`, the transposed lift by the datum of `P` and `Ψ` takes forms of
the conjugate type of `e'` on `T` to forms of the conjugate type of `e` on `S`. -/
lemma IsPairEdge.isArrow_swap_star (hP : IsPairEdge a b e e' P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).right

/-- For an edge with polynomial `P` and any polynomial `Q` there is one continuous function `α` of
compact support on the real points of the target such that, for all finite data, the lift formed
with `Q` is the right convolution by `α` of the lift formed with `P`. -/
lemma IsPairEdge.exists_lift_eq_realConv (hP : IsPairEdge a b e e' P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form e),
      lift (pairThetaKer S T (a i) (b i))
          (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) Q)) y =
        realConv α (pairLift S T (a i) (b i) P Ψ e e' y) := by
  -- The same `α` serves for every theta kernel with real part `realPairWeil γ γ'`, so for all data.
  have ⟨γ, γ', ha, hb, h_edge⟩ := hP
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv _ ⟨Q, rfl⟩
  refine ⟨α, fun i S T 𝔪 Ψ y ↦ ?_⟩
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  rw [(hP.isArrow_lift S T Ψ i).coe_formLift]
  exact hα _ (pairWeil_integrated S T (a i) (b i)) y.prop

end Pair

/-! ### Lifts along an edge family -/

variable {a k k'} {d : Bool}

/-- Along an edge, the transposed lift by the datum of `P` and `Ψ` takes forms of the conjugate type
`k' (!d)` on `T` to forms of type `k (!d)` on `S` (see `New.IsArrow`). -/
theorem IsEdgeFamily.isArrow_swap (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  have ⟨hk, hk', _⟩ := hP
  -- The types `k (!d)` and `k' (!d)` are the conjugates of `k d` and `k' d`.
  simpa only [(hk d).right, (hk' d).right] using hP.isPairEdge.isArrow_swap_star S T Ψ i

/-- For an edge with polynomial `P` and any polynomial `Q` there is one continuous compactly
supported function `α` on the real points of the target group such that, for all finite data, the
lift formed with `Q` is the right convolution by `α` of the lift formed with `P`. -/
theorem IsEdgeFamily.exists_lift_eq_realConv (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k d)),
      lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) y.val =
        realConv α (modLift S T (a i) P x (k d) (k' d) y) :=
  h.isPairEdge.exists_lift_eq_realConv Q

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Exchange

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n'] [DecidableEq n'] [Fintype m'] [DecidableEq m']
  {s : n → ℤˣ} {t : m → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : Space E n s} {T : Space E m t}
  {S' : Space E n' s'} {T' : Space E m' t'}

variable [WeilData E]

section

variable {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d d' : Bool}

/-- For moderate weight `N` and forms `y` on `S` and `f` on `S'` whose types belong to conjugate
cuspidal pairs, the product of `N`, `y`, the theta kernel of `T'` and `S'` with datum `φ` and `f` is
integrable on the product of the two quotients. -/
lemma Exchange.integrable_kernel_mul_forms (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k')
    (a b : AutChar E) (N : S.ModerateWeight T') (y : S.Form (k d)) (f : S'.Form (k' d'))
    (φ : 𝒮 (T'.hom S')) :
    Integrable (fun p : G E s × G E s' ↦ N.weightFn p.1 * y p.1 *
        ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap p.1, p.2) φ) * f p.2))
      (S.quotMeasure.prod S'.quotMeasure) :=
  (pairThetaKer T' S' a b).swap.integrable_prod_weightFn (hk'.form_mem_rapidFunctions f) N
    (hk.form_mem_rapidFunctions y) φ

/-- Let `k`, `k'` be pairs of conjugate cuspidal types (`New.Exchange.IsConjKernelPair`), `y` a form
of type `k d` on `S` and `f` a form of type `k' d'` on `S'`. Let `N` be a moderate weight, with a
function on the group of `S` and a map from it to the group of `T'`. For a Fock vector `v` let θ_v
be the theta kernel of the pair `T'`, `S'` for the characters `a`, `b` and the datum
`modDatum T' S' 𝔪 Ψ v`, made of `v` at infinity and `Ψ` modulo `𝔪`. Then the integral of
`N.weightFn g * y g * θ_v (N.comparisonMap g, x) * f x` over `x` and `g` in the quotients of the
groups of `S'` and `S` is a continuous linear function of `v`. -/
lemma Exchange.exists_continuousLinearMap_eq_integral_kernel_mul_forms
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') (a b : AutChar E) {𝔪 : Modulus E}
    (Ψ : Matrix n' m' 𝔪.ResidueRing → ℂ) (N : S.ModerateWeight T') (y : S.Form (k d))
    (f : S'.Form (k' d')) :
    ∃ L : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] ℂ,
      ∀ v : fockSpace (realSigns E (homSigns t' s')),
        L v = ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
            ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap g, x) (modDatum T' S' 𝔪 Ψ v)) * f x)
          ∂S'.quotMeasure ∂S.quotMeasure := by
  -- The integrand is a family `F` of bounded functionals of the datum, integrable at each datum, so
  -- its integral is a bounded functional. The datum is a continuous linear function `D` of `v`.
  let F (p : G E s × G E s') : 𝒮 (T'.hom S') →L[ℂ] ℂ := (N.weightFn p.1 * y p.1) •
    (T'.hom S').θ.smulRight (f p.2) ∘L pairWeil T' S' a b (N.comparisonMap p.1, p.2)
  have F_apply (p : G E s × G E s') (φ : 𝒮 (T'.hom S')) : F p φ = N.weightFn p.1 * y p.1 *
      ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap p.1, p.2) φ) * f p.2) := rfl
  have F_int (φ : 𝒮 (T'.hom S')) :
      Integrable (fun p : G E s × G E s' ↦ F p φ) (S.quotMeasure.prod S'.quotMeasure) :=
    integrable_kernel_mul_forms hk hk' a b N y f φ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝒮 (T'.hom S') →L[ℂ] ℂ, ∀ φ : 𝒮 (T'.hom S'),
      Λ φ = ∫ p : G E s × G E s', F p φ ∂S.quotMeasure.prod S'.quotMeasure :=
    exists_continuousLinearMap_apply_eq_integral (S.quotMeasure.prod S'.quotMeasure) F F_int
  let D : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] 𝒮 (T'.hom S') :=
    (T'.hom S').integrated.flip
      ((T'.hom S').schrodingerOp 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) (T'.hom S').vacElem)
  have D_apply (v : fockSpace (realSigns E (homSigns t' s'))) : D v = modDatum T' S' 𝔪 Ψ v := rfl
  refine ⟨Λ ∘L D, fun v ↦ ?_⟩
  -- by Fubini the integral over the product is the iterated integral
  rw [ContinuousLinearMap.comp_apply, D_apply, hΛ, integral_prod _ (F_int _)]
  simp only [F_apply]

variable {e : GInf E t → ℂ}

omit [WeilData E] in
/-- For a continuous `α` of compact support on the real points of the group of `T`, a moderate
weight `M` and a form `U` on `T`, the product of `α r`, `M`, `f` and `U` moved by `r` is
integrable in the two variables. -/
lemma Exchange.integrable_mul_weight_mul_forms (hk' : IsConjKernelPair k')
    (α : CompactlySupportedContinuousMap (GInf E t) ℂ) (M : S'.ModerateWeight T)
    (f : S'.Form (k' d')) (U : T.Form e) :
    Integrable (fun p : GInf E t × G E s' ↦
        α p.1 * (M.weightFn p.2 * f p.2 * U (M.comparisonMap p.2 * (p.1, 1))))
      (volume.prod S'.quotMeasure) := by
  have h_int : Integrable (⇑M.weightFn * f.val) S'.quotMeasure :=
    ((hk'.form_mem_rapidFunctions f).right.mul M.isModerate).integrable
      (M.weightFn.continuous.mul f.prop.continuous)
  simpa [mul_assoc] using U.prop.isBoundedMeasurable.integrable_mul_comp
    (α.integrable.mul_prod h_int) fun p : GInf E t × G E s' ↦ M.comparisonMap p.2 * (p.1, 1)

/-- The seesaw for one pair of forms. If the lift of `y` by the datum of `Q` is the average against
`α` of the real translates of `U`, and the weight `N` times the kernel of `p` with characters `a'`,
`b'` and finite datum `Ψ'` agrees with `M` times the kernel with `a`, `b`, `Ψ` of the lift, namely
the kernel of `Q`, then the double integral of `N`, `y`, `f` and the kernel of `p` is the average
against `α` of the periods with weight `M` of `f` against the translates of `U`. -/
lemma Exchange.integral_kernel_mul_forms_eq_integral_periodPairing
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') {a b a' b' : AutChar E} {𝔪 : Modulus E}
    {Ψ : Matrix m n 𝔪.ResidueRing → ℂ} {Ψ' : Matrix n' m' 𝔪.ResidueRing → ℂ}
    {N : S.ModerateWeight T'} {M : S'.ModerateWeight T}
    {Q : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ}
    {y : S.Form (k d)} (f : S'.Form (k' d')) {U : T.Form e}
    {α : CompactlySupportedContinuousMap (GInf E t) ℂ}
    (h_lift : lift (pairThetaKer S T a b)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s t)) Q)) y = realConv α U)
    (h_kernel : ∀ (g : G E s) (x : G E s'),
      N.weightFn g * modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x =
        M.weightFn x * modKernel S T a b 𝔪 Ψ Q g (M.comparisonMap x)) :
    ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
        (modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x * f x)
          ∂S'.quotMeasure ∂S.quotMeasure =
      ∫ r : GInf E t, α r * periodPairing hk' M r f U := by
  -- By Fubini the integral over `g` may be taken inside; by the kernel identity it is then the
  -- lift of `y` with datum `Q` at `M.comparisonMap x`.
  simp_rw [modKernel, pairTheta, periodPairing, LinearMap.mk₂_apply, ← integral_const_mul (α _)]
  rw [integral_integral_swap (integrable_kernel_mul_forms hk hk' a' b' N y f _), eq_comm,
    integral_integral_swap (integrable_mul_weight_mul_forms hk' α M f U)]
  simp_rw [mul_left_comm (α _), integral_const_mul, ← realConv.eq_1, ← h_lift, lift,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  simp only [modKernel, pairTheta] at h_kernel
  linear_combination -(y.val g * f.val x) * h_kernel g x

end

/-- Seesaw, for families indexed by `o : J` and `i : X o`. Take two edge families
(`New.Exchange.IsEdgeFamily`): characters `a` with polynomial `Φ` for `S → T`, and characters `a'`
with polynomial `Φ'` for `T' → S'`. Take forms `y o i` on `S` and `f o i` on `S'`, moderate weights
`N o i`, and finite data `Ψ' o i` on matrices over residue rings. Suppose the matched polynomials
(`New.Exchange.IsSeesawMatched`) span all polynomials. These are the ones whose kernel agrees, up to
moderate weights, with a kernel of `S → T` for some polynomial and finite data `Ψ`, such that the
`u`-weighted sums over `W o` of the periods of `f` against the real translates of the lifts of `y`
by `Φ` and `Ψ` are multiples of `c`. Then there is a single `β` such that, for every `o`, the sum
over `i ∈ W o` of `u o i` times the period (`New.Space.periodPairing`, with weight `N o i`, moved by
`r`) of `y o i` against the transposed lift `modTransposedLift` of `f o i` equals `β * c o`. -/
lemma Exchange.seesaw_periods (J : Type*) {X : J → Type}
    {a a' : J → ∀ (n : Type) [Fintype n], AutChar E} {𝔪 : J → Modulus E} {W : ∀ o : J, Finset (X o)}
    {c : J → ℂ} {k : Bool → GInf E s → ℂ} {l : Bool → GInf E t → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l' : Bool → GInf E t' → ℂ} {d d' : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ} {r : GInf E t'}
    {u : ∀ o : J, X o → ℂ} {y : ∀ o : J, X o → S.Form (k d)} {f : ∀ o : J, X o → S'.Form (k' !d')}
    {N : ∀ o : J, X o → S.ModerateWeight T'}
      {Ψ' : ∀ o : J, X o → Matrix n' m' (𝔪 o).ResidueRing → ℂ}
    (h_edge : IsEdgeFamily a k l d Φ) (h_edge' : IsEdgeFamily a' l' k' d' Φ')
    (h_span : ⊤ ≤ span ℂ {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ |
      IsSeesawMatched h_edge'.isConjKernelPair_target T (l d) a a' Φ W u c y f N Ψ' p}) :
    ∃ β : ℂ, ∀ o : J,
      ∑ i ∈ W o, u o i *
          periodPairing h_edge.isConjKernelPair_source (N o i) r (y o i)
            (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)) =
        β * c o := by
  -- For a Fock vector `v` let `L v o` be the `u o`-weighted sum over `W o` of the double integrals
  -- of the kernel of `T' → S'` against `N * y` and `f`. The family `L v` is continuous in `v`, lies
  -- on the line `ℂ ∙ c` for the matched polynomials (see-saw and Fubini), hence for all `v`; the
  -- claim is the case of a translate of `Φ'`. The characters `a'` have weights `γ`, `γ'` that do
  -- not depend on `o`.
  obtain ⟨-, hk', γ, γ', ψ, hγ, hγ', -⟩ := id h_edge'
  have hk : IsConjKernelPair k := h_edge.isConjKernelPair_source
  have h_functional (o : J) (i : X o) :
      ∃ Λ : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] ℂ,
        ∀ v : fockSpace (realSigns E (homSigns t' s')),
          Λ v = ∫ g : G E s, ∫ x : G E s', (N o i).weightFn g * y o i g *
              ((T'.hom S').θ (pairWeil T' S' (a' o m') (a' o n') ((N o i).comparisonMap g, x)
                (modDatum T' S' (𝔪 o) (Ψ' o i) v)) * f o i x) ∂S'.quotMeasure ∂S.quotMeasure :=
    exists_continuousLinearMap_eq_integral_kernel_mul_forms hk hk' (a' o m') (a' o n') (Ψ' o i)
      (N o i) (y o i) (f o i)
  choose Lᵢ hLᵢ using h_functional
  let L : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] J → ℂ :=
    .pi fun o ↦ ∑ i ∈ W o, u o i • Lᵢ o i
  have L_apply (v : fockSpace (realSigns E (homSigns t' s'))) (o : J) :
      L v o = ∑ i ∈ W o, u o i * Lᵢ o i v := by simp [L]
  have h_line (v : fockSpace (realSigns E (homSigns t' s'))) : L v ∈ ℂ ∙ c := by
    -- The preimage of the line is closed and polynomials are dense; matched ones span them.
    refine denseRange_polyVector.induction_on v
      ((closed_of_finiteDimensional _).preimage L.continuous) fun p ↦
        (span_le (p := (ℂ ∙ c).comap (L.toLinearMap ∘ₗ polyVector _))).2 ?_ (h_span mem_top)
    rintro p ⟨Q, Ψ, M, h_period, h_kernel⟩
    let U (o : J) (i : X o) : T.Form (l d) := modLift S T (a o) Φ (Ψ o i) (k d) (l d) (y o i)
    -- `P o i r` is the period of `f o i` against the lift `U o i` moved by `r`
    let P (o : J) (i : X o) (r : GInf E t) : ℂ := periodPairing hk' (M o i) r (f o i) (U o i)
    choose β hβ using show ∀ r, ∃ β : ℂ, ∀ o, ∑ i ∈ W o, u o i * P o i r = β * c o from h_period
    -- the lift with datum `Q` is the average against `α` of real translates of that with `Φ`
    obtain ⟨α, h_avg⟩ : ∃ α : CompactlySupportedContinuousMap (GInf E t) ℂ, ∀ (o : J) (i : X o),
        lift (pairThetaKer S T (a o n) (a o m))
            (modDatum S T (𝔪 o) (Ψ o i) (polyVector (realSigns E (homSigns s t)) Q)) (y o i) =
          realConv α (U o i) :=
      (h_edge.exists_lift_eq_realConv Q).imp fun α hα o i ↦ hα o S T (𝔪 o) (Ψ o i) (y o i)
    have h_int (o : J) (i : X o) : Integrable fun r : GInf E t ↦ α r * P o i r := by
      simpa [P, periodPairing, integral_const_mul] using
        (integrable_mul_weight_mul_forms hk' α (M o i) (f o i) (U o i)).integral_prod_left
    -- the see-saw: each double integral in `L` is the `α`-average of the periods of the lift
    have h_seesaw (o : J) (i : X o) : Lᵢ o i (polyVector _ p) = ∫ r, α r * P o i r :=
      (hLᵢ o i _).trans <| integral_kernel_mul_forms_eq_integral_periodPairing hk hk' (f o i)
        (h_avg o i) (h_kernel o i)
    -- average `hβ` against `α` and exchange the finite sum with the integral over `r`
    refine mem_span_singleton.2 ⟨∫ r, α r * β r, funext fun o ↦ ?_⟩
    calc (∫ r, α r * β r) * c o = ∫ r, ∑ i ∈ W o, u o i * (α r * P o i r) := by
          simp_rw [← integral_mul_const, mul_assoc, ← hβ, Finset.mul_sum, mul_left_comm _ (u ..)]
      _ = L (polyVector _ p) o := by
          rw [L_apply, integral_finsetSum _ fun i _ ↦ (h_int o i).const_mul _]
          simp_rw [integral_const_mul, h_seesaw]
  -- The transposed lift is the integral of the kernel against `f` (`coe_formLift`); translating it
  -- by `r` moves the datum (`lift_mul_right`), and only its real part (`pairWeil_integrated`, by
  -- the weights `hγ`, `hγ'`).
  have h_descent (o : J) (i : X o) :
      periodPairing hk (N o i) r (y o i)
          (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)) =
        Lᵢ o i (realPairWeil γ γ' (r, 1) (polyVector _ Φ')) := by
    have h_translate (g : G E t') :
        (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)).val (g * (r, 1)) =
          ∫ x : G E s', (T'.hom S').θ (pairWeil T' S' (a' o m') (a' o n') (g, x)
            (modDatum T' S' (𝔪 o) (Ψ' o i) (realPairWeil γ γ' (r, 1) (polyVector _ Φ')))) *
              f o i x ∂S'.quotMeasure := by
      rw [(h_edge'.isArrow_swap T' S' (Ψ' o i) o).coe_formLift, lift_mul_right]
      simp [lift, modDatum, ← Prod.mk_one_one, pairWeil_integrated]
    simp only [hLᵢ, periodPairing, LinearMap.mk₂_apply, h_translate, integral_const_mul]
  obtain ⟨β, hβ⟩ := mem_span_singleton.1 (h_line (realPairWeil γ γ' (r, 1) (polyVector _ Φ')))
  refine ⟨β, fun o ↦ ?_⟩
  simp_rw [h_descent, ← L_apply, ← hβ, Pi.smul_apply, smul_eq_mul]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridPaths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `New.GridPath`: a monotone path in one grid. `New.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `New.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `New.TwoGridPath.exists_turn`: every path but the last can be turned.
* `New.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- The only path from `(0, m)` to `(a, m)` is `row m a`, the one that stays in the row `m`. -/
lemma eq_row (p : GridPath 0 m a m) : p = row m a := by
  have h_no_down {k : ℕ} (q : GridPath 0 m k (m + 1)) : False := by grind [q.le_and_le]
  induction a with
  | zero =>
    cases p with
    | nil => rfl
    | down q => exact (h_no_down q).elim
  | succ a ih =>
    cases p with
    | down q => exact (h_no_down q).elim
    | right q => rw [row, ih q]

/-- The squares to the left of the steps down of `p` followed by `q` are those of `p` and those
of `q`. -/
lemma squares_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).squares = p.squares ∪ q.squares := by
  induction q <;> simp [append, squares, *]

/-- A square `s` to the left of a step down of a path from `(a₀, b₀)` to `(a, b)` lies to the left
of the column `a` and between the rows `b` and `b₀`. -/
lemma bounds_of_mem_squares {p : GridPath a₀ b₀ a b} {s : ℕ × ℕ} (hs : s ∈ p.squares) :
    s.1 < a ∧ b ≤ s.2 ∧ s.2 < b₀ := by
  induction p with
  | nil => simp [squares] at hs
  | down p ih => grind [squares, p.le_and_le]
  | right p ih => grind [squares]

/-- The path along a row has no step down, hence no squares. -/
lemma squares_row (m a : ℕ) : (row m a).squares = ∅ := by
  induction a <;> simp [row, squares, *]

/-- Let a path follow `q` to `(i, j + 1)`, step down to `(i, j)`, step right to `(i + 1, j)` and
follow `r`. Then the unit square with lower left corner `(i, j)` is not among the `squares` of the
path, the unit squares to the left of its steps down. -/
lemma notMem_squares_down_right_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) : (i, j) ∉ (q.down.right.append r).squares := by
  have hq : (i, j) ∉ q.squares := by grind [→ bounds_of_mem_squares]
  have hr : (i, j) ∉ r.squares := by grind [→ bounds_of_mem_squares]
  simp [squares_append, squares, hq, hr]

/-- Let a path follow `q` to `(i, j + 1)`, go to `(i + 1, j)` in two steps and follow `r`. If it
passes through `(i + 1, j + 1)` instead of `(i, j)`, then its set of `squares`, the unit squares to
the left of its steps down, gains the square with lower left corner `(i, j)`. -/
lemma squares_right_down_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) :
    (q.right.down.append r).squares = insert (i, j) (q.down.right.append r).squares := by
  have h_strip : range (i + 1) ×ˢ {j} = insert (i, j) (range i ×ˢ {j}) := by grind
  simp [squares_append, squares, h_strip]

/-- A path from `(a₀, b₀)` to `(a, b)` has a corner `(i, j)`, where it comes down and leaves to the
right, or ends with a step down, or has no step down (`b = b₀`). -/
lemma exists_corner_or_eq_down_or_eq (p : GridPath a₀ b₀ a b) :
    (∃ (i j : ℕ) (q : GridPath a₀ b₀ i (j + 1)) (r : GridPath (i + 1) j a b),
      p = q.down.right.append r) ∨
    (∃ q : GridPath a₀ b₀ a (b + 1), p = q.down) ∨
    b = b₀ := by
  induction p with
  | nil => exact .inr (.inr rfl)
  | down p _ => exact .inr (.inl ⟨p, rfl⟩)
  | @right a b p ih =>
    obtain ⟨i, j, q, r, rfl⟩ | ⟨q, rfl⟩ | hb := ih
    · exact .inl ⟨i, j, q, r.right, rfl⟩
    · exact .inl ⟨a, b, q, nil, rfl⟩
    · exact .inr (.inr hb)

end GridPath

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- The unit square with least corner `s` lies between the first path, through `(0, 0)`, and the
path `Γ` if and only if both indices of `s` are less than `Γ.diagonalIndex`, or `s` lies to the left
of a step down of `Γ.half false`, or its mirror image `s.swap` lies to the left of a step down of
`Γ.half true`. -/
lemma mem_squares : s ∈ Γ.squares ↔
    (s.1 < Γ.diagonalIndex ∧ s.2 < Γ.diagonalIndex) ∨
    s ∈ (Γ.half false).squares ∨
    s.swap ∈ (Γ.half true).squares := by
  grind [squares]

/-- Let `Γ` be a path from `(m, 0)` to `(0, m)` by steps up or left. The set `Γ.squares` of unit
squares between `Γ` and the path `first m` through `(0, 0)`, each named by its corner `(i, j)` with
the least indices, has only members with `i, j < m`. -/
lemma squares_subset (Γ : TwoGridPath m) : Γ.squares ⊆ range m ×ˢ range m := by
  rintro ⟨i, j⟩ hs
  suffices i < m ∧ j < m by simpa
  have hl : Γ.diagonalIndex ≤ m := Γ.diagonalIndex_le
  obtain ⟨hi : i < Γ.diagonalIndex, hj : j < Γ.diagonalIndex⟩ | h_false | h_true :=
    mem_squares.mp hs
  · omega
  · obtain ⟨hi : i < Γ.diagonalIndex, -, hj : j < m⟩ := GridPath.bounds_of_mem_squares h_false
    omega
  · obtain ⟨hj : j < Γ.diagonalIndex, -, hi : i < m⟩ := GridPath.bounds_of_mem_squares h_true
    omega

/-- No unit square lies between the first path, through `(0, 0)`, and itself. -/
lemma squares_first : (first m).squares = ∅ := by
  grind [squares, first, → GridPath.bounds_of_mem_squares]

/-- For the last path `last m`, the one through `(m, m)`, the set `(last m).squares` is exactly the
`(i, j)` with `i, j < m`, that is `range m ×ˢ range m`. -/
lemma squares_last : (last m).squares = range m ×ˢ range m := by
  simp [squares, last, GridPath.squares_row]

/-- Let `Γ` and `Γ'` be paths in `TwoGridPath m` with `Γ.Turn s Γ'`. Then `s ∉ Γ.squares`, and
`Γ'.squares` is `Γ.squares` with `s` inserted. -/
lemma Turn.squares_eq (h_turn : Γ.Turn s Γ') :
    s ∉ Γ.squares ∧ Γ'.squares = insert s Γ.squares := by
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    obtain ⟨-, hb : Γ.diagonalIndex ≤ b⟩ := r.le_and_le
    have h_notMem : (a, b) ∉ (Γ.half z).squares := by
      simpa [hΓ] using GridPath.notMem_squares_down_right_append q r
    have h_notMem_swap (z' : Bool) : (b, a) ∉ (Γ.half z').squares := by
      grind [→ GridPath.bounds_of_mem_squares]
    have h_insert : (q.right.down.append r).squares = insert (a, b) (Γ.half z).squares := by
      simp [hΓ, GridPath.squares_right_down_append]
    constructor
    · cases z <;> simp [mem_squares, hb.not_gt, h_notMem, h_notMem_swap]
    · cases z <;> simp [squares, h_insert]
  | @diagonal j q =>
    have h_notMem (z : Bool) : (j, j) ∉ (q z).down.squares :=
      fun h_mem ↦ lt_irrefl j (GridPath.bounds_of_mem_squares h_mem).1
    have h_block : range (j + 1) ×ˢ range (j + 1) = insert (j, j)
        (range j ×ˢ range j ∪ range j ×ˢ {j} ∪ (range j ×ˢ {j}).image Prod.swap) := by
      rw [image_swap_product]
      grind
    refine ⟨by simp [mem_squares, h_notMem], ?_⟩
    simp only [squares, GridPath.squares, h_block, image_union, insert_union]
    ac_rfl

/-- If a path from `(m, 0)` to `(0, m)` has a turn at the node `s = (i, j)`, then `i, j < m`. -/
lemma Turn.mem_product (h_turn : Γ.Turn s Γ') : s ∈ range m ×ˢ range m := by
  obtain ⟨-, h_eq⟩ := h_turn.squares_eq
  exact Γ'.squares_subset (by simp [h_eq])

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `i < j`. The turn takes place in `Γ.half false`, the part
of `Γ` after the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, read backwards from `(0, m)`.
This half splits as a path `q` to `(i, j + 1)`, a step down, a step right and a path `r` to the
diagonal. The path `Γ'` has these two steps exchanged, and has the same diagonal node and the same
other half. -/
lemma Turn.exists_corner_of_lt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hij : i < j) :
    ∃ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half false = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half false (q.right.down.append r)⟩ := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · exact ⟨q, r, hΓ, rfl⟩
    · omega
  | diagonal q => grind

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `j < i`. The turn takes place in `Γ.half true`, the part
of `Γ` from `(m, 0)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, recorded with the
two indices exchanged, so that the node `(i, j)` appears as `(j, i)`. This half splits as a path
`q` to `(j, i + 1)`, a step down, a step right and a path `r` to the diagonal. The path `Γ'` has
these two steps exchanged, and has the same diagonal node and the same other half. -/
lemma Turn.exists_half_true_eq_of_gt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hji : j < i) :
    ∃ (q : GridPath 0 m j (i + 1)) (r : GridPath (j + 1) i Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half true = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half true (q.right.down.append r)⟩ := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · omega
    · exact ⟨q, r, hΓ, rfl⟩
  | diagonal q => grind

/-- A turn at `(j, j)` takes place on the diagonal: both halves reach `(j, j + 1)`, and their last
step, down to `(j, j)`, is replaced by the step right to `(j + 1, j + 1)`. -/
lemma Turn.exists_eq_down_and_eq_right {j : ℕ} (h_turn : Γ.Turn (j, j) Γ') :
    ∃ q : Bool → GridPath 0 m j (j + 1),
      Γ = ⟨j, fun z : Bool ↦ (q z).down⟩ ∧
      Γ' = ⟨j + 1, fun z : Bool ↦ (q z).right⟩ := by
  generalize hs : (j, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    grind
  | diagonal q =>
    cases hs
    exact ⟨q, rfl, rfl⟩

/-- Every path `Γ` from `(m, 0)` to `(0, m)` by steps up or left, other than `last m`, has a
turn. -/
lemma exists_turn (hΓ : Γ ≠ last m) : ∃ (s : ℕ × ℕ) (Γ' : TwoGridPath m), Γ.Turn s Γ' := by
  by_cases h_corner : ∃ (z : Bool) (a b : ℕ) (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex), Γ.half z = q.down.right.append r
  · obtain ⟨z, a, b, q, r, h_eq⟩ := h_corner
    exact ⟨_, _, .inner Γ z q r h_eq⟩
  obtain ⟨l, half⟩ := Γ
  obtain rfl | hl := eq_or_ne l m
  · obtain rfl : half = fun _ : Bool ↦ .row l l := funext fun z ↦ (half z).eq_row
    exact absurd rfl hΓ
  -- Without corners, and below the last row, both halves end with a step down.
  have h_down (z : Bool) : ∃ q : GridPath 0 m l (l + 1), half z = q.down := by
    obtain h_has_corner | h_ends_down | h_last_row := (half z).exists_corner_or_eq_down_or_eq
    · exact absurd ⟨z, h_has_corner⟩ h_corner
    · exact h_ends_down
    · exact absurd h_last_row hl
  choose q hq using h_down
  obtain rfl : half = fun z ↦ (q z).down := funext hq
  exact ⟨(l, l), ⟨l + 1, fun z ↦ (q z).right⟩, .diagonal q⟩

/-- Let a property of a path and a finite set of index pairs hold for the last path, through
`(m, m)`, and the empty set. Suppose that for each turn at `s` from `Γ` to `Γ'` and each set `T`
without `s`, it passes from `Γ'` and `T` to `Γ` and `insert s T`. Then it holds for the first path,
through `(0, 0)`, and the set of all `(i, j)` with `i, j < m`. -/
lemma turn_induction {motive : TwoGridPath m → Finset (ℕ × ℕ) → Prop} (h_last : motive (last m) ∅)
    (h_turn : ∀ (Γ : TwoGridPath m) (s : ℕ × ℕ) (Γ' : TwoGridPath m) (T : Finset (ℕ × ℕ)),
      Γ.Turn s Γ' → s ∉ T → motive Γ' T → motive Γ (insert s T)) :
    motive (first m) (range m ×ˢ range m) := by
  -- Induction on the number of squares between `Γ` and the last path.
  suffices h_above_path : ∀ (k : ℕ) (Γ : TwoGridPath m),
      #(range m ×ˢ range m \ Γ.squares) = k → motive Γ (range m ×ˢ range m \ Γ.squares) by
    simpa [squares_first] using h_above_path _ (first m) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Γ hk
    obtain rfl | h_ne := eq_or_ne Γ (last m)
    · simpa [squares_last] using h_last
    obtain ⟨s, Γ', hΓΓ' : Γ.Turn s Γ'⟩ := exists_turn h_ne
    obtain ⟨hs : s ∉ Γ.squares, h_eq : Γ'.squares = insert s Γ.squares⟩ := hΓΓ'.squares_eq
    have h_new : s ∉ range m ×ˢ range m \ Γ'.squares := by simp [h_eq]
    have h_above : range m ×ˢ range m \ Γ.squares =
        insert s (range m ×ˢ range m \ Γ'.squares) := by
      rw [h_eq, sdiff_insert, insert_erase (mem_sdiff.mpr ⟨hΓΓ'.mem_product, hs⟩)]
    rw [h_above] at hk ⊢
    exact h_turn Γ s Γ' _ hΓΓ' h_new (ih _ (by simp [← hk, h_new]) Γ' rfl)

end TwoGridPath

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.SquareLaw
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite square law for theta lifts: special data, matched functions and Fourier form

This is linear algebra over a finite ring `R` with a multiplicative character `χ`, behind the
commuting squares of theta lifts. A square law relates a function `L` on `a × n` matrices to a
function `L'` on `n × b` matrices. The rule for a square is the law written out for the weights `p`
and `nextDatum p`, and a second identity follows by applying the rule to a Fourier transform.

## Main definitions and results

* `New.Exchange.SquareLaw`: `L` and `L'` transform by `χ ∘ det`, and `∑ Ψ L' = c ∑ Φ L` for all
  matched functions `Φ`, `Ψ`.
* `New.Exchange.pointDatum`, `New.Exchange.nextDatum`: the point datum, which is the indicator
  function of the matrix `(1; 0)`, and the datum built from a function `p` on `n × a` matrices,
  which has the value `p (-η)`, divided by the number of blocks `s`, at `(η s; 0 1)`.
* `New.Exchange.SquareLaw.sum_eq_nextDatum`: the square law for `p` and `nextDatum p`.
* `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`: for primitive characters and
  the shapes `n = N`, `a = N ⊕ T`, `b = T`, an identity of the same kind between the Fourier
  transforms of the weights, with a constant of known modulus in place of the group orders.

Notions from other files:
* `New.firstCols e k`, `New.invLastRows e k`: for `k` invertible and indices split by
  `e : b ⊕ a ≃ n`, the columns `b` of `k` and the rows `a` of `k⁻¹`.
* `New.AreMatched ⊤ e χ Φ Ψ`: `Φ` vanishes off the matrices `invLastRows e k`, `Ψ` vanishes off the
  matrices `firstCols e k`, and `Φ (invLastRows e k) = χ (det k) Ψ (firstCols e k)` for all `k`.
* `New.inclMatrix R u`: for a map `u : m → n` of index sets, the `n × m` matrix whose `j`-th column
  is the standard basis vector of index `u j`.
* `New.Exchange.matrixFourier ψ f`: the function `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`.
* `New.Exchange.IsPrimitiveMulChar χ`: for every `a ≠ 0` some `χ (1 + c * a)` is neither `0` nor
  `1`.

## Relation to the literature

See `New.Determinant.Exchange.OneSquare` and `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section SquareLaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

/-! ### The square law and the data -/

/-- A sum over matrices with rows `N ⊕ n` is a double sum over the two blocks of rows. -/
lemma sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w : Matrix (N ⊕ n) a R, f w = ∑ y : Matrix N a R, ∑ z : Matrix n a R, f (fromRows y z) := by
  have h_bij : Bijective fun w : Matrix N a R × Matrix n a R ↦ fromRows w.1 w.2 :=
    ⟨fromRows_inj.uncurry, fun w ↦ ⟨(w.toRows₁, w.toRows₂), w.fromRows_toRows⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type _)

/-- A sum over matrices with columns `N ⊕ n` is a double sum over the two blocks of columns. -/
lemma sum_eq_sum_fromCols (f : Matrix a (N ⊕ n) R → ℂ) :
    ∑ w : Matrix a (N ⊕ n) R, f w = ∑ z : Matrix a n R, ∑ y : Matrix a N R, f (fromCols y z) := by
  have h_bij : Bijective fun w : Matrix a N R × Matrix a n R ↦ fromCols w.1 w.2 :=
    ⟨fromCols_inj.uncurry, fun w ↦ ⟨(w.toCols₁, w.toCols₂), w.fromCols_toCols⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type_right _)

variable [CommRing R]

/-! ### Consequences of the square law -/

/-! ### The matched function of a function, and blocks of invertible matrices -/

omit [Fintype R] in
lemma blockInlGL_sumEmpty (g : GL b R) : blockInlGL (sumEmpty b Empty) g = g := by
  simp [Units.ext_iff, ← ext_iff]

variable {χ : MulChar R ℂ} {e : b ⊕ a ≃ n} {Φ Φ' : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ}

omit [Fintype R] in
/-- If the rows `a` of `γ⁻¹` and `γ'⁻¹` agree, then the columns `b` of `γ'` are those of `γ`
multiplied on the right by an invertible `h` with `det γ' = det γ * det h`. -/
lemma exists_firstCols_eq_mul_of_invLastRows_eq {γ γ' : GL n R}
    (h_eq : invLastRows e γ = invLastRows e γ') :
    ∃ h : GL b R, firstCols e γ' = firstCols e γ * h.val ∧ γ'.val.det = γ.val.det * h.val.det := by
  have h_cols : firstCols e γ * (invFirstRows e γ * firstCols e γ') = firstCols e γ' :=
    firstCols_mul_invFirstRows_mul e γ (by rw [h_eq, invLastRows_mul_firstCols])
  have h_cols' : firstCols e γ' * (invFirstRows e γ' * firstCols e γ) = firstCols e γ :=
    firstCols_mul_invFirstRows_mul e γ' (by rw [← h_eq, invLastRows_mul_firstCols])
  let h : GL b R :=
    { val := invFirstRows e γ * firstCols e γ'
      inv := invFirstRows e γ' * firstCols e γ
      val_inv := by rw [Matrix.mul_assoc, h_cols', invFirstRows_mul_firstCols]
      inv_val := by rw [Matrix.mul_assoc, h_cols, invFirstRows_mul_firstCols] }
  refine ⟨h, h_cols.symm, ?_⟩
  let d : R := ((fromRows (invFirstRows e γ) (invLastRows e γ)).submatrix e.symm id).det
  have h_one : d * γ.val.det = 1 := by
    rw [det_fromRows_invLastRows, invFirstRows_mul_firstCols, det_one]
  have h_mixed : d * γ'.val.det = h.val.det := by simp only [d, h, h_eq, det_fromRows_invLastRows]
  linear_combination γ.val.det * h_mixed - γ'.val.det * h_one

omit [Fintype R] in
/-- If `Ψ` vanishes off the matrices `firstCols e γ` (the columns `b` of an invertible `γ`) and
satisfies `χ (det h) Ψ (y h) = Ψ y` for invertible `b × b` matrices `h`, then `Φ = matchOf χ e Ψ` is
matched with `Ψ`: it vanishes off the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`) and has
there the value `χ (det γ) Ψ (firstCols e γ)`. -/
lemma areMatched_matchOf
    (h_supp : ∀ y : Matrix n b R, Ψ y ≠ 0 → ∃ γ : GL n R, y = firstCols e γ)
    (h_right_mul : ∀ (y : Matrix n b R) (h : GL b R), χ h.val.det * Ψ (y * h.val) = Ψ y) :
    AreMatched ⊤ e χ (matchOf χ e Ψ) Ψ := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun γ _ ↦ ?_⟩
  · by_contra h_off
    exact hx (extend_apply' _ _ x fun ⟨γ, hγ⟩ ↦ h_off ⟨γ, by simp [mem_intGL], hγ.symm⟩)
  · simpa [mem_intGL] using h_supp y hy
  · have h_fact : FactorsThrough (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ))
        (invLastRows e) := fun γ γ' h_eq ↦ by
      obtain ⟨h, h_cols, h_det⟩ := exists_firstCols_eq_mul_of_invLastRows_eq h_eq
      calc _ = χ γ.val.det * (χ h.val.det * Ψ (firstCols e γ * h.val)) := by rw [h_right_mul]
        _ = χ γ'.val.det * Ψ (firstCols e γ') := by rw [h_cols, h_det, map_mul, mul_assoc]
    exact h_fact.extend_apply _ γ

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- If `Φ` and `Φ'` are both matched with `Ψ` (`AreMatched ⊤ e χ`), then `Φ = Φ'`. Both vanish off
the matrices `invLastRows e γ` (the rows `a` of `γ⁻¹`), for invertible `γ`. There both take the
value `χ (det γ) * Ψ (firstCols e γ)`. -/
lemma _root_.GRHReadable.New.AreMatched.unique [DecidableEq R]
    (hΦ : AreMatched ⊤ e χ Φ Ψ) (hΦ' : AreMatched ⊤ e χ Φ' Ψ) :
    Φ = Φ' := by
  funext x
  by_cases hx : ∃ γ ∈ intGL n ⊤, x = invLastRows e γ
  · obtain ⟨γ, hγ, rfl⟩ := hx
    rw [hΦ.apply_eq γ hγ, hΦ'.apply_eq γ hγ]
  · rw [of_not_not (mt (hΦ.supp_left x) hx), of_not_not (mt (hΦ'.supp_left x) hx)]

omit [Fintype R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Let `e : b ⊕ a ≃ n` split the index set `n` into `b` and `a`, let `Φ` be a function on `a × n`
matrices and `Ψ` one on `n × b` matrices over `R`, and let `g` be invertible. Suppose that they are
matched over all of `R` (the `⊤`): they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of
`γ`, for invertible `γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Then `x ↦ c χ (det g) Φ (x g)` and
`y ↦ c Ψ (g⁻¹ y)` are matched functions. -/
lemma _root_.GRHReadable.New.AreMatched.translate
    (h_matched : AreMatched (⊤ : Subring R) e χ Φ Ψ) (c : ℂ) (g : GL n R) :
    AreMatched (⊤ : Subring R) e χ (fun x : Matrix a n R ↦ c * χ g.val.det * Φ (x * g.val))
      fun y : Matrix n b R ↦ c * Ψ (g⁻¹.val * y) := by
  have h_rows (k γ : GL n R) : invLastRows e γ * k.val = invLastRows e (k⁻¹ * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_cols (k γ : GL n R) : k.val * firstCols e γ = firstCols e (k * γ) := by
    simp [← ext_iff, Matrix.mul_apply]
  have h_mem_top (γ : GL n R) : γ ∈ intGL n (⊤ : Subring R) := by simp [mem_intGL]
  refine ⟨fun x h_ne ↦ ?_, fun y h_ne ↦ ?_, fun γ _ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_left (x * g.val) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simpa [← hγ] using h_rows g⁻¹ γ⟩
  · obtain ⟨γ, -, hγ⟩ := h_matched.supp_right (g⁻¹.val * y) (right_ne_zero_of_mul h_ne)
    exact ⟨g * γ, h_mem_top _, by simp [← h_cols, ← hγ]⟩
  · have h_det : γ.val.det = g.val.det * (g⁻¹ * γ).val.det := by simp [← det_mul]
    rw [h_rows, h_cols, h_matched.apply_eq _ (h_mem_top _), h_det, map_mul]
    ring

omit [Fintype N] in
/-- Let `k` be invertible. If `firstCols e k` has a left inverse `s` whose columns indexed by an
injection `f` vanish, then the columns indexed by `f` of `invLastRows e k` form a matrix with a left
inverse. -/
lemma hasLeftInv_submatrix_invLastRows (k : GL n R) {s : Matrix b n R}
    (hs : s * firstCols e k = 1) {f : N → n} (hf : Injective f) (h_zero : s.submatrix id f = 0) :
    HasLeftInv ((invLastRows e k).submatrix id f) := by
  -- The square matrix `P` with rows `s`, `invLastRows e k` has determinant inverse to `det k`. In
  -- `P⁻¹ P = 1`, read at the columns `f`, the rows `s` of `P` contribute nothing.
  let P : Matrix n n R := (fromRows s (invLastRows e k)).submatrix e.symm id
  have h_det : P.det * k.val.det = 1 := by rw [det_fromRows_invLastRows, hs, det_one]
  have h_inv : P⁻¹ * P = 1 := nonsing_inv_mul P (.of_mul_eq_one k.val.det h_det)
  have h_entry (t : b) (j : N) : s t (f j) = 0 := ext_iff.2 h_zero t j
  refine ⟨P⁻¹.submatrix f (e ∘ .inr), Matrix.ext fun i j ↦ ?_⟩
  simpa [P, Matrix.mul_apply, ← e.sum_comp, h_entry, Matrix.one_apply, hf.eq_iff]
    using ext_iff.2 h_inv (f i) (f j)

/-- Let `e` split the index set `N ⊕ n` into `b` and `a` and let `k` be invertible. Consider the
columns `b` of `k` (`firstCols e k`) and the rows `a` of `k⁻¹` (`invLastRows e k`). If the rows `N`
of the former have a left inverse, so have the columns `n` of the latter, and likewise with `N` and
`n` exchanged. -/
lemma hasLeftInv_toCols_of_hasLeftInv_toRows (e : b ⊕ a ≃ N ⊕ n) (k : GL (N ⊕ n) R) :
    (HasLeftInv (firstCols e k).toRows₁ → HasLeftInv (invLastRows e k).toCols₂) ∧
    (HasLeftInv (firstCols e k).toRows₂ → HasLeftInv (invLastRows e k).toCols₁) := by
  -- Extend the given left inverse `L` by zero to a left inverse `s` of `firstCols e k`. Stacking
  -- `s` on `invLastRows e k` gives an invertible matrix with a zero block in the rows `s`, so the
  -- columns of `invLastRows e k` under this block have a left inverse
  -- (`hasLeftInv_submatrix_invLastRows`).
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have h_ext : fromCols L (0 : Matrix b n R) * firstCols e k = 1 := by
      simpa [← ext_iff, Matrix.mul_apply] using hL
    have h_zero : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr = 0 := toCols₂_fromCols L 0
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inr_injective h_zero
  · have h_ext : fromCols (0 : Matrix b N R) L * firstCols e k = 1 := by
      simpa [← ext_iff, Matrix.mul_apply] using hL
    have h_zero : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl = 0 := toCols₁_fromCols 0 L
    exact hasLeftInv_submatrix_invLastRows k h_ext Sum.inl_injective h_zero

omit [Fintype R] in
/-- Let any two elements `r`, `s` of `R` be multiples of `(1 - ε) r + ε s` for some idempotent `ε`
(the hypothesis `hR`), and let `e` split the index set `N ⊕ n` into `b` and `a`. If the rows `N` or
the rows `n` of an `(N ⊕ n) × b` matrix `y` have a left inverse, then `y` is the block
`firstCols e γ` of the columns `b` of an invertible matrix `γ`. -/
lemma exists_eq_firstCols (hR : IsValuationPair (⊤ : Subring R)) (e : b ⊕ a ≃ N ⊕ n)
    {y : Matrix (N ⊕ n) b R} (h_leftInv : HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂) :
    ∃ γ : GL (N ⊕ n) R, y = firstCols e γ := by
  obtain ⟨M, hM⟩ : HasLeftInv y := by
    obtain ⟨M, hM⟩ | ⟨M, hM⟩ := h_leftInv
    · exact ⟨fromCols M 0, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
    · exact ⟨fromCols 0 M, by simpa [← ext_iff, Matrix.mul_apply] using hM⟩
  have h_prim : IsPrimitiveMatrix ⊤ y := ⟨fun _ _ ↦ trivial, M, fun _ _ ↦ trivial, hM⟩
  simpa [mem_intGL] using (hR.exists_firstCols_iff e).2 h_prim

end New.Exchange

end SquareLaw

/-!
## The square law after Fourier transform

`New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum` is the second of two identities
over a finite ring `R` deduced from the square law `New.Exchange.SquareLaw`. It is the first,
`New.Exchange.SquareLaw.sum_eq_nextDatum`, applied to a Fourier transform
(`New.Exchange.matrixFourier`); the Gauss sum of `χ ∘ det`
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`) gives the constant, through
`New.Exchange.exists_sum_matrixFourier_nextDatum_eq`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-! ### Edges and identifications of spaces -/

/-- The step from the node `(i, j)` to `(i + 1, j)` of grid `z`, for `i + 1, j ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). The real Schwartz datum is the Fock
vector of `gridHarmonic`, a harmonic polynomial that is a highest weight vector for the lowest
`K`-types of both parameters. -/
lemma isEdgeFamily_grid_succ_left {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) z i) (D.gridKernel z i j)
      (D.gridKernel z (i + 1) j) true (D.gridHarmonic 0 true z i z i j (i + 1) j) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) z i) true
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z (i + 1) j))
    (D.paramsCorrespond_grid_succ_left z i j hi hj)

/-- The step from the node `(i, j)` to `(i, j + 1)` of grid `z`, for `i, j + 1 ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). -/
lemma isEdgeFamily_grid_succ_right {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i ≤ D.m) (hj : j + 1 ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) (!z) j) (D.gridKernel z i j)
      (D.gridKernel z i (j + 1)) false (D.gridHarmonic 0 false (!z) j z i j i (j + 1)) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) (!z) j) false
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i (j + 1)))
    (D.paramsCorrespond_grid_succ_right z 0 i j hi hj (.inl rfl))

/-! ### Transposed lifts and lifts -/

end GridDefs

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

namespace IsSumOfRootsOfUnity

variable {N N' : ℕ} {z u : ℂ}

lemma zero : IsSumOfRootsOfUnity N 0 := ⟨0, by simp, by simp, rfl⟩

lemma mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

lemma mul_left (hz : IsSumOfRootsOfUnity N z) (hu : IsOfFinOrder u) :
    IsSumOfRootsOfUnity N (u * z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map (u * ·), by simpa using h_card, ?_, by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']⟩
  simpa using fun d hd ↦ hu.mul (h_root d hd)

/-- A sum over a finite type `X` of numbers that are sums of at most `N` roots of unity is a sum of
at most `card X * N` roots of unity. -/
lemma sum {X : Type*} [Fintype X] {f : X → ℂ} (hf : ∀ x : X, IsSumOfRootsOfUnity N (f x)) :
    IsSumOfRootsOfUnity (card X * N) (∑ x : X, f x) := by
  have h_exists : ∀ x : X,
      ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = f x := hf
  choose s h_card h_root h_sum using h_exists
  refine ⟨∑ x : X, s x, ?_, fun c hc ↦ ?_, by simp [Multiset.sum_sum, h_sum]⟩
  · simpa [Multiset.card_sum] using sum_le_card_nsmul univ _ N fun x _ ↦ h_card x
  · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hc
    exact h_root x c hx

end IsSumOfRootsOfUnity

namespace Data

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

variable {ϑ}

variable {w : Finset (GridNode × GridNode)} {S : EdgeTuple ϑ}

lemma IsPathDatum.mono {N N' : ℕ} {Ψ : EdgeTuple ϑ → ℂ} (hΨ : IsPathDatum N w Ψ) (hN : N ≤ N') :
    IsPathDatum N' w Ψ :=
  { hΨ with isSumOfRootsOfUnity S := (hΨ.isSumOfRootsOfUnity S).mono hN }

lemma tupleAction_one (S : EdgeTuple ϑ) : tupleAction 1 S = S := by
  funext e
  simp [tupleAction]

lemma mem_tuplesOn : S ∈ tuplesOn ϑ w ↔ ∀ e : GridNode × GridNode, e ∉ w → S e = 0 := by
  simp only [tuplesOn, mem_image, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ ⟨fun e ↦ S e, funext fun e ↦ ?_⟩⟩
  · rintro ⟨x, rfl⟩ e he
    simp [updateFinset, he]
  · by_cases he : e ∈ w <;> simp [updateFinset, he, hS e]

/-- Let `edges` be a finite set of pairs of nodes and `e` a pair not in it; `tuplesOn ϑ edges` is
the set of tuples of matrices modulo `𝔪 = gridModulus ϑ` that vanish outside `edges`. A sum over
the tuples on `insert e edges` is a sum over the tuples on `edges` and over the matrix at `e`. -/
lemma sum_tuplesOn_insert {edges : Finset (GridNode × GridNode)} {e : GridNode × GridNode}
    {M : Type*} [AddCommMonoid M] (he : e ∉ edges) (F : EdgeTuple ϑ → M) :
    ∑ S ∈ tuplesOn ϑ (insert e edges), F S =
      ∑ S ∈ tuplesOn ϑ edges,
        ∑ y : Matrix (D.NodeIndex e.2) (D.NodeIndex e.1) (gridModulus ϑ).ResidueRing,
          F (update S e y) := by
  rw [← sum_product']
  -- split off the matrix at `e`; the inverse map puts it back
  refine sum_nbij' (fun S ↦ (update S e 0, S e)) (fun p ↦ update p.1 e p.2)
    (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ by simp) (fun p hp ↦ ?_) fun S _ ↦ by simp
  · refine mem_product.2 ⟨mem_tuplesOn.2 fun e' he' ↦ ?_, mem_univ _⟩
    show update S e 0 e' = 0
    grind [mem_tuplesOn]
  · refine mem_tuplesOn.2 fun e' he' ↦ ?_
    show update p.1 e p.2 e' = 0
    grind [mem_tuplesOn]
  · have h_zero : p.1 e = 0 := mem_tuplesOn.1 (mem_product.1 hp).1 e he
    simp [← h_zero]

end Data

open _root_.GRHReadable.New.Data _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {S S' : EdgeTuple ϑ}
  {z : Bool} {a₀ b₀ a b a' b' m : ℕ}

namespace GridPath

lemma edges_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).edges z = p.edges z ∪ q.edges z := by
  induction q with
  | nil => simp [append, edges]
  | down q ih | right q ih => simp [append, edges, ih]

/-- The map on forms along a concatenation of two paths is the composite of the two maps. -/
lemma formMap_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).formMap S z = q.formMap S z ∘ₗ p.formMap S z := by
  induction q with
  | nil => simp [append, formMap]
  | down q ih | right q ih => simp [append, formMap, ih, LinearMap.comp_assoc]

/-- The map on forms along a path depends only on the matrices at the edges of the path. -/
lemma formMap_congr (p : GridPath a₀ b₀ a b) (h_edges : ∀ e ∈ p.edges z, S e = S' e) :
    p.formMap S z = p.formMap S' z := by
  induction p with
  | nil => rfl
  | down p ih | right p ih =>
    simp only [edges, Finset.forall_mem_insert] at h_edges
    obtain ⟨h_last, h_old⟩ := h_edges
    rw [formMap, formMap, h_last, ih h_old]

/-- Both ends of an edge `(u, v)` of a path from `(a₀, b₀)` to `(a, b)` lie in the grid `z` of the
path and in the rectangle spanned by its ends: the pairs of indices satisfy
`(a₀, b) ≤ u.2 ≤ v.2 ≤ (a, b₀)` in the componentwise order. -/
lemma eq_and_le_of_mem_edges {p : GridPath a₀ b₀ a b} {u v : GridNode} (he : (u, v) ∈ p.edges z) :
    u.1 = z ∧
      v.1 = z ∧
      (a₀, b) ≤ u.2 ∧
      u.2 ≤ v.2 ∧
      v.2 ≤ (a, b₀) := by
  -- The edge is the last step, bounded by `GridPath.le_and_le`, or an edge of the shorter path.
  induction p with
  | nil => simp [edges] at he
  | @down a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b + 1 ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, le_trans (by simp) h_lower, h_step, h_upper⟩
  | @right a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, h_lower, h_step, h_upper.trans (by simp)⟩

end GridPath

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.TwistedRatio
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `ν ϑ`, so the ratio of the absolute values of the
twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `ν ϑ`. `New.Data.CriticalPair.exists_algPart_eq_mul_L` states the value
  with the positivity.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`, with the `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.exists_ofAlgForm_trivialLift_eq_smul_lift`,
  `New.Data.CriticalPair.formAction_trivialLift`: the lift is a nonzero multiple of the theta lift
  of the constant function `1`, and the finite group of rank one at the chosen places fixes it.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open _root_.Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

lemma one_le_cast_z (p : D.CriticalPair) : (1 : ℝ) ≤ p.z := mod_cast p.z_mem.left

/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on `D.Φ` with `c = p.negWeight`, is not zero, as `1 ≤ z ≤ c(v)` for every
`v`. -/
lemma neg_negWeight_ne_zero (p : D.CriticalPair) : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  refine Function.ne_iff.2 ⟨1, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight 1)

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  -- The weight `-c` of `ν` is not zero and `ϑ` has weight zero, so neither `L`-value vanishes.
  have h_num : (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
    refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
      (D.finite_isChosen.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
    simpa using p.neg_negWeight_ne_zero
  have h_den : p.character⁻¹.L {w | D.IsChosen w} p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero D.finite_isChosen (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      p.one_le_cast_z
  simpa [ratio] using And.intro h_num h_den

end New.Data.CriticalPair

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P}

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma CriticalPair.ratio_lowerPoint (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) {z : ℕ}
    (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by
  simp only [ratio, lowerPoint, inf_of_le_left (mem_Icc.1 hz).right,
    sup_of_le_right (mem_Icc.1 hz).left]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma CriticalPair.lValueProd_eq_mul_prod_ratio_sq (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.Moduli
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q. Heights are
stated with `New.HeightLe c y`: the family y, indexed by the ι : ℂ ≅ ℚ̄_l, has height at most c.

## Main definitions and results

* `New.Data.lRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

/-- The residue ring of the modulus ϖ^e·Q attached to ϑ, with (ϖ) the product of the chosen places,
has order (∏ N w)^e · ∏_{w ∈ Q} N w, the first product running over the chosen places w. -/
lemma card_residueRing_twistModulus (e : ℕ) (ϑ : D.TameChar) :
    Fintype.card (D.twistModulus ϑ e).ResidueRing =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).q) ^ e * ϑ.normQ := by
  -- the places of `Q` in `D.levelPlaces ϑ` are the elements of `ϑ.Q`
  have h_twist :
      ∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q = ϑ.normQ :=
    prod_coe_sort ϑ.Q FinPlace.q
  rw [LevelPlaces.card_levelModulus_residueRing, h_twist]
  rfl

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
lemma CriticalPair.L_inv (p : D.CriticalPair) :
    p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} =
      p.character.L {w : FinPlace D.E | D.IsChosen w} :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- For the character `ν` of a critical pair and a tame character `ϑ` of modulus `Q`, the character
`ν ϑ` and its inverse have the same `L`-function away from the chosen places, the places of `Q` and
their conjugates. -/
lemma CriticalPair.L_mul_inv (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  simp [p.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h))]

/-- For a pair `p = (ν, z)`, the number `lRatioProd` is the product over `1 ≤ i ≤ z` of the ratios
`CriticalPair.ratio` `= |L(i, (ν ϑ)⁻¹)| / |L(i, ν⁻¹)|` of the pairs `p.lowerPoint i = (ν, i)`; the
sign argument of `CriticalPair.ratio` has its default value `1`. -/
lemma CriticalPair.ofReal_lRatioProd (p : D.CriticalPair) (ϑ : D.TameChar) :
    (D.lRatioProd p.character p.z ϑ : ℂ) = ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [lRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by simp [CriticalPair.ratio, CriticalPair.lowerPoint,
    mem_Icc.1 hz]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and `D.lRatioProd ν z ϑ ^ 2`, the square of the product of ratios
of Hecke L-values. -/
lemma CriticalPair.lValueProd_mul_inv_eq (p : D.CriticalPair) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z ϑ ^ 2 := by
  have h_inv : lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
            (D.lRatioProd p.character p.z ϑ : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- If `c` has absolute value `f` up to a norm power and `c'` has absolute value `f'` up to a norm
power, then `c * c'` has absolute value `f * f'` up to a norm power. -/
lemma HasAbsUpToNormPower.mul (hcf : D.HasAbsUpToNormPower c f)
    (hcf' : D.HasAbsUpToNormPower c' f') : D.HasAbsUpToNormPower (c * c') (f * f') := by
  obtain ⟨C, k, hc⟩ := hcf
  obtain ⟨C', k', hc'⟩ := hcf'
  refine ⟨C * C', k + k', fun ϑ ↦ ?_⟩
  have h_ne : (ϑ.normQ : ℝ) ≠ 0 := by
    simp [prod_eq_zero_iff]
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, hc, hc', zpow_add₀ h_ne]
  ring

/-- A function of the twist whose squared norm is a constant times a power of the norm of `𝔪 = ϖᵉ Q`
has absolute value `1` up to a norm power. -/
lemma HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow (e : ℕ) (C : ℝ) (k : ℤ)
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * card (D.twistModulus ϑ e).ResidueRing ^ k) :
    D.HasAbsUpToNormPower c 1 := by
  refine ⟨C * (((∏ i, (D.chosenPlace i).q) ^ e : ℕ) : ℝ) ^ k, k, fun ϑ ↦ ?_⟩
  simp [hc, card_residueRing_twistModulus, mul_zpow, mul_assoc]

lemma HasAbsUpToNormPower.one : D.HasAbsUpToNormPower 1 1 := ⟨1, 0, by simp⟩

/-- If each `γ a` has absolute value `F a` up to a norm power, then the product of the `γ a` has as
absolute value up to a norm power the product of the `F a`. -/
lemma HasAbsUpToNormPower.prod {A : Type} {s : Finset A} {γ : A → D.MFoldTwist → ℂ}
    {F : A → D.MFoldTwist → ℝ} (h : ∀ a ∈ s, D.HasAbsUpToNormPower (γ a) (F a)) :
    D.HasAbsUpToNormPower (∏ a ∈ s, γ a) (∏ a ∈ s, F a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasAbsUpToNormPower.one
  | cons a s ha ih =>
    simpa only [prod_cons] using
      (h a (mem_cons_self a s)).mul (ih fun b hb ↦ h b (mem_cons_of_mem hb))

/-- Let `p = (ν, z)` be a critical pair, `e ≠ 0`, and `c` a complex function of the `m`-fold twist
`ϑ`. Write `Q` for the modulus of `ϑ` and `𝔪 = ϖᵉ Q`, with `(ϖ)` the product of the chosen places.
Suppose `‖c ϑ‖²` is a constant `C` times `lValueProd` up to `z` for `(ν ϑⁿ)⁻¹` and the places of
`𝔪`. Then `‖c ϑ‖² = C' N(Q)ᵏ (f ϑ)²` with `C'` and `k` independent of `ϑ`, where `f ϑ` is the
product `lRatioProd` of the ratios of Hecke values at `ϑⁿ`. -/
lemma CriticalPair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd {c : D.MFoldTwist → ℂ}
    (p : D.CriticalPair) (e : ℕ) [NeZero e] (n : ℕ) {C : ℝ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 =
      C * lValueProd (D.twistModulus ϑ e).places (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    D.HasAbsUpToNormPower c fun ϑ : D.MFoldTwist ↦ D.lRatioProd p.character p.z (ϑ.pow n) := by
  refine ⟨C * lValueProd {w | D.IsChosen w} p.character p.z, (p.z ^ 2 : ℕ), fun ϑ ↦ ?_⟩
  have h_prod : lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd {w | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z (ϑ.pow n) ^ 2 :=
    p.lValueProd_mul_inv_eq (ϑ.pow n)
  rw [hc, places_twistModulus, h_prod, zpow_natCast]
  ring

end Moduli

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `ν ξ` is tame for `𝔪 = ϖᵉ Q` with weight `-negWeight`: its tame part
`ψ = p.tamePart * ξ.tamePart` is non-trivial exactly at the places of `𝔪`, and its character on
`O_E / 𝔪` is `charOfTamePart 𝔪 ψ = ∏_{w ∣ 𝔪} ψ_w`. -/
lemma CriticalPair.isTameFor_mul (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) := by
  exact isTameFor_of_hasWeight ξ (by simpa using p.hasWeight.mul ξ.hasWeight) hp

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `(ν ξ)⁻¹` is tame for `𝔪 = ϖᵉ Q` with weight `negWeight`. -/
lemma CriticalPair.isTameFor_mul_inv (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ := by
  simpa [Pi.neg_def] using (p.isTameFor_mul hp ξ e).inv

/-- For a critical pair `(ν, z)`, a twist `ξ` of modulus `Q`, `e ≠ 0` and a sign, the number
`lValueProd` up to `z` for `(ν ξ) ^ sign` and the places of `𝔪 = ϖᵉ Q` equals the number for `ν` and
the chosen places, times `N(Q) ^ z ^ 2` and the square of the product of the ratios of Hecke
values. -/
lemma CriticalPair.lValueProd_mul_zpow_eq (p : D.CriticalPair) (ξ : D.Twist) (e : ℕ) [NeZero e]
    (sign : ℤˣ) :
    lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
        (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 := by
  rw [places_twistModulus, ← p.lValueProd_mul_inv_eq]
  obtain rfl | rfl := Int.units_eq_one_or sign
  · simp only [Units.val_one, zpow_one, lValueProd, p.L_mul_inv]
  · simp

/-- Let `p = (ν, z)` be a ramified critical pair of `D` of weight `-negWeight`, so the tame part of
`ν` is non-trivial exactly at the chosen places. Let `ξ` be a twist, a tame character whose tame
part is non-trivial at each place of its modulus `Q`. Let `𝔪 = ϖᵉ Q` with `e ≠ 0`, where `ϖ` is the
product of the chosen places. Then `ν ξ` and its inverse are tame for `𝔪`: they have weights
`-negWeight` and `negWeight`, tame part non-trivial exactly at the places of `𝔪`, and character
`charOfTamePart` (or its inverse). For both of them, `lValueProd` equals that for `ν` and the chosen
places, times `ξ.normQ ^ z ^ 2` and the square of `lRatioProd`, the product of the ratios of Hecke
values. -/
theorem CriticalPair.isTameFor_mul_and_lValueProd_eq (p : D.CriticalPair) (hp : p.IsRamified)
    (ξ : D.Twist) (e : ℕ) [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) ∧
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ ∧
    ∀ sign : ℤˣ,
      lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z
        =
        lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
          (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 :=
  ⟨p.isTameFor_mul hp ξ e, p.isTameFor_mul_inv hp ξ e, p.lValueProd_mul_zpow_eq ξ e⟩

/-- For a ramified critical pair `(ν, z)`, `1 ≤ n ≤ m` and `e ≠ 0`, the character `(ν ϑⁿ)⁻¹` is tame
for the modulus `twistModulus ϑ e = ϖᵉ Q` ((ϖ) the product of the chosen places, Q the modulus of
ϑ), with weight `negWeight`. -/
lemma CriticalPair.isTameFor_inv_mul_pow (p : D.CriticalPair) (hp : p.IsRamified) (e : ℕ) [NeZero e]
    (n : D.LiftIndex) (ϑ : D.MFoldTwist) :
    IsTameFor (D.twistModulus ϑ e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ϑ e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ := by
  obtain ⟨-, h_inv, -⟩ := p.isTameFor_mul_and_lValueProd_eq hp (ϑ.powTwist n) e
  exact h_inv

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.Turns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the characters of the edges are built from `D.untwistedLiftChar j`, of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `New.Data.Corner.IsTurn.exists_isPathDatum`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower`: the exchange
  `New.Exchange.one_square_identity_of_isEdgeFamily` on a square of a grid, with a constant
  `κ / c ϑ` whose denominator has, up to a power of the norm, the absolute value
  `New.Data.turnRatio`.
* `New.Data.TransfersPeriods`: path data pass forwards, and proportionality of periods passes
  backwards.
* `New.Data.exists_transfersPeriods_off_diagonal`: a turn off the diagonal transfers periods.

Notions from other files:
* `New.Data.GridNode`: a triple `(z, a, b)`, the node `Y^a_b` if `z = false` and `Ỹ^b_a` if
  `z = true`. Its index set is `D.NodeIndex`, which is `D.GridIndex z a b`.
* `New.Data.EdgeTuple`: a matrix over the residue ring modulo `gridModulus ϑ` for each pair of
  nodes. The modulus is that of the twist `ϑ` times a power of the product of the chosen places. A
  `New.Data.NodeFamily` is an invertible matrix `g q` for each node `q`; it takes the matrix `S e`
  on an edge `e = (p, q)` to `(g q)⁻¹ * S e * g p`. It is admissible (`New.Data.IsAdmissibleFamily`)
  if at each of the two starting nodes it lies in the level of the node and at each node
  `(true, a, a)` it is `g ⊕ 1` for its element `g` at `(false, a, a)`.
* `New.Data.IsPathDatum N w`: a function of the matrices on the edges `w` that admissible families
  fix up to `edgeCharProd`, that vanishes unless the vertical edges carry split injective matrices,
  and whose values are sums of at most `N` roots of unity.
* `New.AreMatched`: matched functions, `Φ(x_γ) = χ(det γ) Ψ(y_γ)` with both supported on such
  matrices, `y_γ` being the first columns of `γ` and `x_γ` the last rows of `γ⁻¹`. The subring
  argument, here `⊤`, is where the entries of `γ` and `γ⁻¹` lie. `New.Exchange.matchOf` is the match
  of a function.
* `New.Exchange.SquareLaw` with constant `C`, for functions `L` and `L'` on matrices over a finite
  ring: `∑ Ψ L' = C ∑ Φ L` for all matched `Φ`, `Ψ`.
-/

noncomputable section

namespace New.Data

/-!
## Turning a path datum

A turn of a path replaces the edges `V' → W₁`, `Ṽ' → W₂` of a square by `W₁ → V`, `W₂ → Ṽ`, where
`Ṽ' = V'` and `Ṽ = V` unless the turn is on the diagonal, at which a line is added to both.

The form that crosses the square goes from `W₁` to `W₂`. For a turn at `V' = (i, j)` in the grid
of the `Y`, and on the diagonal, `W₁` is the corner `(i, j + 1)` and `W₂` the corner `(i + 1, j)`;
in the grid of the `Ỹ` it is the other way round. On the diagonal the line sits on the edges at
`W₂`. The blocks of `y` and `x` at `W₁`, `W₂` are `y₁`, `y₂` and `x₁`, `x₂`.
-/

section GridMove

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters}

namespace Corner

variable {D : Data P} {B T : Type} [Fintype T] [DecidableEq T]
  {c : D.Corner B T} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)} {N : ℕ}
  {Ψ' : EdgeTuple ϑ → ℂ}

section Tuples

variable {S : EdgeTuple ϑ}
  (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
  (v : Matrix B T (gridModulus ϑ).ResidueRing)
  (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
  (v' : Matrix T B (gridModulus ϑ).ResidueRing)

omit [Fintype T] [DecidableEq T] in
lemma oldColumn_oldTuple : c.oldColumn (c.oldTuple S y v) = v := by simp [oldColumn, oldTuple]

omit [Fintype T] [DecidableEq T] in
lemma newRow_newTuple : c.newRow (c.newTuple S x v') = v' := by simp [newRow, newTuple]

namespace IsTurn

lemma low_notMem (hc : c.IsTurn ϑ w) : (c.low, c.fst) ∉ w := by grind [→ hc.endpoints_notMem]

lemma lowExt_notMem (hc : c.IsTurn ϑ w) : (c.lowExt, c.snd) ∉ w := by grind [→ hc.endpoints_notMem]

lemma high_notMem (hc : c.IsTurn ϑ w) : (c.fst, c.high) ∉ w := by grind [→ hc.endpoints_notMem]

lemma highExt_notMem (hc : c.IsTurn ϑ w) : (c.snd, c.highExt) ∉ w := by
  grind [→ hc.endpoints_notMem]

lemma oldTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.oldTuple S y v e = S e := by
  simp [oldTuple, ne_of_mem_of_not_mem he hc.lowExt_notMem, ne_of_mem_of_not_mem he hc.low_notMem]

lemma newTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.newTuple S x v' e = S e := by
  simp [newTuple, ne_of_mem_of_not_mem he hc.highExt_notMem, ne_of_mem_of_not_mem he hc.high_notMem]

lemma oldTuple_low (hc : c.IsTurn ϑ w) : c.oldTuple S y v (c.low, c.fst) = y.toRows₁ := by
  simp [oldTuple, hc.fst_ne_snd]

lemma oldMatrix_oldTuple (hc : c.IsTurn ϑ w) : c.oldMatrix (c.oldTuple S y v) = y := by
  simp [oldMatrix, oldTuple, hc.fst_ne_snd]

lemma newMatrix_newTuple (hc : c.IsTurn ϑ w) : c.newMatrix (c.newTuple S x v') = x := by
  simp [newMatrix, newTuple, hc.fst_ne_snd]

end IsTurn

end Tuples

variable [Fintype B] [DecidableEq B]

namespace IsTurn

/-- Let the corner `c` be a turn, for the twist `ϑ`, of a path whose other edges are `w`. A sum over
the tuples on the old edges is a sum over three things, put together by `oldTuple`: a tuple `S` on
the preserved edges `w`, a matrix `y` on the old edges and a matrix `v` of type `Matrix B T`. Here
`tuplesOn ϑ w` is the set of tuples of matrices that are zero off `w`. -/
lemma sum_tuplesOn_oldEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing,
        ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, F (c.oldTuple S y v) := by
  rw [sum_tuplesOn_insert (by simp [hc.lowExt_notMem, hc.fst_ne_snd.symm]),
    sum_tuplesOn_insert hc.low_notMem]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `y` has the rows `y₁` and `y₂`, and the matrix at `Ṽ' → W₂` has the columns `y₂` and `v`.
  rw [sum_eq_sum_fromRows]
  refine sum_congr rfl fun y₁ _ ↦ ?_
  rw [← (reindex c.sndEquiv c.lowEquiv).sum_comp, sum_eq_sum_fromCols, sum_comm]
  simp [oldTuple]

/-- Let the corner `c` be a turn, for the twist `ϑ`, of a path whose other edges are `w`. A sum over
the tuples on the new edges is a sum over three things, put together by `newTuple`: a tuple `S` on
the preserved edges `w`, a matrix `v'` of type `Matrix T B` and a matrix `x` on the new edges. -/
lemma sum_tuplesOn_newEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.newEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
        ∑ x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
          F (c.newTuple S x v') := by
  rw [sum_tuplesOn_insert (by simp [hc.highExt_notMem, hc.fst_ne_snd.symm]),
    sum_tuplesOn_insert hc.high_notMem]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `x` has the columns `x₁` and `x₂`, and the matrix at `W₂ → Ṽ` has the rows `x₂` and `v'`.
  rw [sum_comm (γ := Matrix T B (gridModulus ϑ).ResidueRing), sum_eq_sum_fromCols, eq_comm,
    sum_comm]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [← (reindex c.highEquiv c.sndEquiv).sum_comp, sum_eq_sum_fromRows]
  simp [newTuple]

section Turned

variable {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}

/-- The column Fourier transform of a path datum `Ψ'` on the old path depends on `S` only through
the matrices of the preserved edges `w`. -/
lemma columnFourier_congr {S S' : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ') (h_eq : ∀ e ∈ w, S e = S' e) :
    c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' := by
  funext v' y
  refine sum_congr rfl fun v _ ↦ congrArg _ (hΨ'.dependsOn fun e he ↦ ?_)
  -- The tuples of `S, y, v` and of `S', y, v` agree on every old edge.
  obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
  · simp [oldTuple]
  · simp [hc.oldTuple_low]
  · simp [hc.oldTuple_apply_of_mem _ _ he, h_eq e he]

/-- Let the corner be a turn and `Ψ'` a path datum on the old path, let `g` be an admissible family
and let `k` be an invertible matrix at the removed node `c.low`. Then moving `S` by `g`, replacing
`v'` by `v' * c.sndGL g` and `y` by `(c.sumGL g)⁻¹ * y * k` changes the column Fourier transform
only by the characters of the edges at the determinants. -/
lemma columnFourier_tupleAction (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) (S : EdgeTuple ϑ) :
    c.char ϑ k.val.det * edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
      edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w *
      c.columnFourier ψ Ψ' (tupleAction g S) (v' * (c.sndGL g).val)
        ((c.sumGL g)⁻¹.val * y * k.val) =
    c.columnFourier ψ Ψ' S v' y := by
  -- Let `g'` be `k` at `V'`, `k ⊕ 1` at `Ṽ'` and `g` elsewhere. By invariance `Ψ'` at a tuple moved
  -- by `g'` is its value divided by the characters; the sum over `v` is reindexed by `v ↦ g⁻¹ v`.
  obtain ⟨g', hg', h_low, h_ext, h_other⟩ := hc.exists_eq_low g hg k
  obtain ⟨h_fst, h_snd⟩ : g' c.fst = g c.fst ∧ g' c.snd = g c.snd := by
    simp [h_other, hc.ne_low_and_ne_lowExt]
  have h_w : ∀ e ∈ w, g' e.1 = g e.1 ∧ g' e.2 = g e.2 := by grind [→ hc.endpoints_notMem]
  have h_char : edgeCharProd g' (c.oldEdges w) =
      c.char ϑ k.val.det * edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
        edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w := by
    simp +contextual [edgeCharProd, char, hc.low_notMem, hc.lowExt_notMem, hc.fst_ne_snd.symm,
      h_low, h_ext, h_fst, h_snd, h_w, MulChar.inv_apply_eq_inv', field]
  -- Moving the tuple of `S, y, v` by `g'` moves `S`, `y` and `v` separately.
  have h_tuple (v : Matrix B T (gridModulus ϑ).ResidueRing) :
      Ψ' (tupleAction g' (c.oldTuple S y v)) = Ψ' (c.oldTuple (tupleAction g S)
        ((c.sumGL g)⁻¹.val * y * k.val) ((c.sndGL g)⁻¹.val * v)) := by
    refine hΨ'.dependsOn fun e he ↦ ?_
    obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
    · -- On `Ṽ' → W₂` the equation holds entry by entry in the two blocks of columns.
      simp [tupleAction, oldTuple, h_ext, h_snd, ← Matrix.ext_iff, ← map_inv, Matrix.mul_apply,
        reindex_equiv c.sndEquiv, reindex_equiv c.lowEquiv, toRows₂, one_apply]
    · -- On `V' → W₁` it is the block `y₁` that moves.
      simp [tupleAction, hc.oldTuple_low, h_low, h_fst, ← Matrix.ext_iff, ← map_inv,
        Matrix.mul_apply, toRows₁]
    · simp [tupleAction, hc.oldTuple_apply_of_mem _ _ he, h_w e he]
  rw [← h_char, columnFourier, columnFourier,
    ← (mul_right_injective_of_invertible (c.sndGL g)⁻¹.val).bijective_of_finite.sum_comp, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have h_cancel : v' * (c.sndGL g).val * ((c.sndGL g)⁻¹.val * v) = v' * v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ v, Units.mul_inv, Matrix.one_mul]
  rw [h_cancel, ← h_tuple, mul_left_comm, hΨ'.invariant g' hg']

/-- If the column Fourier transform of a path datum `Ψ'` on the old path is nonzero at `(v', y)`,
then the blocks of rows of `y` that lie on vertical edges, and the matrices of `S` on the vertical
edges in `w`, have left inverses. -/
lemma hasLeftInv_of_columnFourier_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (h_ne : c.columnFourier ψ Ψ' S v' y ≠ 0) :
    (IsVerticalEdge c.low c.fst → HasLeftInv y.toRows₁) ∧
    (IsVerticalEdge c.lowExt c.snd → HasLeftInv y.toRows₂) ∧
    ∀ e ∈ w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h_ne
  have h_inv : ∀ e ∈ c.oldEdges w, IsVerticalEdge e.1 e.2 → HasLeftInv (c.oldTuple S y v e) :=
    hΨ'.hasLeftInv _ (right_ne_zero_of_mul hv)
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, fun e he h_vert ↦ ?_⟩
  · simpa [hc.oldTuple_low] using h_inv (c.low, c.fst) (by simp) h_vert
  · -- A left inverse of `(y₂ v)` has a left inverse of `y₂` as its upper block.
    obtain ⟨L, hL⟩ : HasLeftInv (c.oldTuple S y v (c.lowExt, c.snd)) := h_inv _ (by simp) h_vert
    refine ⟨L.submatrix (c.lowEquiv ∘ .inl) c.sndEquiv, Matrix.ext fun i j ↦ ?_⟩
    simpa [oldTuple, Matrix.mul_apply, reindex_equiv c.sndEquiv, one_apply] using
      congrFun₂ hL (c.lowEquiv (.inl i)) (c.lowEquiv (.inl j))
  · simpa [hc.oldTuple_apply_of_mem _ _ he] using h_inv e (by simp [he]) h_vert

/-- An admissible family `g` moves the row `v'` read on the new edge at `Ṽ` only through its
element at `W₂`. -/
lemma newRow_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) : c.newRow (tupleAction g S) = c.newRow S * (c.sndGL g).val := by
  -- Entry by entry, as `g` fixes the line at `Ṽ`.
  ext i j
  simp [newRow, tupleAction, hc.apply_highExt g hg, ← map_inv, Matrix.mul_apply,
    reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv, toRows₂, one_apply]

/-- Let the corner `c` be a turn (`hc`). An admissible family `g` acts on tuples by `tupleAction`.
This moves the matrix `c.newMatrix S` read on the new edges on the left by `(g c.high)⁻¹`, the
inverse of its element at the node `V = c.high`. It moves it on the right by `c.sumGL g`, its
element on `W₁ ⊕ W₂`. -/
lemma newMatrix_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    c.newMatrix (tupleAction g S) = (g c.high)⁻¹.val * (c.newMatrix S * (c.sumGL g).val) := by
  -- Entry by entry, in the columns of `W₁` and in those of `W₂`.
  rw [← Matrix.mul_assoc]
  ext i (j | j) <;> simp [newMatrix, tupleAction, hc.apply_highExt g hg, ← map_inv, toRows₁,
    Matrix.mul_apply, reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv]

/-- Let the corner `c` be a turn (`hc`), `Ψ'` a path datum on the old edges (`hΨ'`) and `v'` a
matrix. Then the function `matchOf` of the column Fourier transform `c.columnFourier ψ Ψ' S v'` is
matched with this transform for the character `c.char ϑ`. -/
lemma areMatched_columnFourier (hc : c.IsTurn ϑ w) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    AreMatched ⊤ ε (c.char ϑ) (matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S v'))
      (c.columnFourier ψ Ψ' S v') := by
  refine areMatched_matchOf (fun y hy ↦ ?_) fun y k ↦ ?_
  · -- The support condition: one of the blocks of `y` lies on a vertical edge.
    obtain ⟨h_fst, h_snd, -⟩ := hc.hasLeftInv_of_columnFourier_ne_zero y v' hΨ' hy
    exact exists_eq_firstCols (Modulus.isValuationPair_residueRing _) ε (by grind [hc.vertical])
  · -- The character condition: invariance under the identity family, with `k` at `V'`.
    simpa [tupleAction_one, edgeCharProd, ← Prod.one_eq_mk] using
      hc.columnFourier_tupleAction y v' hΨ' (g := 1)
        (by simp [IsAdmissibleFamily, ← Prod.one_eq_mk]) k S

/-- Let the corner `c` be a turn and `Ψ'` a path datum on the old path. The turned datum
`c.turned ε ψ Ψ'` is the match of the Fourier transform of `Ψ'` in the column of the line, read on
the new edges; `ε` is the bijection between the indices of the removed and added nodes and those of
the two kept nodes. It is fixed by the action of an admissible family `g` up to `edgeCharProd g` of
the edges of the new path: the product over the edges `(p, q)` of their characters at
`det (g q) / det (g p)`. -/
lemma turned_tupleAction (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g) (S : EdgeTuple ϑ) :
    edgeCharProd g (c.newEdges w) * c.turned ε ψ Ψ' (tupleAction g S) = c.turned ε ψ Ψ' S := by
  -- The match commutes with the action at `W₁ ⊕ W₂` and transforms by `χ⁻¹` at `V`.
  let H := c.columnFourier ψ Ψ' (tupleAction g S) (c.newRow S * (c.sndGL g).val)
  let Φ := matchOf (c.char ϑ) ε H
  have h_moved : AreMatched ⊤ ε (c.char ϑ) Φ H := hc.areMatched_columnFourier _ hΨ' ε _
  let a : ℂ := edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
    edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w
  have h_fourier :
      c.columnFourier ψ Ψ' S (c.newRow S) = fun y ↦ a * H ((c.sumGL g)⁻¹.val * y) := by
    funext y
    simpa [a, H] using (hc.columnFourier_tupleAction y (c.newRow S) hΨ' hg 1 S).symm
  have h_translate : AreMatched ⊤ ε (c.char ϑ)
      (fun x ↦ a * c.char ϑ (c.sumGL g).val.det * Φ (x * (c.sumGL g).val))
      (c.columnFourier ψ Ψ' S (c.newRow S)) := by
    simpa only [h_fourier] using h_moved.translate a (c.sumGL g)
  have h_sum : c.turned ε ψ Ψ' S =
      a * c.char ϑ (c.sumGL g).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [turned, (hc.areMatched_columnFourier (c.newRow S) hΨ' ε S).unique h_translate]
  have h_value : c.turned ε ψ Ψ' (tupleAction g S) =
      c.char ϑ (g c.high).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [turned, hc.newRow_tupleAction hg, hc.newMatrix_tupleAction hg]
    refine (h_moved.left_mul (g := g c.high) (by simp [mem_intGL])).symm.trans ?_
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  -- Opposite edges have the same character.
  have h_char : edgeCharProd g (c.newEdges w) * c.char ϑ (g c.high).val.det =
      a * c.char ϑ (c.sumGL g).val.det := by
    simp [a, edgeCharProd, char, hc.high_notMem, hc.highExt_notMem, hc.fst_ne_snd.symm,
      hc.edgeChar_fst, hc.edgeChar_snd, hc.apply_highExt g hg, MulChar.inv_apply_eq_inv']
    field [MulChar.apply_eq_zero_iff]
  rw [h_value, ← mul_assoc, h_char, h_sum]

/-! ### The turned datum and the sum over a square -/

/-- Let the corner `c` be a turn (`hc`) and `Ψ'` a path datum on the old edges (`hΨ'`). If
`c.turned ε ψ Ψ' S` is nonzero, then there is an invertible matrix `γ` with
`c.newMatrix S = invLastRows ε γ`, the matrix on the new edges. For this `γ` the value
`c.turned ε ψ Ψ' S` is `χ(det γ)`, for `χ = c.char ϑ`, times `c.columnFourier ψ Ψ' S` taken at the
row `c.newRow S` and at `firstCols ε γ`. -/
lemma exists_turned_eq {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∃ γ : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
      c.newMatrix S = invLastRows ε γ ∧
      c.turned ε ψ Ψ' S =
        c.char ϑ γ.val.det * c.columnFourier ψ Ψ' S (c.newRow S) (firstCols ε γ) := by
  have h_match := hc.areMatched_columnFourier (ψ := ψ) (c.newRow S) hΨ' ε S
  obtain ⟨γ, hγ, hx⟩ := h_match.supp_left _ hS
  exact ⟨γ, hx, by rw [turned, hx, h_match.apply_eq γ hγ]⟩

/-- Let the corner be a turn, `Ψ'` a path datum on the old path and `ε` the bijection between the
indices of the removed and added nodes and those of the two kept nodes, for which the turned datum
is formed. Where this datum is nonzero at `S`, the matrices of `S` on the vertical edges of the new
path have left inverses, as a path datum on the new path requires. -/
lemma hasLeftInv_of_turned_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∀ e ∈ c.newEdges w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  obtain ⟨γ, hx, h_value⟩ := hc.exists_turned_eq hΨ' ε hS
  obtain ⟨h_fst, h_snd, h_w⟩ := hc.hasLeftInv_of_columnFourier_ne_zero (firstCols ε γ)
    (c.newRow S) hΨ' (right_ne_zero_of_mul (h_value.symm.trans_ne hS))
  obtain ⟨h_cols₂, h_cols₁⟩ :
      (HasLeftInv (firstCols ε γ).toRows₁ → HasLeftInv (c.newMatrix S).toCols₂) ∧
      (HasLeftInv (firstCols ε γ).toRows₂ → HasLeftInv (c.newMatrix S).toCols₁) := by
    simpa only [hx] using hasLeftInv_toCols_of_hasLeftInv_toRows ε γ
  -- A vertical new edge is opposite to a vertical old edge.
  have h_opp₁ : IsVerticalEdge c.fst c.high → IsVerticalEdge c.lowExt c.snd := by
    grind [hc.vertical]
  have h_opp₂ : IsVerticalEdge c.snd c.highExt → IsVerticalEdge c.low c.fst := by
    grind [hc.vertical]
  simp only [mem_insert, forall_eq_or_imp]
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, h_w⟩
  · -- The matrix `(x₂; v')` is split injective where `x₂` is.
    obtain ⟨L, hL⟩ : HasLeftInv (c.newMatrix S).toCols₂ := h_cols₂ (h_fst (h_opp₂ h_vert))
    refine ⟨(fromCols L 0).submatrix c.sndEquiv.symm c.highEquiv.symm, ?_⟩
    simpa [newMatrix, ← Matrix.ext_iff, Matrix.mul_apply, reindex_equiv c.sndEquiv,
      reindex_equiv c.highEquiv, toRows₁, one_apply] using hL
  · simpa [newMatrix] using h_cols₁ (h_snd (h_opp₁ h_vert))

/-- Let the corner `c` be a turn (`hc`) and `Ψ'` a path datum (`IsPathDatum`) on the old edges,
whose values are sums of at most `N` roots of unity. Then each value `c.turned ε ψ Ψ' S` of the
datum on the new path is a sum of roots of unity, at most `N` times the number of matrices in
`Matrix B T` over the residue ring. -/
lemma isSumOfRootsOfUnity_turned (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity (card (Matrix B T (gridModulus ϑ).ResidueRing) * N)
      (c.turned ε ψ Ψ' S) := by
  by_cases hS : c.turned ε ψ Ψ' S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  obtain ⟨γ, -, h_value⟩ := hc.exists_turned_eq hΨ' ε hS
  have h_char : IsOfFinOrder (c.char ϑ γ.val.det) :=
    (c.char ϑ).isOfFinOrder (isUnits_det_units γ).isOfFinOrder
  have h_psi (r : (gridModulus ϑ).ResidueRing) : IsOfFinOrder (ψ r) :=
    ψ.toMonoidHom.isOfFinOrder (isMulTorsion_of_finite _)
  rw [h_value]
  exact .mul_left (.sum fun v ↦ (hΨ'.isSumOfRootsOfUnity _).mul_left (h_psi _)) h_char

end Turned

/-- Turning a path datum: let the corner be a turn and let `Ψ'` be a path datum on the old path,
with at most `N` roots of unity in a value. Hold fixed the matrices of the preserved edges and take
the Fourier transform of `Ψ'` in the column of the line (`columnFourier`). For each row `v'` the
match of the transform is `Ψ(·, v')` for a path datum `Ψ` on the new path, and the bound for the
number of roots of unity in a value is multiplied by the number of column matrices `v`. -/
theorem exists_isPathDatum (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) :
    ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (card (Matrix B T (gridModulus ϑ).ResidueRing) * N) (c.newEdges w) Ψ ∧
      ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ ε (c.char ϑ)
          (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
            Ψ (c.newTuple S x v'))
          (c.columnFourier ψ Ψ' S v') := by
  -- The datum is the turned one; it depends only on the matrices of the new edges.
  have h_dep : DependsOn (c.turned ε ψ Ψ') (c.newEdges w : Set (GridNode × GridNode)) := by
    intro S S' h_agree
    have h_fourier : c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' :=
      hc.columnFourier_congr hΨ' fun e he ↦ h_agree e (by simp [he])
    simp only [turned, newRow, newMatrix, h_agree (c.snd, c.highExt) (by simp),
      h_agree (c.fst, c.high) (by simp), h_fourier]
  refine ⟨c.turned ε ψ Ψ', ⟨h_dep, fun g hg ↦ hc.turned_tupleAction hΨ' ε hg,
    fun S ↦ hc.hasLeftInv_of_turned_ne_zero hΨ' ε, hc.isSumOfRootsOfUnity_turned hΨ' ε⟩,
    fun S v' ↦ ?_⟩
  have h_turned : (fun x ↦ c.turned ε ψ Ψ' (c.newTuple S x v')) =
      matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S v') := by
    funext x
    rw [turned, newRow_newTuple, hc.newMatrix_newTuple,
      hc.columnFourier_congr hΨ' fun e he ↦ hc.newTuple_apply_of_mem x v' he]
  simpa only [h_turned] using hc.areMatched_columnFourier v' hΨ' ε S

/-- The exchange on a square at which the path turns. The sum over the tuples on the old path
(`tuplesOn`) against `Ψ'` equals `C` times the sum over the tuples on the new path against a datum
`Ψ` that matches the column Fourier transform of `Ψ'`. The square law with constant `C` is given for
a family of pairs `L i, L' i`. The index `f S v'` may depend on the matrices of the preserved edges
`w` and on the row `v'`. -/
lemma sum_eq_of_squareLaw (hc : c.IsTurn ϑ w) {Ψ : EdgeTuple ϑ → ℂ}
    {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}
    {ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B}
    (h_match : ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ ε (c.char ϑ)
        (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
          Ψ (c.newTuple S x v'))
        (c.columnFourier ψ Ψ' S v'))
    {J : Type} {C : ℂ}
    {L : J → Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing → ℂ}
    {L' : J → Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing → ℂ}
    (h_law : ∀ i : J, SquareLaw (c.char ϑ) ε C (L i) (L' i))
    {f : EdgeTuple ϑ → Matrix T B (gridModulus ϑ).ResidueRing → J} (hf : DependsOn f w) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), Ψ' S *
        ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
          ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) =
      C * ∑ S ∈ tuplesOn ϑ (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S) := by
  rw [hc.sum_tuplesOn_oldEdges, hc.sum_tuplesOn_newEdges, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  -- The index does not see the matrices on the sides of the square.
  have h_old (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
      (v : Matrix B T (gridModulus ϑ).ResidueRing) : f (c.oldTuple S y v) = f S :=
    hf fun _ ↦ hc.oldTuple_apply_of_mem y v
  have h_new (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
      (v' : Matrix T B (gridModulus ϑ).ResidueRing) : f (c.newTuple S x v') = f S :=
    hf fun _ ↦ hc.newTuple_apply_of_mem x v'
  calc _
    _ = ∑ v', ∑ y, c.columnFourier ψ Ψ' S v' y * L' (f S v') y := by
      simp only [h_old, hc.oldMatrix_oldTuple, oldColumn_oldTuple, columnFourier, mul_sum, sum_mul]
      rw [sum_comm_cycle]
      simp only [mul_assoc, mul_left_comm (Ψ' _)]
    _ = ∑ v', C * ∑ x, Ψ (c.newTuple S x v') * L (f S v') x :=
      sum_congr rfl fun v' _ ↦ (h_law (f S v')).sum_eq_of_areMatched _ _ (h_match S v')
    _ = _ := by simp only [h_new, newRow_newTuple, hc.newMatrix_newTuple, mul_sum]

end IsTurn

end Corner

end GridMove

/-! ## The exchange on a square of the grids -/

section GridSquare

open _root_.Fintype _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

/-- The pair `squarePair ha hb` of the square `(a, b)` is ramified: its tame part is nontrivial
exactly at the chosen places. -/
lemma isRamified_squarePair (ha : a < D.m) (hb : b < D.m) : (squarePair ha hb).IsRamified :=
  D.chiMLocal_zpow_ne_one_iff_isChosen (a + 1 + (b + 1)) (by omega) (by omega)

/-- The two pairs of opposite corners of a square of the grid `z` have the same sum of ranks. -/
lemma card_gridIndex_square (z : Bool) (a b : ℕ) :
    card (D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1)) =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  cases z <;> simp [card_gridIndex] <;> grind

/-- The character of the residue ring with given tame parts is multiplicative in the tame parts. -/
lemma charOfTamePart_gridModulus_mul {ϑ : D.MFoldTwist}
    (ψ ψ' : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ) :
    (gridModulus ϑ).charOfTamePart (ψ * ψ') =
      (gridModulus ϑ).charOfTamePart ψ * (gridModulus ϑ).charOfTamePart ψ' := by
  ext
  apply finprod_mul_distrib <;> toFinite_tac

/-- The characters of the two edges at the node `(a, b)` of the grid `z` multiply to the character
with components `(squarePair ha hb).tamePart * ϑ.tamePart ^ n`, for `n = a + 1` if `z` and
`n = b + 1` otherwise. -/
lemma edgeChar_columnEdge_mul_rowEdge (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist) :
    edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b) =
      (gridModulus ϑ).charOfTamePart ((squarePair ha hb).tamePart * ϑ.tamePart ^
        ((if z then a else b) + 1)) := by
  rw [edgeChar, edgeChar, ← charOfTamePart_gridModulus_mul]
  congr 1
  -- One of the two tame parts carries a power of the twist, the other the trivial twist.
  have h_one : (1 : D.Twist).tamePart = 1 := rfl
  cases z <;> simp [squarePair, liftTamePart, TameChar.pow, h_one, zpow_add, mul_assoc, mul_comm,
    mul_left_comm]

/-- Let `a, b < D.m`, let `r` be the sum of the ranks of the corners `(a, b + 1)` and `(a + 1, b)`
of the grid `z`, and let `p`, `q` be index types with `card p + card q = r`. The character
`gridChar ϑ z a p` of the edges of the lifts times `gridChar ϑ (!z) b q`, that of the edges of the
transposed lifts, is `rankTwist` of the product `ν * ϑ.toAutChar ^ n` in the rank `r`. Here
`ν = (squarePair ha hb).character = D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)`, with
`D.untwistedLiftChar j` the untwisted character of the `j`-th lift, `ϑ.toAutChar` is the character
of the twist `ϑ`, and `n = a + 1` if `z`, `n = b + 1` otherwise. -/
lemma gridChar_mul_gridChar_eq_rankTwist (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {p q : Type} [Fintype p] [Fintype q]
    (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
    gridChar ϑ z a p * gridChar ϑ (!z) b q =
      rankTwist ((squarePair ha hb).character * ϑ.toAutChar ^ ((if z then a else b) + 1))
        (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  -- The sum of the two ranks is even, so the rounded halves of `card p` and `card q` add up.
  have h_half : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) / 2 := by
    cases z <;> simp_all [card_gridIndex] <;> grind
  rw [rankTwist, ← h_half]
  cases z <;> simp only [squarePair, gridChar, liftChar, TameChar.pow, TameChar.one, Bool.cond_true,
    Bool.cond_false, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, ite_true,
    ite_false, Bool.false_eq_true, pow_add] <;> ac_rfl

/-- For the sum `W` of the corners `(a, b + 1)` and `(a + 1, b)` of the square, half the rank of
`W` minus its number of negative signs is at most `(squarePair ha hb).negWeight τ`, minus the
weight of the pair of the square at the infinite place `τ`. The signs are `D.gridSigns z 0`, those
of the nodes of the grid `z` (offset `0`). -/
lemma card_gridIndex_square_le (z : Bool) (ha : a < D.m) (hb : b < D.m)
    (τ : NumberField.InfinitePlace D.E) :
    (card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) : ℤ) ≤
      2 * ((squarePair ha hb).negWeight τ : ℤ) +
        2 * (negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) : ℤ) := by
  -- both ranks are at most `2 * D.n D.m ≤ 2 * D.halfGap`, and both weights are at least `D.halfGap`
  have h_n : D.n D.m ≤ D.halfGap := D.nat_le_of_hasLogBound
  simp only [squarePair, Fintype.card_sum, Pi.add_apply, negCount_sumElim, Nat.cast_add]
  grw [card_gridIndex_le, card_gridIndex_le, h_n] <;> grind

/-- Crossing the square `(a, b)` of the grid `z`, for `a, b < m`: there are a constant `κ`, a
bijection `σ` between the indices of the two pairs of opposite corners and numbers `c ϑ ≠ 0` with
the following property. Let `f` be a form at the node `(a, b + 1)` and `l` a functional on the forms
at the node `(a + 1, b)`. Then the values of `l` at the images of `f` through `(a + 1, b + 1)`, by a
lift and a transposed lift, each by a matrix modulo `gridModulus ϑ`, and through `(a, b)`, by a
transposed lift and a lift, satisfy the square law with constant `κ / c ϑ`; the constant `κ` may be
`0`. The character of the law is the inverse of the product of the characters `edgeChar` of the
edges from `(a, b)` to `(a, b + 1)` (`columnEdge`) and to `(a + 1, b)` (`rowEdge`). The numbers
`c ϑ` have absolute value `turnRatio` up to a constant and a power of the norm of the modulus of
`ϑ`. -/
lemma exists_squareLaw_grid_hasAbsUpToNormPower (z : Bool) (ha : a < D.m) (hb : b < D.m) :
    ∃ (κ : ℂ) (σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
        D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (c : D.MFoldTwist → ℂˣ),
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (ϑ : D.MFoldTwist) (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw (edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b))⁻¹ σ (κ / c ϑ)
          -- the lift of `f`, then the transposed lift
          (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
              (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
            l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          -- the transposed lift of `f`, then the lift
          (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
              (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
            l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) := by
  -- The character of the square is `(ν * ϑ.toAutChar ^ n)⁻¹` for `ν = pair.character`, with
  -- `n = a + 1` if `z` and `n = b + 1` otherwise. It is tame, and a function `c` of `ϑ` with
  -- `‖c ϑ‖ ^ 2` a constant times `lValueProd` of this character has the absolute value
  -- `turnRatio` up to a constant and a power of the norm.
  let pair : D.CriticalPair := squarePair ha hb
  let n : D.LiftIndex := ⟨(if z then a else b) + 1, by grind⟩
  have h_signs : negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) =
      negCount (D.gridSigns z 0 (a + 1) (b + 1)) + negCount (D.gridSigns z 0 a b) := by
    simp [negCount_gridSigns, add_comm]
  have h_rank : card (D.GridIndex z (a + 1) (b + 1)) = card (D.GridIndex z a b) + 2 * D.t := by
    cases z <;> simp [card_gridIndex] <;> grind
  have h_ratio : (fun ϑ : D.MFoldTwist ↦ D.lRatioProd pair.character pair.z (ϑ.pow n)) =
      if z then D.turnRatio b a else D.turnRatio a b := by
    funext ϑ
    cases z <;> simp [pair, n, squarePair, turnRatio, mul_comm (D.untwistedLiftChar (b + 1))]
  have h_card := card_gridIndex_square (D := D) z a b
  -- On the two kept corners together at least two more signs are positive than negative.
  have h_few_neg :
      2 * negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) + 2 ≤
        card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    cases z <;> simp [card_gridIndex, negCount_gridSigns] <;> grind
  have h_chars (ϑ : D.MFoldTwist) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
      gridChar ϑ z a p * gridChar ϑ (!z) b q =
        rankTwist (pair.character * ϑ.toAutChar ^ n.val)⁻¹⁻¹
          (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    simpa only [inv_inv] using gridChar_mul_gridChar_eq_rankTwist z ha hb ϑ hpq
  have h_square : ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ),
      ‖c‖ ^ 2 = C * lValueProd (D.twistModulus ϑ D.natB).places
        (pair.character * ϑ.toAutChar ^ n.val)⁻¹ D.t ∧
      ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw ((gridModulus ϑ).charOfTamePart (pair.tamePart * ϑ.tamePart ^ n.val))⁻¹
          (equivOfCardEq h_card)
          (κ / c) (fun x ↦ l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          (fun y ↦ l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) :=
    one_square_identity_of_isEdgeFamily (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) (b + 1))
      (D.gridSpace 0 z a (b + 1))
      (D.gridSpace 0 z (a + 1) b) (isEdgeFamily_grid_succ_right id ha hb)
      (isEdgeFamily_grid_succ_left id ha hb) (isEdgeFamily_grid_succ_left id ha hb.le)
      (isEdgeFamily_grid_succ_right id ha.le hb) (equivOfCardEq h_card) h_signs D.t h_rank h_few_neg
      (card_gridIndex_square_le z ha hb)
      (pair.isTameFor_inv_mul_pow (isRamified_squarePair ha hb) D.natB n) h_chars
  choose C κ c hc_ne hc_norm h_law using h_square
  refine ⟨κ, equivOfCardEq h_card, fun ϑ ↦ Units.mk0 (c ϑ) (hc_ne ϑ), ?_, fun ϑ f l ↦ ?_⟩
  · simpa only [h_ratio, Units.val_mk0] using
      pair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd D.natB n hc_norm
  · rw [edgeChar_columnEdge_mul_rowEdge z ha hb ϑ]
    exact h_law ϑ f l

end GridSquare

/-!
## Transfers of periods, and turns off the diagonal

The property that one turn provides, `New.Data.TransfersPeriods`, passes to composites of turns.
-/

section RowLadder

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

lemma TransfersPeriods.refl (Γ : TwoGridPath D.m) : TransfersPeriods Γ Γ 1 1 :=
  fun N Ψ hΨ ↦ ⟨Ψ, by simpa using hΨ, by simp⟩

/-- A pair of paths that transfers periods with bound `k` also transfers them with every larger
bound `k'`. -/
lemma TransfersPeriods.mono {Γ' Γ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c : D.MFoldTwist → ℂˣ} (h_transfer : TransfersPeriods Γ' Γ k c) (hk : k ≤ k') :
    TransfersPeriods Γ' Γ k' c := by
  refine fun N Ψ' hΨ' ↦ (h_transfer N Ψ' hΨ').imp fun Ψ ⟨hΨ, h_prop⟩ ↦ ⟨fun ϑ ↦ ?_, h_prop⟩
  exact (hΨ ϑ).mono (Nat.mul_le_mul_right (N ϑ) (hk ϑ))

/-- Period transfers compose: the bounds and the constants multiply. -/
lemma TransfersPeriods.trans {Γ₁ Γ₂ Γ₃ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c c' : D.MFoldTwist → ℂˣ} (h₁₂ : TransfersPeriods Γ₁ Γ₂ k c)
    (h₂₃ : TransfersPeriods Γ₂ Γ₃ k' c') :
    TransfersPeriods Γ₁ Γ₃ (k * k') (c * c') := by
  intro N Ψ₁ hΨ₁
  obtain ⟨Ψ₂, hΨ₂, h_prop₁₂⟩ := h₁₂ N Ψ₁ hΨ₁
  obtain ⟨Ψ₃, hΨ₃, h_prop₂₃⟩ := h₂₃ (fun ϑ : D.MFoldTwist ↦ k ϑ * N ϑ) Ψ₂ hΨ₂
  refine ⟨Ψ₃, by simpa only [Pi.mul_apply, mul_assoc, mul_left_comm] using hΨ₃, fun Ξ hΞ ↦ ?_⟩
  simpa only [Pi.mul_apply, Units.val_mul, div_div, mul_comm] using h_prop₁₂ _ (h_prop₂₃ Ξ hΞ)

/-- Let `a < b < m`, let `z` select one of the two grids and let `ϑ` be any `m`-fold twist. If the
edges `w` avoid the node `(z, a, b)` and do not end at `(z, a + 1, b + 1)`, then the corner at
`(z, a, b)` is a turn of a path whose other edges are `w`: it meets the conditions
(`Corner.IsTurn`) for replacing the two sides of the square at `(z, a, b)` by the two sides at
`(z, a + 1, b + 1)`. -/
lemma isTurn_innerCorner {z : Bool} (hab : a < b) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {w : Finset (GridNode × GridNode)}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (D.innerCorner z a b).IsTurn ϑ w where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem e he := by simpa using hw e he
  vertical := by cases z <;> simp [IsVerticalEdge]
  edgeChar_fst := by simp [edgeChar, IsVerticalEdge]
  edgeChar_snd := by simp [edgeChar, IsVerticalEdge]
  apply_highExt g _ := (blockInlGL_sumEmpty _).symm
  exists_eq_low g hg k := by
    -- An admissible family is free at `(z, a, b)`, which is neither an end nor on the diagonal.
    refine ⟨update g (z, a, b) k, ⟨fun z' ↦ ?_, fun j ↦ ?_⟩, update_self ..,
      (update_self ..).trans (blockInlGL_sumEmpty k).symm, fun q hq _ ↦ update_of_ne hq ..⟩
    · rw [update_of_ne (by grind)]
      exact hg.1 z'
    · rw [update_of_ne (by grind), update_of_ne (by grind), hg.2 j]

/-- If the half in the grid `z` of `Γ'` is `q`, the two sides through `(a, b)`, then `r`, the edges
of `Γ'` are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_eq_oldEdges_innerCorner {z : Bool} (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    Γ'.edges = (D.innerCorner z a b).oldEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, hΓ', GridPath.edges_append, GridPath.edges]; grind

/-- If the half in the grid `z` is replaced by `q`, the two sides through `(a + 1, b + 1)`, then
`r`, the edges are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_update_eq_newEdges_innerCorner (z : Bool) (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex) :
    (⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ : TwoGridPath D.m).edges =
      (D.innerCorner z a b).newEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, GridPath.edges_append, GridPath.edges]; grind

/-- The exchange at the corner `(a, b)` of the grid `z`, for one twist `ϑ`. Let `q` be a grid path
from `(0, D.m)` to `(a, b + 1)` and `r` one from `(a + 1, b)` to a diagonal node `(k, k)`. Let the
corner be a turn of a path whose other edges `w` contain those of `q` and `r`, let `Ψ` match the
column Fourier transform of `Ψ'`, and let the square law hold with constant `C`. Carry a form `F`
at `(0, D.m)` along `q`, two sides of the square and `r`, and read it at `(k, k)` by functionals
`l S` that depend on the tuple `S` only through its matrices on `w`. Then the sum against `Ψ'`
through `(a, b)` is `C` times the sum against `Ψ` through `(a + 1, b + 1)`. -/
lemma sum_formMap_eq_of_squareLaw {z : Bool} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)}
    (h_turn : (D.innerCorner z a b).IsTurn ϑ w) {k : ℕ} {q : GridPath 0 D.m a (b + 1)}
    {r : GridPath (a + 1) b k k} (hq : q.edges z ⊆ w) (hr : r.edges z ⊆ w)
    {σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
      D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b} {Ψ Ψ' : EdgeTuple ϑ → ℂ} {C : ℂ}
    (h_match : ∀ (S : EdgeTuple ϑ)
      (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ σ ((D.innerCorner z a b).char ϑ)
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          Ψ ((D.innerCorner z a b).newTuple S x v'))
        ((D.innerCorner z a b).columnFourier 1 Ψ' S v'))
    (h_law : ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
      SquareLaw ((D.innerCorner z a b).char ϑ) σ C
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
        (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
            (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
          l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))))
    (F : D.GridForm z 0 D.m) {l : EdgeTuple ϑ → D.GridForm z k k →ₗ[ℂ] ℂ} (hl : DependsOn l w) :
    ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).oldEdges w),
        Ψ' S * l S ((q.down.right.append r).formMap S z F) =
      C * ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).newEdges w),
        Ψ S * l S ((q.right.down.append r).formMap S z F) := by
  let K : D.Corner (D.GridIndex z (a + 1) b) Empty := D.innerCorner z a b
  -- The form at `(a, b + 1)` and the functional at `(a + 1, b)` depend on the preserved edges.
  have h_dep : DependsOn
      (fun (S : EdgeTuple ϑ) (_ : Matrix Empty (D.GridIndex z (a + 1) b)
        (gridModulus ϑ).ResidueRing) ↦
        (q.formMap S z F, l S ∘ₗ r.formMap S z)) (w : Set (GridNode × GridNode)) := fun S S' h ↦ by
    simp only [q.formMap_congr (z := z) fun e he ↦ h e (hq he),
      r.formMap_congr (z := z) fun e he ↦ h e (hr he), hl h]
  -- The line is empty, so the sum over the rows has one term.
  have h_square : ∑ S ∈ tuplesOn ϑ (K.oldEdges w), Ψ' S * l S (r.formMap S z (liftMove
        (K.oldMatrix S).toRows₂ (transposedMove (K.oldMatrix S).toRows₁ (q.formMap S z F)))) =
      C * ∑ S ∈ tuplesOn ϑ (K.newEdges w), Ψ S * l S (r.formMap S z (transposedMove
        (K.newMatrix S).toCols₂ (liftMove (K.newMatrix S).toCols₁ (q.formMap S z F)))) := by
    simpa [card_congr of.symm] using h_turn.sum_eq_of_squareLaw h_match
      (fun i : D.GridForm z a (b + 1) × (D.GridForm z (a + 1) b →ₗ[ℂ] ℂ) ↦ h_law i.1 i.2) h_dep
  -- The blocks of the matrices of the square are, by definition, the matrices on its sides.
  simp only [GridPath.formMap_append, GridPath.formMap, LinearMap.comp_apply]
  exact h_square

/-- Fix the data `D`, with `m = D.m`, let `a < b < m` and let `z` say which of the two halves of a
path is changed. A turn off the diagonal, at the corner `(a, b)` of that half, transfers periods
with bound `1` and nonzero numbers `c ϑ`, one for each `m`-fold twist `ϑ`, whose absolute value is,
up to a constant and a power of the norm of the modulus of `ϑ`, the ratio of Hecke values
`turnRatio` of the square (at `(b, a)` if `z`): the old half is `q`, the two sides through `(a, b)`,
then `r`, and the new half passes through `(a + 1, b + 1)` instead. -/
lemma exists_transfersPeriods_off_diagonal (z : Bool) (hab : a < b) (hb : b < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (Γ' : TwoGridPath D.m) (q : GridPath 0 D.m a (b + 1))
        (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex),
        Γ'.half z = q.down.right.append r →
        TransfersPeriods Γ' ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ 1 c := by
  -- The exchange on the square, applied to the form that arrives at it along `q`, shows that the
  -- period of `Ψ'` is `κ / c` times that of the turned datum `Ψ`, with a constant `κ`.
  obtain ⟨κ, σ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower z (hab.trans hb) hb
  refine ⟨c, hc, fun Γ' q r hΓ' N Ψ' hΨ' ↦ ?_⟩
  let Γ : TwoGridPath D.m := ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩
  let w : Finset (GridNode × GridNode) := q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z
  let K : D.Corner (D.GridIndex z (a + 1) b) Empty := D.innerCorner z a b
  have h_old : Γ'.edges = K.oldEdges w := edges_eq_oldEdges_innerCorner Γ' q r hΓ'
  have h_new : Γ.edges = K.newEdges w := edges_update_eq_newEdges_innerCorner z Γ' q r
  have h_apart : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1) := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  have h_turn (ϑ : D.MFoldTwist) : K.IsTurn ϑ w := isTurn_innerCorner hab hb ϑ h_apart
  have h_datum (ϑ : D.MFoldTwist) : ∃ Ψ : EdgeTuple ϑ → ℂ, IsPathDatum (1 * N ϑ) Γ.edges Ψ ∧
      ∀ (S : EdgeTuple ϑ) (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ σ (K.char ϑ) (fun x ↦ Ψ (K.newTuple S x v'))
          (K.columnFourier 1 (Ψ' ϑ) S v') := by
    rw [h_old] at hΨ'
    -- The line is empty, so there is only one column matrix and the bound is unchanged.
    simpa [h_new, card_congr of.symm] using (h_turn ϑ).exists_isPathDatum (hΨ' ϑ) σ 1
  choose Ψ hΨ h_match using h_datum
  refine ⟨Ψ, hΨ, fun Ξ hΞ g ↦ ?_⟩
  -- The exchange for a form `F` that starts in the grid `z`, read by functionals `l S` that depend
  -- on the other half of the path only.
  have h_cross (ϑ : D.MFoldTwist) (F : D.GridForm z 0 D.m)
      (l : EdgeTuple ϑ → D.GridForm z Γ'.diagonalIndex Γ'.diagonalIndex →ₗ[ℂ] ℂ)
      (hl : DependsOn l ((Γ'.half !z).edges !z)) :
      ∑ S ∈ tuplesOn ϑ Γ'.edges, Ψ' ϑ S * l S ((q.down.right.append r).formMap S z F) =
      κ / c ϑ * ∑ S ∈ tuplesOn ϑ Γ.edges, Ψ ϑ S * l S ((q.right.down.append r).formMap S z F) := by
    rw [h_old, h_new]
    exact sum_formMap_eq_of_squareLaw (h_turn ϑ) (by grind) (by grind) (h_match ϑ) (h_law ϑ) F
      (hl.mono (by grind))
  have h_period : ∀ x : D.PeriodTriple, gridPeriod Γ' Ψ' g x = κ / c x.1 * gridPeriod Γ Ψ g x := by
    rintro ⟨ϑ, F₀, F₁⟩
    -- The form that starts in the grid `z` crosses the square, the other half gives the functional.
    cases z
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₀
        (fun S ↦ (diagonalPeriodForm ϑ Γ'.diagonalIndex_le g).flip
          ((Γ'.half true).formMap S true F₁))
        fun S S' h ↦ by simp only [(Γ'.half true).formMap_congr (z := true) h]
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₁
        (fun S ↦ diagonalPeriodForm ϑ Γ'.diagonalIndex_le g ((Γ'.half false).formMap S false F₀))
        fun S S' h ↦ by simp only [(Γ'.half false).formMap_congr (z := false) h]
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod Γ Ψ g x = β * Ξ x := hΞ g
  exact ⟨κ * β, fun x ↦ by simp [h_period, hβ, field]⟩

end RowLadder

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DiagonalTurns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Turns on the diagonal, and the transfer of periods from the first path to the last

A turn on the diagonal replaces the node `(j, j)` of a path through the two grids by
`(j + 1, j + 1)`. A seesaw moves the period to the space `S = Ỹ^(j+1)_j = Y^(j+1)_j` common to both
paths, where the line contributes a theta kernel. There the line is reversed and the two maps are
exchanged, and a second seesaw moves the period on. Together with the turns off the diagonal this
transfers the periods from the first path to the last.

## Main definitions and results

* `New.Data.columnPeriod`, `New.Data.rowPeriod`: the integrals over the group of `S`.
* `New.Data.isProportional_of_columnPeriod`, `New.Data.IsProportional.exists_rowPeriod_eq_mul`: the
  seesaws.
* `New.Data.exists_columnLineKernel_eq`: reversing the line.
* `New.Data.exists_transfersPeriods_of_turn`: one turn, with the absolute value of its constant.
* `New.Data.exists_transfersPeriods_first_last`: the `m ^ 2` turns composed.

Notions from other files:
* `D.gridSpace 0 false a b` is the space `Y^a_b` and `D.gridSpace 0 true a b` is `Ỹ^b_a`; their
  bases are indexed by `D.GridIndex`.
* `modKernel S T a b 𝔪 Ψ p` is the theta kernel of the pair `(S, T)` with characters `a`, `b` of
  `[U(1)]`, for a function `Ψ` on matrices modulo `𝔪` and a polynomial `p`. On a space of rank `k`
  the character `a` gives the splitting character `New.AutChar.spaceChar`, the base change of `a`
  times `υ ^ (-k)`.
* `D.GridForm false a b` holds the conjugate forms on `Y^a_b`, and `D.GridForm true a b` the forms
  on `Ỹ^b_a`. In sums over tuples of matrices, one for each edge, the letter `S` names the tuple.
* `IsProportional Γ Ψ Ξ`, written `Ψ ∝ Ξ`: the periods of `Ψ` on the path `Γ` are multiples of `Ξ`
  by numbers that depend neither on the twist nor on the forms.
* `TransfersPeriods Γ' Γ k c`: path data `Ψ'` on `Γ'` give path data `Ψ` on `Γ`, with the bound for
  the number of roots of unity in a value multiplied by `k`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
* `D.HasAbsUpToNormPower c f`: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²`, with `Q` the modulus of the twist `ϑ`
  and with `C`, `k` independent of `ϑ`.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule

variable {P : Parameters} {D : Data P} {j : ℕ}

/-- The weight function of `columnLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the
theta kernel from the line `E ẽ_j` to `S = Y^(j+1)_j`, for the point mass at the column `v` and the
polynomial `p`, taken at `flipScalar ^ j` on the line and at the image `subdiagMap g` of `g` in the
group of `S`. -/
lemma columnLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (columnLineKernel j ϑ v p).weightFn g =
      modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
        (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) (Pi.single v 1) p
        (1, (gridModulus ϑ).flipScalar ^ j) (D.subdiagMap j g) :=
  rfl

/-- The weight function of `rowLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the theta
kernel from `S = Y^(j+1)_j` to the line `E ẽ_(j+1)`, for the point mass at the row `v'` and the
polynomial `p`, taken at the image `subdiagMap g` of `g` in the group of `S` and at
`flipScalar ^ (j + 1)` on the line. -/
lemma rowLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (rowLineKernel j ϑ v' p).weightFn g =
      modKernel (D.gridSpace 0 false (j + 1) j) (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
        (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
        (Pi.single v' 1) p (D.subdiagMap j g) (1, (gridModulus ϑ).flipScalar ^ (j + 1)) :=
  rfl

/-- The path through `(j, j)` has the edges of the halves `q b` in the grids `b` (`false` for that
of the `Y`) and the old edges of the corner, from `Y^j_j` and `Ỹ^j_j` to the nodes that it keeps. -/
lemma edges_downPath (q : Bool → GridPath 0 D.m j (j + 1)) : (downPath q).edges =
    (D.diagonalCorner j).oldEdges ((q false).edges false ∪ (q true).edges true) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- The path through `(j + 1, j + 1)` has the edges of the halves `q b` in the grids `b` and the new
edges of the corner, from the nodes that it keeps to `Y^(j+1)_(j+1)` and `Ỹ^(j+1)_(j+1)`. -/
lemma edges_rightPath (q : Bool → GridPath 0 D.m j (j + 1)) : (rightPath q).edges =
    (D.diagonalCorner j).newEdges ((q false).edges false ∪ (q true).edges true) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- The characters `gridChar ϑ c l` of an edge of index `l`, vertical for `c = true` and horizontal
for `c = false`, agree at `Ỹ^(j+1)_j` and at `Y^(j+1)_j`, as the ranks are equal. -/
lemma gridChar_subdiag (ϑ : D.MFoldTwist) (c : Bool) (l : ℕ) :
    gridChar ϑ c l (D.GridIndex true j (j + 1)) = gridChar ϑ c l (D.GridIndex false (j + 1) j) := by
  simp only [gridChar, card_congr (D.subdiagEquiv j)]

/-- The kernel of the edge from `Ỹ^j_j = Y^j_j ⊕ E ẽ_j` to `Ỹ^(j+1)_j`, at the points `h ⊕ u ^ j`
(with `u = flipScalar`) and `g`, is the product of the kernel `columnLineKernel` of the line at `g`
and the kernel of the edge from `Y^j_j` to `S = Y^(j+1)_j` at `h` and `subdiagMap g`. The matrix `X`
of the edge is cut into columns, and the polynomial is a product of `A` in the variables of `Y^j_j`
and `B` in those of the line. -/
lemma modKernel_eq_columnLineKernel_mul (ϑ : D.MFoldTwist) (hj : j < D.m)
    (X : Matrix (D.GridIndex true j (j + 1)) (D.GridIndex true j j) (gridModulus ϑ).ResidueRing)
    (A : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × D.GridIndex false j j) ℂ)
    (B : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (h : New.G D.E (D.gridSigns false 0 j j)) (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    modKernel (D.gridSpace 0 true j j) (D.gridSpace 0 true j (j + 1))
        (gridChar ϑ false j (D.GridIndex true j j))
        (gridChar ϑ false j (D.GridIndex true j (j + 1))) (gridModulus ϑ) (Pi.single X 1)
        (renameRowsCols (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inl) A *
          renameRowsCols (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inr) B)
        (.reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj.le)
          (.sum (h, 1, (gridModulus ϑ).flipScalar ^ j))) g =
      (columnLineKernel j ϑ (X.submatrix (D.subdiagEquiv j).symm (D.gridDiagEquiv j)).toCols₂
          B).weightFn g *
        modKernel (D.gridSpace 0 false j j) (D.gridSpace 0 false (j + 1) j)
          (gridChar ϑ false j (D.GridIndex false j j))
          (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ)
          (Pi.single (X.submatrix (D.subdiagEquiv j).symm (D.gridDiagEquiv j)).toCols₁ 1) A h
          (D.subdiagMap j g) := by
  let ι : D.GridIndex false (j + 1) j ≃ D.GridIndex true j (j + 1) := (D.subdiagEquiv j).symm
  let e : D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j := D.gridDiagEquiv j
  -- The characters agree by the parities of the ranks, as `D.t` is odd.
  have h_char : gridChar ϑ false j (D.GridIndex true j j) =
      gridChar ϑ false j (D.GridIndex false j j) * 1 := by
    obtain ⟨t, ht⟩ := D.t_odd
    have h_rank : (card (D.GridIndex true j j) + 1) / 2 =
        (card (D.GridIndex false j j) + 1) / 2 := by
      simp only [card_gridIndex, ht, Bool.toNat_true, Bool.toNat_false]
      grind
    simp [gridChar, h_rank]
  -- The point mass at `X` is the product of the point masses at its two blocks of columns.
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix ι e).toCols₁ 1 : _ → ℂ) (Y.submatrix ι e).toCols₁ *
        (Pi.single (X.submatrix ι e).toCols₂ 1 : _ → ℂ) (Y.submatrix ι e).toCols₂ := by
    ext Y
    have h_inj : (Y.submatrix ι e = X.submatrix ι e) ↔ Y = X :=
      (Matrix.reindex ι.symm e.symm).injective.eq_iff
    simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, ← fromCols_ext_iff, fromCols_toCols,
      h_inj]
  have h_poly : renameRowsCols ι (e ∘ .inl) A * renameRowsCols ι (e ∘ .inr) B =
      renameRowsCols ι e (renameRowsCols id .inl A * renameRowsCols id .inr B) := by
    simp [Prod.map_comp_map]
  rw [columnLineKernel_weightFn, eq_comm, mul_comm, ← modKernel_sum_left,
    ← modKernel_reindex e (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj.le) ι
      (D.gridSigns_subdiagEquiv j),
    reindex_subdiagMap, h_char, gridChar_subdiag, h_datum, h_poly, gridSpace_diag hj.le,
    D.gridSpace_subdiagEquiv j]

/-- The product of the kernel `rowLineKernel` of the line at `g` and the kernel of the edge from
`S = Y^(j+1)_j` to `Y^(j+1)_(j+1)` at `subdiagMap g` and `h` is the kernel of the edge from
`Ỹ^(j+1)_j` to `Ỹ^(j+1)_(j+1) = Y^(j+1)_(j+1) ⊕ E ẽ_(j+1)` at the points `g` and `h ⊕ u ^ (j + 1)`,
with `u = flipScalar`. -/
lemma rowLineKernel_mul_modKernel (ϑ : D.MFoldTwist) (hj : j < D.m)
    (X : Matrix (D.GridIndex true (j + 1) (j + 1)) (D.GridIndex true j (j + 1))
      (gridModulus ϑ).ResidueRing)
    (A : MvPolynomial (D.Φ × D.GridIndex false (j + 1) (j + 1) × D.GridIndex false (j + 1) j) ℂ)
    (B : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1)))
    (h : New.G D.E (D.gridSigns false 0 (j + 1) (j + 1))) :
    (rowLineKernel j ϑ (X.submatrix (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm).toRows₂
          B).weightFn g *
        modKernel (D.gridSpace 0 false (j + 1) j) (D.gridSpace 0 false (j + 1) (j + 1))
          (gridChar ϑ true j (D.GridIndex false (j + 1) j))
          (gridChar ϑ true j (D.GridIndex false (j + 1) (j + 1))) (gridModulus ϑ)
          (Pi.single (X.submatrix (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm).toRows₁ 1) A
          (D.subdiagMap j g) h =
      modKernel (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 true (j + 1) (j + 1))
        (gridChar ϑ true j (D.GridIndex true j (j + 1)))
        (gridChar ϑ true j (D.GridIndex true (j + 1) (j + 1))) (gridModulus ϑ) (Pi.single X 1)
        (renameRowsCols (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm
          (renameRowsCols .inl id A * renameRowsCols .inr id B)) g
        (.reindex (D.gridDiagEquiv (j + 1)) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj)
          (.sum (h, 1, (gridModulus ϑ).flipScalar ^ (j + 1)))) := by
  let ι : D.GridIndex false (j + 1) j ≃ D.GridIndex true j (j + 1) := (D.subdiagEquiv j).symm
  let e : D.GridIndex false (j + 1) (j + 1) ⊕ Unit ≃ D.GridIndex true (j + 1) (j + 1) :=
    D.gridDiagEquiv (j + 1)
  -- The characters differ by `υ` by the parities of the ranks, as `D.t` is odd.
  have h_char : gridChar ϑ true j (D.GridIndex true (j + 1) (j + 1)) =
      gridChar ϑ true j (D.GridIndex false (j + 1) (j + 1)) * WeilData.upsilonU1 := by
    obtain ⟨t, ht⟩ := D.t_odd
    have h_rank : card (D.GridIndex true (j + 1) (j + 1)) / 2 =
        card (D.GridIndex false (j + 1) (j + 1)) / 2 + 1 := by
      simp only [card_gridIndex, ht, Bool.toNat_true, Bool.toNat_false]
      grind
    simp [gridChar, h_rank, mul_assoc, pow_succ]
  -- The point mass at `X` is the product of the point masses at its two blocks of rows.
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix e ι).toRows₁ 1 : _ → ℂ) (Y.submatrix e ι).toRows₁ *
        (Pi.single (X.submatrix e ι).toRows₂ 1 : _ → ℂ) (Y.submatrix e ι).toRows₂ := by
    ext Y
    have h_inj : (Y.submatrix e ι = X.submatrix e ι) ↔ Y = X :=
      (Matrix.reindex e.symm ι.symm).injective.eq_iff
    simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, ← fromRows_ext_iff, fromRows_toRows,
      h_inj]
  rw [rowLineKernel_weightFn, mul_comm, ← modKernel_sum_right,
    ← modKernel_reindex ι (D.gridSigns_subdiagEquiv j) e
      (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj),
    reindex_subdiagMap, h_char, gridChar_subdiag, h_datum, gridSpace_diag hj,
    D.gridSpace_subdiagEquiv j]

/-- Seesaw on the path through `(j, j)`: if all integrals `columnPeriod hj q Ψ z p` are multiples of
`Ξ` by constants that do not depend on the twist and the forms, then so are the periods of `Ψ` on
the path. -/
lemma isProportional_of_columnPeriod (hj : j < D.m) {q : Bool → GridPath 0 D.m j (j + 1)}
    {Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} {Ξ : D.PeriodTriple → ℂ}
    (h_column : ∀ (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
      (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ),
      ∃ β : ℂ, ∀ x : D.PeriodTriple, columnPeriod hj q Ψ z p x = β * Ξ x) :
    IsProportional (downPath q) Ψ Ξ := by
  intro g
  -- By `seesaw_periods` it suffices that the polynomials whose kernel splits into a weight with
  -- proportional periods and a kernel on the edge from `Y^j_j` span all polynomials. The variables
  -- split into two blocks of columns, and the products `A * B` span.
  have h_cover : ∀ i : D.Φ × D.GridIndex true j (j + 1) × D.GridIndex true j j,
      i ∈ Set.range (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inl))) ∪
        Set.range (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inr))) := by
    simp [reindex_equiv (D.gridDiagEquiv j)]
  -- The edge from `Y^j_j` to `S` is a lift, the edge from `Ỹ^j_j` to `S` a transposed lift.
  refine (seesaw_periods D.PeriodTriple (W := fun x ↦ tuplesOn x.1 (downPath q).edges)
    (u := fun x ↦ Ψ x.1) (T := D.gridSpace 0 false (j + 1) j) (S' := D.gridSpace 0 true j (j + 1))
    (isEdgeFamily_grid_succ_left Prod.fst hj hj.le) (isEdgeFamily_grid_succ_right Prod.fst hj.le hj)
    fun p _ ↦ ?_).imp fun β hβ x ↦ hβ x
  refine mul_le.2 ?_ (mem_rename_range_mul _ _ h_cover p)
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  -- A product `A * B` qualifies, with `A` on the edge from `Y^j_j` and `B` in the weight on `S`.
  refine subset_span ⟨A, fun x S ↦ Pi.single ((D.diagonalCorner j).oldMatrix S).toRows₂ 1,
    fun x S ↦ columnLineKernel j x.1 ((D.diagonalCorner j).oldColumn S) B, fun z ↦ h_column z B,
    fun x S g₁ g₂ ↦ ?_⟩
  -- The weight of the period on the path is the constant `1`.
  exact (one_mul _).trans (modKernel_eq_columnLineKernel_mul x.1 hj (S (columnEdge true j j)) A B g₁
    g₂)

/-- Seesaw on `rightPath q`, the path through `(j + 1, j + 1)` that continues the halves `q`: if
`IsProportional (rightPath q) Ψ Ξ` holds, i.e. the periods of `Ψ` on that path are multiples of `Ξ`
by constants independent of the twist and the forms, then there is `β` with
`rowPeriod hj q Ψ z p x = β * Ξ x` for every `x : D.PeriodTriple`. -/
lemma IsProportional.exists_rowPeriod_eq_mul (hj : j < D.m) {q : Bool → GridPath 0 D.m j (j + 1)}
    {Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    {Ξ : D.PeriodTriple → ℂ} (h_path : IsProportional (rightPath q) Ψ Ξ)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ) :
    ∃ β : ℂ, ∀ x : D.PeriodTriple, rowPeriod hj q Ψ z p x = β * Ξ x := by
  refine (seesaw_periods D.PeriodTriple (W := fun x ↦ tuplesOn x.1 (rightPath q).edges)
    (u := fun x ↦ Ψ x.1) (T := D.gridSpace 0 true (j + 1) (j + 1))
    (S' := D.gridSpace 0 false (j + 1) (j + 1)) (isEdgeFamily_grid_succ_left Prod.fst hj hj)
    (isEdgeFamily_grid_succ_right Prod.fst hj hj) fun A _ ↦ subset_span ?_).imp fun β hβ x ↦ hβ x
  -- With `p` fixed, every polynomial `A` on the edge to `Y^(j+1)_(j+1)` qualifies, with `A * p` on
  -- the edge to `Ỹ^(j+1)_(j+1)`, as the periods on the path are proportional by hypothesis.
  refine ⟨renameRowsCols (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm
      (renameRowsCols .inl id A * renameRowsCols .inr id p),
    fun x S ↦ Pi.single (S (rowEdge true j (j + 1))) 1, _, h_path, fun x S g g' ↦ ?_⟩
  -- The weight of the period on the path is the constant `1`.
  exact (rowLineKernel_mul_modKernel x.1 hj (S (rowEdge true j (j + 1))) A p g g').trans
    (one_mul _).symm

/-- The corner on the diagonal, which removes the nodes `Y^j_j`, `Ỹ^j_j` and adds `Y^(j+1)_(j+1)`,
`Ỹ^(j+1)_(j+1)`, is a turn of a path whose other edges are those of two halves `q` from `(0, m)` to
`(j, j + 1)`. These edges avoid the removed nodes and do not end at the added ones; at one kept node
the old edge is vertical and the new one is not; opposite edges of the corner have equal characters.
An admissible family has at `Ỹ^(j+1)_(j+1)` its element at `Y^(j+1)_(j+1)` extended by `1` on the
line, and it stays admissible if any `k` is put at `Y^j_j` and `k ⊕ 1` at `Ỹ^j_j`. -/
lemma isTurn_diagonalCorner (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (ϑ : D.MFoldTwist) :
    (D.diagonalCorner j).IsTurn ϑ ((q false).edges false ∪ (q true).edges true) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  -- The edges of the halves lie in the rectangle spanned by `(0, m)` and `(j, j + 1)`.
  endpoints_notMem := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  vertical := by simp [IsVerticalEdge]
  edgeChar_fst := by simp [edgeChar, IsVerticalEdge]
  edgeChar_snd := by simp [edgeChar, IsVerticalEdge]
  apply_highExt _ := fun ⟨_, h_diag⟩ ↦ h_diag (j + 1)
  exists_eq_low g hg k := by
    obtain ⟨h_end, h_diag⟩ := hg
    refine ⟨update (update g (false, j, j) k) (true, j, j) (blockInlGL (D.gridDiagEquiv j) k),
      ⟨fun z ↦ ?_, fun a ↦ ?_⟩, ?_, by simp, fun p hp hp' ↦ ?_⟩
    · have h_ne (b : Bool) : (z, 0, D.m) ≠ (b, j, j) := by grind
      rw [update_of_ne (h_ne true), update_of_ne (h_ne false)]
      exact h_end z
    · obtain rfl | ha := eq_or_ne a j
      · simp
      · simpa [ha] using h_diag a
    · simp
    · rw [update_of_ne hp', update_of_ne hp]

/-- The character of the corner on the diagonal is the inverse product of the characters `edgeChar`
modulo `𝔪` of the edges `Y^j_j → Y^j_(j+1)` (`columnEdge`) and `Y^j_j → Y^(j+1)_j` (`rowEdge`),
since the edge from `Ỹ^j_j` to `Ỹ^(j+1)_j` has the character of the latter. -/
lemma char_diagonalCorner (ϑ : D.MFoldTwist) : (D.diagonalCorner j).char ϑ =
    (edgeChar ϑ (columnEdge false j j) * edgeChar ϑ (rowEdge false j j))⁻¹ := by
  simp [Corner.char, edgeChar, IsVerticalEdge]

/-- For `S = Y^(j+1)_j` the number of columns modulo `𝔪`, the modulus `gridModulus ϑ`, is at most
`vectorCountBound ϑ`. -/
lemma card_column_le_vectorCountBound (hj : j < D.m) (ϑ : D.MFoldTwist) :
    card (Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing) ≤ vectorCountBound
      ϑ :=
  (card_congr Matrix.of.symm).trans_le <| by
    simpa [vectorCountBound] using Nat.pow_le_pow_right Fintype.card_pos
      (D.card_gridIndex_le hj hj.le)

/-- If the kernel from the line with column `v` is `c` times the Fourier transform of the kernels to
the line with rows `v'`, the same holds for their `periodPairing`, the integral of such a kernel
against a form `φ` on `Ỹ^(j+1)_j` and a form `y` on `Y^(j+1)_j` translated by the point `z` of the
archimedean group `GInf`. -/
lemma periodPairing_columnLineKernel_eq (hj : j < D.m) {ϑ : D.MFoldTwist}
    {v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing}
    {p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ}
    {p' : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ}
    {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ} {c : ℂ}
    (h_line : ∀ g : New.G D.E (D.gridSigns true 0 j (j + 1)),
      (columnLineKernel j ϑ v p).weightFn g =
      c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
        ψ (v' * v).trace * (rowLineKernel j ϑ v' p').weightFn g)
    (z : GInf D.E (D.gridSigns false 0 (j + 1) j)) (φ : D.GridForm true j (j + 1))
    (y : D.GridForm false (j + 1) j) :
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (columnLineKernel j ϑ v p) z φ y =
      c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
        ψ (v' * v).trace *
          periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (rowLineKernel j ϑ v' p') z φ
            y := by
  let F v' (g : New.G D.E (D.gridSigns true 0 j (j + 1))) : ℂ :=
    (rowLineKernel j ϑ v' p').weightFn g *
      (φ g * y ((rowLineKernel j ϑ v' p').comparisonMap g * (z, 1)))
  have h_int v' : Integrable (F v') (D.gridSpace 0 true j (j + 1)).quotMeasure := by
    simpa only [mul_assoc] using integrable_moderate_mul_forms
      (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (rowLineKernel j ϑ v' p') φ y
  have h_swap : ∫ g, ∑ v', ψ (v' * v).trace * F v' g ∂(D.gridSpace 0 true j (j + 1)).quotMeasure =
      ∑ v', ψ (v' * v).trace * ∫ g, F v' g ∂(D.gridSpace 0 true j (j + 1)).quotMeasure := by
    simp [integral_finsetSum _ fun v' _ ↦ (h_int v').const_mul _, integral_const_mul]
  simp only [periodPairing, LinearMap.mk₂_apply, h_line, sum_mul, mul_assoc, integral_const_mul]
  -- Both weights have the comparison map `D.subdiagMap j`.
  exact congrArg (c * ·) h_swap

/-- Reversing the line and crossing the square `(j, j)`, for one triple `x` of a twist and two
forms. Suppose the kernels from the line for the polynomial `p` (`columnLineKernel`) are `c` times
the Fourier transforms of the kernels to the line for the polynomial `p'` (`rowLineKernel`), the
exchange on the square with identification `σ` of its sides holds with factor `C`, and `Ψ`, with `X`
and `v'` put on the new edges by `newTuple`, corresponds under `σ` to the Fourier transform of `Ψ'`
in the column of the line. Then `columnPeriod` of `Ψ'` for `p` is `c * C` times `rowPeriod` of `Ψ`
for `p'`. -/
lemma columnPeriod_eq_mul_rowPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    {Ψ Ψ' : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} {x : D.PeriodTriple}
    {p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ}
    {p' : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ}
    {ψ : AddChar (gridModulus x.1).ResidueRing ℂ} {c C : ℂ}
    {σ : D.GridIndex false j j ⊕ D.GridIndex false (j + 1) (j + 1) ≃
      D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j}
    (h_line : ∀ (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus x.1).ResidueRing)
      (g : New.G D.E (D.gridSigns true 0 j (j + 1))), (columnLineKernel j x.1 v p).weightFn g =
        c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus x.1).ResidueRing,
          ψ (v' * v).trace * (rowLineKernel j x.1 v' p').weightFn g)
    (h_law : ∀ (f : D.GridForm false j (j + 1)) (l : D.GridForm false (j + 1) j →ₗ[ℂ] ℂ),
      SquareLaw ((D.diagonalCorner j).char x.1) σ C
        (fun X : Matrix (D.GridIndex false (j + 1) (j + 1))
            (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
              (gridModulus x.1).ResidueRing ↦
          l (transposedMove X.toCols₂ (liftMove X.toCols₁ f)))
        (fun Y : Matrix (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
            (D.GridIndex false j j) (gridModulus x.1).ResidueRing ↦
          l (liftMove Y.toRows₂ (transposedMove Y.toRows₁ f))))
    (h_match : ∀ (S : EdgeTuple x.1)
      (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus x.1).ResidueRing),
      AreMatched ⊤ σ ((D.diagonalCorner j).char x.1)
        (fun X : Matrix (D.GridIndex false (j + 1) (j + 1))
            (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
              (gridModulus x.1).ResidueRing ↦
          Ψ x.1 ((D.diagonalCorner j).newTuple S X v'))
        ((D.diagonalCorner j).columnFourier ψ (Ψ' x.1) S v'))
    (z : GInf D.E (D.gridSigns false 0 (j + 1) j)) :
    columnPeriod hj q Ψ' z p x = c * (C * rowPeriod hj q Ψ z p' x) := by
  obtain ⟨ϑ, y, φ⟩ := x
  -- The form that arrives at the square, and the pairing with the form that arrives at `S`.
  let f (S : EdgeTuple ϑ) (v' : Matrix Unit (D.GridIndex false (j + 1) j)
    (gridModulus ϑ).ResidueRing) :
      D.GridForm false j (j + 1) × (D.GridForm false (j + 1) j →ₗ[ℂ] ℂ) :=
    ((q false).formMap S false y, periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (rowLineKernel j ϑ v' p') z ((q true).formMap S true φ))
  have h_dep : DependsOn f ↑((q false).edges false ∪ (q true).edges true) := fun S S' h ↦ by
    have h_map (b : Bool) : (q b).formMap S b = (q b).formMap S' b :=
      (q b).formMap_congr fun e he ↦ h e (by cases b <;> simp [he])
    simp only [f, h_map]
  have h_square : ∑ S ∈ tuplesOn ϑ (downPath q).edges, Ψ' ϑ S *
      ∑ v', ψ (v' * (D.diagonalCorner j).oldColumn S).trace *
        (f S v').2 (liftMove ((D.diagonalCorner j).oldMatrix S).toRows₂
          (transposedMove ((D.diagonalCorner j).oldMatrix S).toRows₁ (f S v').1)) =
      C * rowPeriod hj q Ψ z p' (ϑ, y, φ) := by
    rw [rowPeriod, edges_rightPath, edges_downPath]
    exact (isTurn_diagonalCorner hj q ϑ).sum_eq_of_squareLaw h_match
      (fun i : D.GridForm false j (j + 1) × (D.GridForm false (j + 1) j →ₗ[ℂ] ℂ) ↦ h_law i.1 i.2)
      h_dep
  rw [columnPeriod, ← h_square, mul_sum]
  simp only [f, periodPairing_columnLineKernel_eq hj (h_line _), mul_left_comm]

/-- One turn on the diagonal, at `j < m`. There are numbers `c ϑ ≠ 0` of absolute value
`turnRatio j j ϑ` up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that the following holds for all pairs `q` of monotone paths from `(0, m)` to `(j, j + 1)`, one
in each grid. Path data `Ψ'` on `downPath q` give path data `Ψ` on `rightPath q`, with the bound for
the number of roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`. -/
lemma exists_transfersPeriods_diagonal (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio j j) ∧
      ∀ q : Bool → GridPath 0 D.m j (j + 1),
        TransfersPeriods (downPath q) (rightPath q) vectorCountBound c := by
  -- Reverse the line and exchange on the square, between two seesaws.
  obtain ⟨κ, σ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower false hj hj
  obtain ⟨τ, ψ, c_line, h_norm, h_line⟩ := D.exists_columnLineKernel_eq j
  refine ⟨c / c_line, ?_, fun q N Ψ' hΨ' ↦ ?_⟩
  · have h_inv : D.HasAbsUpToNormPower (fun ϑ ↦ (c_line ϑ : ℂ)⁻¹) 1 :=
      .of_norm_sq_eq_mul_card_zpow _ 1 (card (D.GridIndex false (j + 1) j))
        (by simpa [field, eq_comm] using h_norm)
    simpa [div_eq_mul_inv, Pi.mul_def] using hc.mul h_inv
  have h_exists_matched (ϑ : D.MFoldTwist) : ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (vectorCountBound ϑ * N ϑ) (rightPath q).edges Ψ ∧
      ∀ S v', AreMatched ⊤ σ ((D.diagonalCorner j).char ϑ)
        (fun X ↦ Ψ ((D.diagonalCorner j).newTuple S X v'))
        ((D.diagonalCorner j).columnFourier (ψ ϑ) (Ψ' ϑ) S v') := by
    simp only [edges_downPath, edges_rightPath] at hΨ' ⊢
    obtain ⟨Ψ, hΨ, h_match⟩ := (isTurn_diagonalCorner hj q ϑ).exists_isPathDatum (hΨ' ϑ) σ (ψ ϑ)
    exact ⟨Ψ, hΨ.mono (Nat.mul_le_mul_right _ (card_column_le_vectorCountBound hj ϑ)), h_match⟩
  choose Ψ hΨ h_match using h_exists_matched
  refine ⟨Ψ, hΨ, fun Ξ hΞ ↦ isProportional_of_columnPeriod hj fun z p ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hΞ.exists_rowPeriod_eq_mul hj z (τ p)
  simp only [← char_diagonalCorner] at h_law
  refine ⟨κ * β, fun x ↦ ?_⟩
  calc columnPeriod hj q Ψ' z p x
    _ = c_line x.1 * (κ / c x.1 * rowPeriod hj q Ψ z (τ p) x) :=
      columnPeriod_eq_mul_rowPeriod hj q (fun v ↦ h_line x.1 v p) (h_law x.1) (h_match x.1) z
    _ = κ * β * (Ξ x / (c / c_line) x.1) := by simp [hβ, Units.val_div_eq_div_val, field]

/-- One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a
constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)`
path data `Ψ'` on the old path give path data `Ψ` on the new one, with the bound for the number of
roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`. -/
theorem exists_transfersPeriods_of_turn {j i : ℕ} (hi : i < D.m) (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio i j) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn (i, j) Γ → TransfersPeriods Γ' Γ vectorCountBound c := by
  have h_one_le : (1 : D.MFoldTwist → ℕ) ≤ vectorCountBound := fun _ ↦ pow_pos Fintype.card_pos _
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal false hij hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, r, hΓ', rfl⟩ := h_turn.exists_corner_of_lt hij
    exact (h_transfer Γ' q r hΓ').mono h_one_le
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_diagonal hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, rfl, rfl⟩ := h_turn.exists_eq_down_and_eq_right
    exact h_transfer q
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal true hij hi
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, r, hΓ', rfl⟩ := h_turn.exists_half_true_eq_of_gt hij
    exact (h_transfer Γ' q r hΓ').mono h_one_le

/-- There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of
`turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that path data `Ψ'` on the first path give path data `Ψ` on the last, with the bound for the
number of roots of unity in a value multiplied by `vectorCountBound ^ m ^ 2`, and `Ψ ∝ Ξ` implies
`Ψ' ∝ Ξ / c`. -/
theorem exists_transfersPeriods_first_last_oai (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
    TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2) c := by
  have h_turn (s : ℕ × ℕ) (hs : s ∈ range D.m ×ˢ range D.m) : ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ ↦ c ϑ) (D.turnRatio s.1 s.2) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn s Γ → TransfersPeriods Γ' Γ vectorCountBound c :=
    exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
      (mem_range.1 (mem_product.1 hs).2)
  choose! c hc h_transfer using h_turn
  refine ⟨∏ s ∈ range D.m ×ˢ range D.m, c s, ?_, ?_⟩
  · simpa only [Finset.prod_fn, Finset.prod_apply, Units.coe_prod] using HasAbsUpToNormPower.prod hc
  rw [show D.m ^ 2 = #(range D.m ×ˢ range D.m) by simp [sq]]
  apply TwoGridPath.turn_induction
    (motive := fun Γ T ↦ TransfersPeriods Γ (.last D.m) (vectorCountBound ^ #T) (∏ s ∈ T, c s))
  · simpa using TransfersPeriods.refl (.last D.m)
  · intro Γ' s Γ T hΓ hs ih
    rw [card_insert_of_notMem hs, prod_insert hs, pow_succ']
    exact (h_transfer s hΓ.mem_product Γ' Γ hΓ).trans ih

end New.Data

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.exists_transfersPeriods_first_last_oai := @GRHReadable.New.Data.exists_transfersPeriods_first_last_oai
