-- Prove2me | solution 1 for GRHReadable.New.Data.primeRemainder_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:22:27.400892+00:00
-- url     : https://prove2.me/submissions/8f42ebdd-d7bf-4c75-aa83-6a7933d7b15c

import Mathlib
import Definitions.hex_81.hex_72.Def_GRHReadableT193
import Theorems.hex_93.hex_f5.Thm_GRHReadable_New_Data_enough_forms
import Theorems.hex_5e.hex_c7.Thm_GRHReadable_New_Data_integral_forms_long
import Theorems.hex_f3.hex_58.Thm_GRHReadable_New_Data_span_short_integralRamified_eq_top
import Theorems.hex_0d.hex_6f.Thm_GRHReadable_New_Hall_classInner_evalGL
import Theorems.hex_0b.hex_ac.Thm_GRHReadable_New_IsChar_mem_virtualChars
import Theorems.hex_25.hex_48.Thm_GRHReadable_New_IsLabel_isIrreducibleChar_labelChar
import Theorems.hex_85.hex_d6.Thm_GRHReadable_New_rankInner_labelChar

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.MvPolynomial _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.GRHReadable.New.«GL» _root_.GRHReadable.Finset _root_.Finset

namespace LevelPlaces

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace LevelForm

/-! ### Coordinates of a form -/

/-- If the classes have no nontrivial automorphisms, then ‖φ‖²_σ is the squared norm of the
conjugated coordinates for `valueMetric`. -/
lemma normSqAt_eq_re_valueCoord
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥) (σ : ℂ ≃+* ℂ)
    (φ : S.LevelForm H χ κ e) :
    φ.normSqAt σ =
      (star (σ ∘ valueCoord φ) ⬝ᵥ (valueMetric H κ).map (↑) *ᵥ (σ ∘ valueCoord φ)).re := by
  rw [← stdClassSum_gramForm_eq h_free, ← Complex.reLm_coe, map_classSum]
  simp [normSqAt, weylNormSq, gramForm_apply]

end LevelForm

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of finite groups: averages, virtual characters and central projections

This file sets up the character theory of a finite group `G` that is used for the characters of
`GL n` over a finite field. From Wedderburn's theorem it derives criteria for irreducibility.

## Main definitions and results

* `New.IsIrreducibleChar`: characters of norm one that satisfy the convolution identity with every
  class function.
* `New.virtualChars S G`: the `S`-span of the characters, a subalgebra of `G → ℂ`; for `S = ℤ` these
  are the virtual characters, for `S = ℕ` the characters (`New.isChar_of_mem_virtualChars`).
* `New.IsCentralProj`: central idempotents e of the group algebra ℂ[H] of any group H. Their
  coefficients are class functions; 1 − e, the image of e under a ring endomorphism of ℂ and tensor
  products are again central idempotents.
* `New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast`,
  `New.IsClassFunction.mem_virtualChars`, `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul`:
  criteria for a class function `f` to be an irreducible character, for `f` to be a combination of
  characters with coefficients in a given semiring, and for an element of `ℂ[G]` to be recovered
  from its product with `New.groupAlgElem f`. They are collected in
  `New.isIrreducibleChar_and_mem_virtualChars_and_exists_mul`.
* `New.IsCentralProj.isChar_card_mul_coeff`: for a central idempotent `e` of `ℂ[G]`, the function
  `g ↦ |G| · e(g)` is a character. Its pairing with any character is the rank of an idempotent, so a
  natural number. It is the character of a representation of dimension at most `|G|`
  (`New.IsCentralProj.exists_character_eq_and_finrank_le_card`), so the coefficients of `e` have
  norm at most `1` (`New.IsCentralProj.norm_coeff_le_one`).
* `New.IsCentralProj.self_adjoint`, `New.IsCentralProj.sum_norm_sq_conv_le`: a central idempotent of
  `ℂ[G]` acts self-adjointly for every `G`-invariant form that is sesquilinear for `σ⁻¹ ∘ conj ∘ σ`,
  complex conjugation transported along an automorphism `σ` of `ℂ`. So it acts as an orthogonal
  projection in every unitary representation. Hence convolution with it does not increase `ℓ²`
  norms.
-/

noncomputable section

/-!
## Averages, inner products, characters and group algebra elements

The basic definitions: `New.finMean`, `New.classInner`, `New.groupAlgElem` (a function `f` as the
element `∑ g, f g • g` of the group algebra), `New.IsChar`, `New.IsClassFunction` and
`New.IsIrreducibleChar`.
-/

namespace New

/-!
## Averages of complex functions on finite sets

`New.finMean f` is the mean of a complex function on a finite type.
-/

section Average

open _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {α β : Type*} {ι : Type*} [Finite α] [Finite β] {f : α → ℂ} {g : β → ℂ}

omit [Finite α] in
lemma finMean_eq [Fintype α] : finMean f = (∑ x : α, f x) / Fintype.card α := by
  rw [finMean, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

@[simp]
lemma finMean_const_mul (c : ℂ) : finMean (fun x : α ↦ c * f x) = c * finMean f := by
  simp [finMean_eq, mul_div, mul_sum]

@[simp]
lemma finMean_const [Nonempty α] (c : ℂ) : finMean (fun _ : α ↦ c) = c := by
  simp [finMean_eq]

lemma finMean_equiv (e : β ≃ α) (hfg : ∀ x : β, f (e x) = g x) : finMean f = finMean g := by
  simp [finMean_eq, ← hfg, card_congr e, Equiv.sum_comp]

end Average

/-!
## Characters and the algebra of virtual characters

* `New.IsChar.exists_sum_addChar_zpowers`: on a cyclic subgroup a character is a sum of linear
  characters; hence `New.IsChar.apply_inv`, `New.IsChar.isIntegral`, `New.IsChar.norm_apply_le` and
  `New.IsChar.star`.
-/

section VirtualCharacters

open _root_.ComplexConjugate _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.LinearMap _root_.IsMulCommutative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

/-! ### The algebra spanned by the characters -/

/-- The zero function is a character, that of the zero representation. -/
lemma isChar_zero : IsChar (0 : G → ℂ) :=
  ⟨.of (Representation.trivial ℂ G PUnit), funext fun _ ↦ (trace ℂ PUnit).map_zero⟩

/-- The sum of two characters is a character, that of the direct sum. -/
lemma IsChar.add (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ + ψ) := by
  obtain ⟨V, rfl⟩ := hχ
  obtain ⟨W, rfl⟩ := hψ
  exact ⟨.of (.prod V.ρ W.ρ), funext fun g ↦ trace_prodMap' (V.ρ g) (W.ρ g)⟩

lemma isChar_of_mem_virtualChars (hf : f ∈ virtualChars ℕ G) : IsChar f := by
  -- The characters form an additive submonoid, which is therefore its own `ℕ`-span.
  let M : AddSubmonoid (G → ℂ) := ⟨⟨{χ : G → ℂ | IsChar χ}, IsChar.add⟩, isChar_zero⟩
  have h_span : f ∈ (span ℕ (M : Set (G → ℂ))).toAddSubmonoid := hf
  rwa [span_nat_eq] at h_span

/-! ### Properties of a character -/

lemma IsChar.comp (hχ : IsChar χ) {H : Type*} [Group H] (p : H →* G) : IsChar (χ ∘ p) := by
  obtain ⟨V, rfl⟩ := hχ
  exact ⟨.of (V.ρ.comp p), rfl⟩

variable [Finite G]

lemma IsChar.exists_finMean_eq_natCast (hχ : IsChar χ) : ∃ m : ℕ, finMean χ = m := by
  -- the average of a character is the dimension of the invariants
  obtain ⟨V, rfl⟩ := hχ
  use Module.finrank ℂ (Representation.invariants V.ρ)
  simp [finMean_eq, ← V.average_char_eq_finrank_invariants, div_eq_inv_mul]

/-- Fourier inversion on a finite abelian group `A`: a function `φ : A → ℂ` is the sum of the
characters `l` of `A`, weighted by the averages of `x ↦ φ x * l (-x)`. -/
lemma sum_finMean_mul_addChar {A : Type*} [AddCommGroup A] [Finite A] (φ : A → ℂ) (a : A) :
    ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a = φ a := by
  classical
  calc ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a
      = (Fintype.card A : ℂ)⁻¹ * ∑ x : A, φ x * ∑ l : AddChar A ℂ, l (-x + a) := by
        simp only [finMean_eq, div_eq_inv_mul, map_add_eq_mul, mul_sum, sum_mul, mul_assoc]
        exact sum_comm
    -- orthogonality: `∑ l, l y` is the order of `A` if `y = 0`, and `0` otherwise
    _ = φ a := by simp [field, sum_apply_eq_ite, neg_add_eq_zero]

/-- On the cyclic subgroup `zpowers g` generated by `g`, a character `χ` of `G` is the sum of the
linear characters `l` of that subgroup (written additively) with multiplicities `m l : ℕ`. -/
lemma IsChar.exists_sum_addChar_zpowers (hχ : IsChar χ) (g : G) :
    ∃ m : AddChar (Additive (zpowers g)) ℂ → ℕ, ∀ (u : G) (hu : u ∈ zpowers g),
      ∑ l : AddChar (Additive (zpowers g)) ℂ, m l • l (Additive.ofMul ⟨u, hu⟩) = χ u := by
  -- The Fourier coefficient of `l` in the restriction of `χ` to `zpowers g` is the average of the
  -- character `χ * l⁻¹` of that group, a natural number.
  have h_nat (l : AddChar (Additive (zpowers g)) ℂ) :
      ∃ m : ℕ, finMean (fun x : Additive (zpowers g) ↦ χ x.toMul * l (-x)) = m := by
    have h_res : IsChar fun x : zpowers g ↦ χ x := hχ.comp (zpowers g).subtype
    have h_inv : IsChar fun x : zpowers g ↦ l (-Additive.ofMul x) :=
      isChar_monoidHom
        { toFun x := l (-Additive.ofMul x)
          map_one' := by simp
          map_mul' x y := by simp [map_add_eq_mul, mul_comm] }
    obtain ⟨m, hm⟩ := (h_res.mul h_inv).exists_finMean_eq_natCast
    exact ⟨m, (finMean_equiv Additive.ofMul fun _ ↦ rfl).trans hm⟩
  choose m hm using h_nat
  refine ⟨m, fun u hu ↦ ?_⟩
  calc
    _ = ∑ l : AddChar (Additive (zpowers g)) ℂ,
        finMean (fun x ↦ χ x.toMul * l (-x)) * l (.ofMul ⟨u, hu⟩) := by simp [hm]
    _ = χ u := sum_finMean_mul_addChar (fun x : Additive (zpowers g) ↦ χ x.toMul) (.ofMul ⟨u, hu⟩)

lemma IsChar.apply_inv (hχ : IsChar χ) (g : G) : χ g⁻¹ = conj (χ g) := by
  -- on `zpowers g` the character is a sum of linear characters `l`, and `l (-x) = conj (l x)`
  obtain ⟨m, hm⟩ := hχ.exists_sum_addChar_zpowers g
  calc χ g⁻¹ = ∑ l : AddChar (Additive (zpowers g)) ℂ, m l • l (-.ofMul ⟨g, mem_zpowers g⟩) :=
        (hm g⁻¹ (inv_mem (mem_zpowers g))).symm
    _ = conj (χ g) := by simp [← hm g (mem_zpowers g), map_neg_eq_conj]

/-- The values of a character of a finite group are algebraic integers. -/
lemma IsChar.isIntegral (hχ : IsChar χ) (g : G) : IsIntegral ℤ (χ g) := by
  -- `χ g` is a sum of values of linear characters, which are roots of unity
  have h_root (l : AddChar (Additive (zpowers g)) ℂ) (x : Additive (zpowers g)) :
      IsIntegral ℤ (l x) := by
    have h_pow : l x ^ orderOf l = 1 := by rw [← pow_apply, pow_orderOf_eq_one, one_apply]
    exact .of_pow (orderOf_pos l) (by simp [h_pow, isIntegral_one])
  obtain ⟨m, hm⟩ := hχ.exists_sum_addChar_zpowers g
  rw [← hm g (mem_zpowers g)]
  exact IsIntegral.sum _ fun l _ ↦ (h_root l _).nsmul (m l)

/-- The complex conjugate of a character is a character, that of the dual representation. -/
lemma IsChar.star (hχ : IsChar χ) : IsChar fun g : G ↦ conj (χ g) := by
  simp only [← hχ.apply_inv]
  obtain ⟨V, rfl⟩ := hχ
  exact ⟨.of (.dual V.ρ), funext fun g ↦ by simp⟩

end VirtualCharacters

/-!
## Central projections of group algebras and their tensor products

* `New.piTensorElem`: the tensor product ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i], for a finite
  index type ι. If every x_i is a central idempotent, so is ⊗ x_i
  (`New.IsCentralProj.piTensorElem`).
* `New.piTensorElem_apply_eq_zero`, `New.piTensorElem_mul_eq_zero`: a tensor product kills a vector,
  or another tensor product, as soon as one factor does.
-/

section CentralProjections

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {G : ι → Type _} [∀ i : ι, Group (G i)] [∀ i : ι, Finite (G i)] {H : Type*} [Group H]
  {x : ∀ i : ι, ℂ[G i]} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ H V) {e : ℂ[H]} {ρ : Representation ℂ (∀ i : ι, G i) V}

lemma IsClassFunction.commute (he : IsClassFunction e.coeff) (x : ℂ[H]) : Commute x e := by
  have h_swap (t g : H) : e.coeff (g * t⁻¹) = e.coeff (t⁻¹ * g) := by
    simpa [mul_assoc] using he (t⁻¹ * g) t
  ext g
  simp only [coeff_mul_apply_left x e, coeff_mul_apply_right e x, h_swap, mul_comm]

/-- An element `e` of the group algebra of a finite group `H` acts in the representation `σ` as
the sum of the operators `σ s` weighted by the coefficients of `e`. -/
lemma asAlgebraHom_eq_sum [Fintype H] : σ.asAlgebraHom e = ∑ s : H, e.coeff s • σ s := by
  simp [asAlgebraHom_def, MonoidAlgebra.lift_apply, sum_fintype]

lemma IsCentralProj.isIdempotentElem (h : IsCentralProj e) : IsIdempotentElem e := h.left

lemma IsCentralProj.isClassFunction (h : IsCentralProj e) : IsClassFunction e.coeff := h.right

/-- Two tensor products multiply to zero as soon as their factors in one place `i` do. -/
lemma piTensorElem_mul_eq_zero {y : (i : ι) → ℂ[G i]} (i : ι) (h_mul : x i * y i = 0) :
    piTensorElem x * piTensorElem y = 0 := by
  ext s
  simpa [← map_mul] using
    prod_eq_zero (f := fun j ↦ (x j * y j).coeff (s j)) (mem_univ i) (by simp [h_mul])

namespace IsCentralProj

lemma piTensorElem (h : ∀ i : ι, IsCentralProj (x i)) : IsCentralProj (New.piTensorElem x) := by
  have h_idem : IsIdempotentElem x := funext fun i ↦ (h i).isIdempotentElem
  exact ⟨h_idem.map New.piTensorElem, fun g s ↦ by simp [(h _).isClassFunction _ _]⟩

end IsCentralProj

end CentralProjections

/-!
## Irreducibility criteria and expansion of class functions

* `New.sum_mul_trace_block_eq_card_mul`, `New.classInner_eq_sum_of_eq_sum`: the trace computation
  behind the expansion of a class function in the block characters, and Parseval's identity.
* `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff`: `∑ g, conj (χ g) • g` acts as zero in `ρ` iff
  `χ` is orthogonal to the character of `ρ`. `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero` is a
  sufficient condition for `∑ g, χ (i g * s) • g` to act as zero, `i` a group homomorphism.
-/

section IrreducibleCharacters

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.Representation _root_.Representation

attribute [local instance low] Fintype.ofFinite

variable {G H V : Type*} [Group G] [Finite G] [Group H] {χ f : G → ℂ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ G V}
  (Z : Type*) [CommSemiring Z] [Algebra Z ℂ]

section Blocks

variable {n : ℕ} {d : Fin n → ℕ} (e : ℂ[G] ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

omit [Finite G] in
/-- Let `e` identify `ℂ[G]` with a product of matrix algebras of sizes `d i`. There is a character
`χ` of degree `d i`, that of the dual of the `i`-th block, such that the `i`-th block of each
`y : G` has trace `χ y⁻¹`. -/
lemma exists_isChar_trace_block (i : Fin n) :
    ∃ χ : G → ℂ, IsChar χ ∧ χ 1 = d i ∧ ∀ y : G, (e (single y 1) i).trace = χ y⁻¹ := by
  let V : FDRep ℂ G := .of (dual (blockRepresentation e i))
  have hρ (y : G) : blockRepresentation e i y = toLin' (e (single y 1) i) := rfl
  refine ⟨V.character, ⟨V, rfl⟩, by simp [V], fun y ↦ ?_⟩
  simp [← trace_toLin'_eq, ← hρ, V, FDRep.character]

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras. For a class function `φ` the element
`∑ g, φ g • g` is central, so each of its blocks under `e` is a scalar matrix. -/
lemma IsClassFunction.exists_block_eq_algebraMap {φ : G → ℂ} (hφ : IsClassFunction φ) (i : Fin n) :
    ∃ c : ℂ, e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c := by
  have h_comm (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : Commute A (e (groupAlgElem φ)) := by
    simpa using (IsClassFunction.commute (e := groupAlgElem φ) hφ (e.symm A)).map e
  have h_center : e (groupAlgElem φ) i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Subalgebra.mem_center_iff.2 fun A ↦ by simpa using congrFun (h_comm (Pi.single i A)).eq i
  exact (IsCentral.mem_center_iff ℂ).1 h_center

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras (the blocks). If the `i`-th block of
`∑ g, φ g • g` is the scalar `c` and `χ` is a character such that the `i`-th block of each `y` has
trace `χ y⁻¹`, then `∑ x, conj (χ x) * φ (x * y) = c * χ y`. -/
lemma IsChar.sum_conj_mul_eq_of_block {φ : G → ℂ} {i : Fin n} {c : ℂ} (hχ : IsChar χ)
    (h_trace : ∀ y : G, (e (single y 1) i).trace = χ y⁻¹)
    (hc : e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c) (y : G) :
    ∑ x : G, conj (χ x) * φ (x * y) = c * χ y := by
  classical
  have h_repr : ∑ x : G, φ (x * y) • single x (1 : ℂ) = groupAlgElem φ * single y⁻¹ 1 := by
    ext x
    simp [Finsupp.single_apply]
  calc
    _ = (e (∑ x : G, φ (x * y) • single x (1 : ℂ)) i).trace := by
      simp [-MonoidAlgebra.smul_single, h_trace, hχ.apply_inv, mul_comm (φ _)]
    _ = c * χ y := by simp [h_repr, -MonoidAlgebra.smul_single, hc, h_trace, algebraMap_eq_smul_one]

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras (the blocks) of sizes `d i`. If the
`i`-th block of `∑ g, φ g • g` is the scalar `c i` for each `i`, then `|G| * φ g` is the sum over
`i` of `c i * d i` times the trace of the `i`-th block of `g⁻¹`. -/
lemma sum_mul_trace_block_eq_card_mul {φ : G → ℂ} {c : Fin n → ℂ}
    (hc : ∀ i : Fin n,
      e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) (c i)) (g : G) :
    ∑ i : Fin n, c i * (d i * (e (single g⁻¹ 1) i).trace) = Nat.card G * φ g := by
  classical
  -- Both sides are the trace of the left multiplication `L`, computed in the basis `b` of matrix
  -- units and in the group basis.
  let L : ℂ[G] →ₗ[ℂ] ℂ[G] := mulLeft ℂ (groupAlgElem φ * single g⁻¹ 1)
  let b : Module.Basis (Σ i : Fin n, Fin (d i) × Fin (d i)) ℂ ℂ[G] :=
    (Pi.basis fun i ↦ stdBasis ℂ (Fin (d i)) (Fin (d i))).map e.symm.toLinearEquiv
  calc ∑ i : Fin n, c i * (d i * (e (single g⁻¹ 1) i).trace)
      = traceAux ℂ b L := by
        simp [L, b, hc, traceAux, Matrix.trace, stdBasis, toMatrix_apply, ← mul_sum,
          Fintype.sum_prod_type, Fintype.sum_sigma, ← single_eq_of_single_single,
          algebraMap_eq_smul_one]
    _ = traceAux ℂ (basis G ℂ) L := by rw [traceAux_eq ℂ b (basis G ℂ)]
    _ = Nat.card G * φ g := by simp [L, traceAux, Matrix.trace, toMatrix_apply, basis]

end Blocks

variable (G) in
/-- A finite group has a finite family of characters in which every class function expands. -/
lemma exists_isExpansionFamily : ∃ (n : ℕ) (χ : Fin n → G → ℂ), IsExpansionFamily χ := by
  classical
  -- Wedderburn: `e` identifies `ℂ[G]` with a product of matrix algebras; `χ i` is the character of
  -- the dual of the `i`-th block, of degree `d i`, and that block of `y` has trace `χ i y⁻¹`.
  -- A class function `φ` acts by a scalar `c φ i` on the `i`-th block.
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  choose χ hχ hχ_one hχ_trace using exists_isChar_trace_block e
  choose! c hc using fun φ (hφ : IsClassFunction φ) ↦ hφ.exists_block_eq_algebraMap e
  have h_translate (φ : G → ℂ) (hφ : IsClassFunction φ) (i : Fin n) (y : G) :
      classInner (χ i) (fun x ↦ φ (x * y)) = (Nat.card G : ℂ)⁻¹ * (c φ i * χ i y) := by
    rw [← (hχ i).sum_conj_mul_eq_of_block e (hχ_trace i) (hc φ hφ i) y, classInner, finMean,
      finsum_eq_sum_of_fintype, div_eq_inv_mul]
  have h_inner (φ : G → ℂ) (hφ : IsClassFunction φ) (i : Fin n) :
      classInner (χ i) φ = (Nat.card G : ℂ)⁻¹ * (c φ i * d i) := by
    simpa only [mul_one, hχ_one] using h_translate φ hφ i 1
  refine ⟨n, χ, hχ, fun i ↦ by simp [hχ_one, NeZero.pos], fun {φ} hφ i y ↦ ?_,
    fun {φ} hφ ↦ funext fun g ↦ ?_⟩
  · rw [h_translate φ hφ, h_inner φ hφ, hχ_one]
    ring
  · have h_trace : ∑ i : Fin n, c φ i * (d i * χ i g) = Nat.card G * φ g := by
      simpa only [hχ_trace, inv_inv] using sum_mul_trace_block_eq_card_mul e (hc φ hφ) g
    simp [h_inner φ hφ, mul_assoc, ← mul_sum, h_trace]

variable {Z} in
/-- Let `f` be a class function on a finite group `G`. If the inner product of every character with
`f` comes from the semiring `Z`, then `f` is a `Z`-combination of characters. -/
lemma IsClassFunction.mem_virtualChars (hf : IsClassFunction f)
    (h_coeff : ∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) :
    f ∈ virtualChars Z G := by
  -- Every coefficient of the expansion of `f` in characters comes from `Z`.
  obtain ⟨n, χ, hχ⟩ := exists_isExpansionFamily G
  rw [hχ.eq_sum hf]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := h_coeff (χ i) (hχ.isChar i)
  simpa [hm] using Subalgebra.smul_mem _ (hχ.isChar i).mem_virtualChars m

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

section ProjectionCharacter

open _root_.MonoidAlgebra _root_.LinearMap _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Finset _root_.Finset

attribute [local instance low] Fintype.ofFinite

variable {G : Type*} [Group G] [Finite G] {e : ℂ[G]}

/-- If `e` is a central idempotent of the complex group algebra of a finite group `G`, then
`g ↦ |G| · e(g)`, with `e(g)` the coefficient of `g`, is the character of a finite-dimensional
representation of `G`. -/
lemma New.IsCentralProj.isChar_card_mul_coeff (h : IsCentralProj e) :
    IsChar fun g : G ↦ Nat.card G * e.coeff g := by
  -- The pairing of |G|·e with a character χ is the trace of e on a representation with character
  -- conj χ. As e acts there by an idempotent, this trace is a natural number, the rank.
  have h_class : IsClassFunction fun g ↦ Nat.card G * e.coeff g := by simp [h.isClassFunction _ _]
  -- A class function whose pairing with every character is in `ℕ` is an `ℕ`-combination of
  -- characters, hence a character.
  suffices h_nat : ∀ χ : G → ℂ, IsChar χ →
      ∃ m : ℕ, classInner χ (fun g ↦ Nat.card G * e.coeff g) = algebraMap ℕ ℂ m from
    isChar_of_mem_virtualChars (h_class.mem_virtualChars h_nat)
  intro χ hχ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FDRep ℂ G, ρ.character = fun g ↦ starRingEnd ℂ (χ g) := hχ.star
  have h_trace :
      classInner χ (fun g ↦ Nat.card G * e.coeff g) = trace ℂ ρ (asAlgebraHom ρ.ρ e) := by
    simp [classInner, finMean, finsum_eq_sum_of_fintype, ← congrFun hρ, asAlgebraHom_eq_sum,
      FDRep.character, sum_div, mul_rotate']
  use Module.finrank ℂ (range (asAlgebraHom ρ.ρ e))
  rw [h_trace, (h.isIdempotentElem.map _).isProj_range.trace, eq_natCast]

end ProjectionCharacter

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.BlockEmbeddings
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

variable [Fintype r]

attribute [local simp] _root_.GRHReadable.New.extendGL
/-- Outside the image of u, the rows of diag(g, 1) are those of the identity matrix. -/
lemma extendGL_apply_of_notMem_range [DecidableEq r]
    (u : r ↪ n) (g : GL r R) {i : n} (hi : i ∉ range u) (j : n) :
    extendGL u g i j = (1 : Matrix n n R) i j := by
  have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
  simp [extendGL, inclMatrix, Matrix.mul_apply, Matrix.one_apply, h_ne]

attribute [local instance] Prop.linearOrder

end New

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.GramDeterminant
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gram determinants

* `New.exists_extend_basis_of_span_eq_top`: an independent family is completed to a basis by members
  of a spanning set.
* `New.det_gram_comp`: `det ⟨u x_i, u x_k⟩ = (normDet u)² det ⟨x_i, x_k⟩` for a family `x` of as
  many vectors as the dimension of the source of `u`; here `(normDet u)² = det (u* u)`.
* `New.norm_det_mul_det_gram_mul_det_le_one`: a bound on a Gram determinant times `conj (det u')`
  and `det u` in a nonarchimedean field when the inner products of the families transformed by `u'`
  and `u` have norm at most `1`.
* `New.formGram`, `New.norm_det_formGram_le`, `New.norm_det_pairing_sq_le`: Gram matrices for a
  form given by a matrix; a consequence of Hadamard's inequality and the Cauchy–Schwarz inequality
  for determinants, for a positive semidefinite form.

Notions from other files:

* `Matrix.gram ℂ x`: the matrix of the inner products `⟨x_i, x_k⟩`.
-/

open _root_.Module _root_.Submodule _root_.Real _root_.LinearMap _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.NormedField _root_.InnerProductSpace

open scoped _root_.ComplexOrder

namespace New

section FormGram

variable {I S : Type} [Fintype I] {G : Matrix I I ℂ}

/-- The matrix `formGram G v` of a positive semidefinite form is positive semidefinite. -/
lemma posSemidef_formGram [Fintype S] (hG : G.PosSemidef) (v : S → I → ℂ) :
    (formGram G v).PosSemidef := by
  have h_eq : formGram G v = (of v)ᵀᴴ * G * (of v)ᵀ := by
    rw [Matrix.mul_assoc]
    ext i k
    simp [formGram, mul_apply, dotProduct, mulVec]
  rw [h_eq]
  exact hG.conjTranspose_mul_mul_same _

/-- For a positive semidefinite form `G`, if each diagonal product `star (v i) ⬝ᵥ G *ᵥ v i` of a
family `v` of `n` vectors is at most `exp h`, then `‖det (formGram G v)‖ ≤ exp (n * h)`
(Hadamard's inequality). -/
lemma norm_det_formGram_le (hG : G.PosSemidef) {n : ℕ} {v : Fin n → I → ℂ} {h : ℝ}
    (hv : ∀ i : Fin n, (star (v i) ⬝ᵥ G *ᵥ v i).re ≤ exp h) :
    ‖(formGram G v).det‖ ≤ exp (n * h) := by
  calc ‖(formGram G v).det‖ ≤ ∏ i : Fin n, ‖formGram G v i i‖ :=
        hadamard_det_inequality (posSemidef_formGram hG v)
    _ ≤ ∏ _i : Fin n, exp h := by
        gcongr with i
        simpa [formGram, Complex.re_eq_norm.mpr (hG.dotProduct_mulVec_nonneg (v i))] using hv i
    _ = exp (n * h) := by rw [Fin.prod_const, exp_nat_mul]

end FormGram

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)

This file applies descent along a coset to `GL_n(k') ⋊ Gal(k'/k)` for an extension `k'/k` of finite
fields. Here functions on similarity classes of matrices (`New.Hall k`) are multiplied by parabolic
induction. It defines lifts of such functions from `k` to `k'` and proves that they are stable under
differences and products. It then shows that the eigenvalue sums `New.Hall.brauerLift k θ` have
virtual lifts.

## Main definitions and results

* `New.DescendsTo Φ X`: a function Φ on GL_n(k') ⋊ Gal(k'/k) (`New.GalSemidirect`) descends to X,
  that is, Φ(s) = X(s^{ord σ}) on the coset of each σ whose fixed field is the field of X.
* `New.Lift Z F F'`: in each rank, some `Z`-combination of characters of `GL_n(k') ⋊ Gal(k'/k)`
  descends to `F` over `k` and to `F'` over `k'`.
* `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`: lifts are stable under differences, under the
  product, and under pointwise multiplication by the inverse μ (`moebius`; `F.mulMoebius` is F·μ) of
  the constant function 1.
* `New.exists_torus_induced_descendsTo`: the character induced from (k' ⊗ L)ˣ ⋊ Gal(k'/k), for
  [L:k] = m, descends to C_θ·μ over k, where C_θ = `New.Hall.greenCuspidal` k θ.
* `New.exists_lift_brauerLift`: the eigenvalue sum `β_θ = New.Hall.brauerLift k θ` has a virtual
  lift. It is obtained from `New.exists_torus_induced_descendsTo` by recursion on the rank and
  `β_θ = −C_θ ∗ 𝟙`.

Notions from other files:
* `New.Hall.constOne`: The complex-valued function on classes of endomorphisms that takes the value
  1 on every class, in every dimension.
* `New.Hall.rankPart`: The function on similarity classes equal to F on classes of dimension n and
  zero on the others.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsRootChoice` (`Lib.LocalGL.Shintani.CosetRootChoice`): a conjugation-equivariant choice of
  `(ord σ)`-th roots over `σ`.
* `New.induceClassFn` (`Lib.LocalGL.Shintani.CosetRootChoice`): induction of class functions
  along `ρ` over `Γ`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

/-!
## Descent from GL_n(k') ⋊ Gal(k'/k) and lifts under products

`F.evalGL` is the restriction of a function `F` in `New.Hall k` to one `GL_n(k)`, and
`New.virtualChars Z G` is the `Z`-span of the characters of `G`. For levels `b : n → ι`,
`parabolic b` is the subgroup of block upper triangular matrices and `blockHom b i` takes the
diagonal block of level `i`.
-/

section CharacterLifts

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Hall _root_.SemidirectProduct _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-- The restriction `F.evalGL` of a function on similarity classes to `GL n k` is a class
function. -/
lemma isClassFunction_evalGL : IsClassFunction (F.evalGL (n := n)) := by
  intro g x
  -- Multiplication by `x` intertwines `g` with `x * g * x⁻¹`.
  have h_sim : simClassOf g.val.toLin' = simClassOf (x * g * x⁻¹).val.toLin' :=
    simClassOf_eq_of_equiv x.toLin.toLinearEquiv fun v ↦ by simp
  exact congrArg F h_sim.symm

/-! ### First properties and examples of lifts -/

/-! ### The inverse of the constant function, and characters of degree one -/

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.LabelCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det

Let k be a finite field, and let T be an injective multiplicative character of an algebraically
closed extension K of k. A label of degree r (`New.IsLabel`) is a monic squarefree polynomial c of
degree r with c(0) ≠ 0. The character Ξ_c = `New.labelChar` T c is the product in `New.Hall`
(parabolic induction) of Green's functions τ_P = `New.greenTau` T P over the irreducible factors P
of c. The file shows that the Ξ_c are orthonormal irreducible characters of GL_r(k). It then studies
the elements e_c = `New.labelIdem` n c of ℂ[GL_n(k)] formed from Ξ_c (0 if c is not a label of
degree |n|), and computes the twist of Ξ_c by χ∘det.

## Main definitions and results

* `New.rankPart_labelChar`, `New.rankInner_labelChar`: Ξ_c lives in dimension r, and the Ξ_c are
  orthonormal.
* `New.IsLabel.isIrreducibleChar_labelChar`: Ξ_c is an irreducible character of GL_r(k).
  `New.lift_labelChar_self` says in the form `New.Lift` that Ξ_c is a genuine character, an
  ℕ-combination of characters. It does not record irreducibility.
* `New.labelIdem_orthogonal`: the e_c are orthogonal idempotents.
* `New.hyperplaneSum_mul_labelIdem`: let l be a nonzero vector. Then e_c kills the sum of χ(det h)⁻¹
  h over the invertible h = 1 + u lᵀ, when the element of kˣ naming χ (`New.charName`) is not a root
  of c.
* `New.tupleIdem`, `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`: the tensor products
  ⊗_w e_{c_w} over a finite family of fields k_w are orthogonal central idempotents.
* `New.evalGL_labelChar_mul_det`: multiplying the character Ξ_c by `χ ∘ det` scales the roots of `c`
  by the unit x_χ of `k` that corresponds to `χ` under `T`.

Notions from other files:
* `New.charName`: For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters
  of k to k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`,
  `f 1 * New.classInner f (h (· * y)) = New.classInner f h * f y`.
* `New.IsFaithfulMulChar`: K is algebraically closed and the character T of Kˣ is injective.
* `New.thetaChar`: The character θ_x = T^a of K, where a is a chosen natural number with
  T(x) = exp(2πi/(Q−1))^a.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` for sources.
-/

namespace New

/-!
## Orthonormality and irreducibility of Green's characters

Most proofs go by induction on the irreducible factors of c. Orthonormality uses `New.Hall.skew`,
which is adjoint to multiplication by τ_P and is a derivation.
-/

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

section LabelIdempotents

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Submodule _root_.MonoidAlgebra _root_.GRHReadable.Representation _root_.Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

/-- Each polynomial c over k gives an element e_c of ℂ[G], where G = GL_n(k). If c is a label of
degree |n| (monic, squarefree, nonzero constant term), e_c = ∑_g (Ξ_c(1)/|G|)·conj Ξ_c(g)·g, with
Green's class function Ξ_c formed with a fixed faithful character. If c is not such a label,
e_c = 0. The family (e_c), indexed by all polynomials c, consists of idempotents, and those of
distinct polynomials have product zero. -/
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by
  classical
  refine OrthogonalIdempotents.iff_mul_eq.mpr fun c d ↦ ?_
  obtain h_not_labels | ⟨hc, hd⟩ := em' (IsLabel (Fintype.card n) c ∧ IsLabel (Fintype.card n) d)
  · -- If `c` or `d` is not a label of degree `|n|`, one factor is `0`.
    aesop (add simp labelIdem)
  ext x
  let Ξ (c : Polynomial k) : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  obtain ⟨hc_isChar, -, -⟩ := hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  -- The convolution identity of the irreducible character `Ξ d` (last clause of
  -- `IsIrreducibleChar`); the inner product of `Ξ d` and `Ξ c` on its right side is `1` or `0` by
  -- `rankInner_labelChar`.
  have h_conv : Ξ d 1 * ((∑ t, starRingEnd ℂ (Ξ d t) * Ξ c (t * x⁻¹)) / Fintype.card (GL n k)) =
      (if d = c then 1 else 0) * Ξ d x⁻¹ := by
    obtain ⟨-, -, h_conv⟩ := hd.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
    simpa only [Ξ, classInner_evalGL, rankInner_labelChar _ hd c hc, finMean,
      finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using h_conv (Ξ c) isClassFunction_evalGL
        x⁻¹
  -- The coefficient at `x` of the product is `Ξ c 1 / |GL n k|` times the left side of `h_conv`.
  suffices h_coeff : Ξ c 1 / Fintype.card (GL n k) * (Ξ d 1 / Fintype.card (GL n k)) *
      ∑ t, Ξ c (t * x⁻¹) * starRingEnd ℂ (Ξ d t) =
        if d = c then Ξ c 1 / Fintype.card (GL n k) * Ξ c x⁻¹ else 0 by
    simpa [hc, hd, apply_ite (coeff · x), eq_comm (a := c),
      ← hc_isChar.apply_inv, mul_mul_mul_comm _ _ (_ / _), ← mul_sum, labelIdem,
      coeff_mul_apply_right, Finsupp.sum_fintype] using h_coeff
  grind

/-- The coefficients of `e_c = New.labelIdem n c` form a class function on `GL_n(k)`: they are
constant on conjugacy classes. -/
lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by
  aesop (add simp [labelIdem, isClassFunction_evalGL])

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

/-- Let `c = (c_w)` be a tuple of polynomials over the finite fields `k w`, and let `tupleIdem n c`
be the tensor product of the label idempotents `e_{c_w}`, an element of the complex group algebra of
`∏_w GL_n(k w)`. This element is a central idempotent (`New.IsCentralProj`): it is idempotent and
its coefficients form a class function on `∏_w GL_n(k w)`. -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem fun w ↦ ⟨labelIdem_orthogonal.idem (c w), isClassFunction_labelIdem_coeff (c w)⟩

/-- For each tuple (c_w) of polynomials over the finite fields k_w, `tupleIdem` is the tensor
product ⊗_w e_{c_w} of the label idempotents of the group algebras of GL_n(k_w). It lies in the
group algebra of ∏_w GL_n(k_w). These elements are idempotents, and those of distinct tuples have
product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by
  refine ⟨fun c ↦ (isCentralProj_tupleIdem c).left, fun c d hcd ↦ ?_⟩
  -- Distinct tuples differ at some `w`, where the label idempotents are orthogonal.
  obtain ⟨w, hw⟩ : ∃ w : ι, c w ≠ d w := ne_iff.mp hcd
  exact piTensorElem_mul_eq_zero w (labelIdem_orthogonal.ortho hw)

/-- Let `tupleIdem n c` be the tensor product of the label idempotents `e_{c_w}` for a tuple
`c = (c_w)` of polynomials over the finite fields `k w`, an element of the complex group algebra of
`∏_w GL_n(k w)`. For any finite set `s` of such tuples, the sum of `tupleIdem n c` over `c ∈ s` is a
central idempotent of this algebra (`New.IsCentralProj`): it is idempotent and its coefficients form
a class function. -/
lemma isCentralProj_sum_tupleIdem {s : Finset ((w : ι) → Polynomial (k w))} :
    IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) :=
  -- A sum of class functions is a class function.
  ⟨tupleIdem_orthogonal.isIdempotentElem_sum, by simp [(isCentralProj_tupleIdem _).right]⟩

end LabelIdempotents

/-!
## Twisting by χ∘det and distinct conjugates of powers of a generator

* `New.scaleRootsEquiv`, `New.IsLabel.scaleRoots`: scaling the roots of a label by a unit `a` of `k`
  is multiplicative and preserves labels.
* `New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`: for `9 ∣ |k| - 1`, a power `ξ ^ l ^ a`, with `l`
  prime, of a primitive `(|k| ^ 3 ^ (e + 1) - 1)`-th root of unity has `3 ^ (e + 1)` distinct
  conjugates over `k`.
* `New.evalGL_labelChar_mul_det`: twisting `Ξ_c` by `χ ∘ det` scales the roots of `c` by the name of
  `χ`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.FieldsAndPlaces
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperHSubRealHAddMaxOfNat _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealFactorialOfHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instHasLogUpperSumRealHAddOfCastCard _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.k_pos _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.coe_galOfPlaceInt _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.coe_zetaInt _root_.GRHReadable.New.Parameters.frobElem _root_.GRHReadable.New.Parameters.jetScale_ne_zero _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.relDifferentGen_ne_zero _root_.GRHReadable.New.Parameters.vacuumScale_ne_zero _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity

Fix a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, and let
`E = K(ζ)` with `ζ` of order `q₁ = q₀ * towerDeg s`. The file counts the places, describes how they
act on `ζ`, shows that every root of unity of `E` is a power of `ζ`, and writes norms from `E` to
`K` as products over the embeddings `Φ v`. In the comments `c = ⌊log₃ s⌋ + 5`, so that
`towerDeg s = 3^c 2^s`, `φ` is Euler's totient function, and `P.Φ s` is the type of infinite places
of `E`.

## Main definitions and results

* `New.Parameters`: a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Then `d ≡ 7 mod 8`
  and `(p / d) = 1` for each prime `p ∣ q₁` (`New.Parameters.chiK_eq_one_of_dvd`).
* `New.Parameters.irreducible_cyclotomic`: the cyclotomic polynomial of order `q₁` is irreducible
  over `K`, so `Gal(E/K) = (ℤ/q₁)ˣ`. `E` embeds in `ℚ(ζ_{q₁ d})`, hence is abelian over `ℚ`.
* `New.Parameters.galOfPlace`, `New.Parameters.placeMulEquiv`: the infinite places of `E` form a
  group, identified with `Gal(E/K)` and `(ℤ/q₁)ˣ`. Composing a fixed embedding of `E` in `ℂ` over
  `K` with these automorphisms gives one embedding for each infinite place, the CM type of `E`.
* `New.Parameters.numInfPlaces_E`, `New.Parameters.card_placeClass_eq_one_eq_towerDeg`: there are
  `towerDeg s * φ(q₀)` places, `towerDeg s` of them of class `1` modulo `q₀`; this rests on
  `cyclotomic q₁ = (cyclotomic q₀)(X ^ towerDeg s)` (`New.Parameters.expand_towerDeg_cyclotomic`).
* `New.Parameters.exists_zeta_pow_eq`: every root of unity of `E` is a power of `ζ`.
* `New.Parameters.prod_phi_eq_norm`: the product of the images of `y` under the `K`-embeddings `Φ v`
  of `E` in `ℂ` is the norm of `y` from `E` to `K`.

The basic facts on the field `E` are proved in `Lib` or in
`New.Derivatives.Field.PrimeDecomposition`:
* the ring of integers: `New.Parameters.adjoin_betaKInE_zetaInt_eq_top`, in the latter file;
* the different of `E` over its real subfield and the places fixed by conjugation:
  `New.differentIdeal_eq_top_of_add_star_eq_one`, `New.two_notMem_of_star_eq` and
  `New.exists_sq_eq_q_of_star_eq` in `Lib`, `New.Parameters.natCast_eq_neg_one_of_star_eq` in the
  latter file.

Notions from other files:
* `New.chiK d` is the Legendre symbol `(· / d)`, the character of `ℚ(√-d)` for `d ≡ 3 mod 4`.
* `New.CMType E` is a choice, for each infinite place of the CM field `E`, of an embedding in `ℂ`
  that induces it; `Φ v` is the embedding chosen at `v`.
-/

noncomputable section

/-!
## The parameters q₀, d, the field E and its group Φ of infinite places

* `New.Parameters.q₂` and `New.Parameters.bigOmega`: the number `(q₀ d) ^ (s + 6)`, and a real
  constant built from `L'/L(1, χ_K)` and the root discriminant of `E`.
-/

/-!
## The order of Φ, classes of places and the action on roots of unity

`New.Parameters.placeClass` is the class of a place modulo a divisor of `q₁`, and
`New.Parameters.placeOfInt` is the place named by an integer prime to `q₁` (the identity for other
integers).

* `New.Parameters.galOfPlace_zeta`, `New.Parameters.galOfPlace_placeOfInt_zeta`: a place acts on `ζ`
  by raising it to the power that names it.
-/

section InfinitePlaces

open _root_.IsCyclotomicExtension _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Complex _root_.Fintype _root_.ZMod _root_.NeZero

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

/-- Given that `P.q₀` divides `P.q₁ s` (`h_dvd`), exactly `towerDeg s = P.q₁ s / P.q₀` elements `v`
of `P.Φ s`, the infinite places of `P.E s`, have class `1` modulo `P.q₀`
(`New.Parameters.placeClass`). -/
lemma card_placeClass_eq_one_eq_towerDeg (h_dvd : P.q₀ ∣ P.q₁ s) :
    #{v : P.Φ s | P.placeClass h_dvd v = 1} = towerDeg s := by
  -- The homomorphism `P.placeClass h_dvd` is onto `(ZMod q₀)ˣ`, so its kernel has index `φ(q₀)` in
  -- the group of the `towerDeg s * φ(q₀)` infinite places.
  have h_index : (P.placeClass h_dvd).ker.index = P.q₀.totient := by
    simp [placeClass, Subgroup.index_ker, unitsMap_surjective]
  simpa [h_index, numInfPlaces_E, ne, Fintype.card_subtype] using
    (P.placeClass h_dvd).ker.card_mul_index

/-! ### The action on the root of unity, and places named by integers -/

end New.Parameters

end InfinitePlaces

/-! ## Roots of unity of E and norms to K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Zeros.PrimeError
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A weighted prime-counting error term and its poles at zeros of L-functions

Let `d` be a prime and `χ_K = (·/d)` the Legendre symbol. We study the remainder `R_q` of a weighted
sum over the prime powers `n ≡ 1` modulo `q` with `χ_K(n) ≠ 1`. Its Laplace transform sees the zeros
of the Dirichlet `L`-functions modulo `q` and of their twists by `χ_K`.

* `New.lambdaKResidueClass`: the weight `λ(n) = Λ(n) (1 - χ_K(n))` on `n ≡ 1` modulo `q`; it is
  nonnegative.
* `New.logDerivMean`: the mean `G_q` over the characters `ψ` modulo `q` of the differences of the
  logarithmic derivatives of `New.entireL (New.quadTwist ψ d)` and `New.entireL ψ`, less `1 / φ(q)`.
* `New.primeRemainder`: `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - re G_q(1)`.
* `New.LSeries_lambdaKResidueClass_eq_add_logDerivMean`: for odd `d` prime to `q`, the Dirichlet
  series of `λ` is `s / (φ(q) (s - 1)) + G_q(s)` in `re s > 1`.
* `New.isPolar_primeRemainder`: for `d ≡ 7` modulo `8` prime to `q`, the transform of
  `v ↦ R_q(e ^ v)` has at most simple poles in `re s > 0`, none at `1`, and at `s ≠ 1` with the
  residue `(n(s) - n'(s)) / (φ(q) s (1 - s))`, where `n(s)` and `n'(s)` are the sums of the orders
  at `s` of these `L`-functions and of their twists.

Here `New.entireL ψ` is `L(s, ψ)`, times `s - 1` if `ψ` is principal, `New.quadTwist ψ d` is the
character `ψ χ_K`, and `New.chowlaSelbergConst d` is, for odd `d`, `γ - re L'/L(1, χ_K)`, with `γ`
Euler's constant.

## Relation to the literature

The transform of a weighted prime sum in a residue class is computed by orthogonality of characters
and partial summation. Source: Davenport, Multiplicative Number Theory.
-/

noncomputable section

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Real _root_.Topology _root_.ArithmeticFunction.vonMangoldt

namespace New

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-! ### The weights, their partial sums and the error term -/

/-- For a prime `d`, the Legendre symbol `chiK d n = (n/d)` takes the values `0`, `1` and `-1`, so
`0 ≤ 1 - (n/d) ≤ 2`. -/
lemma one_sub_chiK_mem_Icc (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [chiK_eq_legendreSym, h_val]

lemma lambdaKResidueClass_nonneg (n : ℕ) : 0 ≤ lambdaKResidueClass d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (one_sub_chiK_mem_Icc d n).1

variable {d q} in
/-- For a prime `d` and any `q : ℕ`, the weight `lambdaKResidueClass d q n`, which is
`Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, is at most `2 Λ(n)`, where
`Λ = vonMangoldt`. -/
lemma lambdaKResidueClass_le_two_mul_vonMangoldt (n : ℕ) :
    lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := one_sub_chiK_mem_Icc d n
  rw [lambdaKResidueClass, mul_comm 2]
  exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg

/-- A bound of Mertens's type: `∑_{n ≤ N} Λ(n) / n ≤ 2 log N`. -/
lemma sum_vonMangoldt_div_le (N : ℕ) : ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  -- Use `N / n ≤ 2 ⌊N / n⌋` for `n ≤ N` and `∑ Λ(n) ⌊N / n⌋ = log N! ≤ N log N`.
  obtain rfl | hN := N.eq_zero_or_pos
  · simp [Finset.Ioc_self]
  have h_floor (n : ℕ) (hn : n ∈ Ioc 0 N) : (N : ℝ) / n ≤ 2 * (N / n : ℕ) := by
    obtain ⟨hn_pos, hn_le⟩ := mem_Ioc.1 hn
    have h_one : (1 : ℝ) ≤ (N / n : ℕ) := mod_cast Nat.div_pos hn_le hn_pos
    have h_lt : (N : ℝ) / n < (N / n : ℕ) + 1 := by
      simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hN)
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * (N / n : ℕ)) := by
        simp only [mul_sum, mul_div_left_comm (N : ℝ)]
        exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (h_floor n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, Real.log n := by
        simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, ← sum_Ioc_mul_zeta_eq_sum,
          vonMangoldt_mul_zeta, log_apply]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 N, Real.log N := by gcongr with n hn <;> simp_all [mem_Ioc]
    _ = N * (2 * Real.log N) := by simp [mul_left_comm]

variable [NeZero q]

variable {d q}

/-- In the remainder `primeRemainder d q z = ∑_{1 ≤ n ≤ z} λ(n) (1/n - 1/z) - log z / φ(q) - re
G_q(1)` with `z > 0`, the sum equals `∑_{1 ≤ n ≤ A} λ(n) (1/n - 1/z)⁺` for any integer `A ≥ ⌊z⌋`. -/
lemma primeRemainder_eq_sum_posPart {A : ℕ} {z : ℝ} (hz_pos : 0 < z) (hz_le : ⌊z⌋₊ ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (1 / n - 1 / z)⁺ - z.log / φ q -
      re (logDerivMean d q 1) := by
  simp only [primeRemainder, lambdaKSum, sum_div, ← sum_sub_distrib, sub_left_inj]
  -- The positive part of `1 / n - 1 / z` vanishes for `z < n` and is the number itself for `n ≤ z`.
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right hz_le) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · have hz_lt : z < n := Nat.lt_of_floor_lt (by grind)
    rw [posPart_of_nonpos (sub_nonpos.2 (by gcongr)), mul_zero]
  · have hn_le : (n : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).1 (mem_Icc.1 hn).2
    have hn_pos : 0 < n := (mem_Icc.1 hn).1
    rw [posPart_of_nonneg (sub_nonneg.2 (by gcongr))]
    field

/-- In the remainder `primeRemainder d q z = ∑_{1 ≤ n ≤ z} λ(n) (1/n - 1/z) - log z / φ(q) - re
G_q(1)` with `z > 0`, the sum equals `A⁻¹ ∑_{1 ≤ n ≤ A} λ(n) (A/n - A/z)⁺` for any integer
`A ≥ z`. -/
lemma primeRemainder_eq_sum (A : ℕ) {z : ℝ} (hz_pos : 0 < z) (hz_le : z ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (A / n - A / z)⁺ / A - z.log / φ q -
      re (logDerivMean d q 1) := by
  have hA : (0 : ℝ) < A := hz_pos.trans_le hz_le
  have h_scale (n : ℕ) : (A / n - A / z : ℝ)⁺ = A * (1 / n - 1 / z)⁺ := by
    simp [posPart_def, mul_max_of_nonneg, hA.le, mul_sub, div_eq_mul_inv]
  simp [primeRemainder_eq_sum_posPart hz_pos (Nat.floor_le_of_le hz_le), h_scale, mul_div_assoc,
    hA.ne']

/-! ### The Dirichlet series and the Laplace transform -/

/-! ### The poles of the Laplace transform -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Sizes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- For the exponent `s = D.towerExp` of admissible data, the real number
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E` is at most `1`. Here `γ` is Euler's
constant, `χ_K` the quadratic character of `K = ℚ(√-d)` and `rd_E` the root discriminant of the
field `E = P.E s`, a cyclotomic extension of `K`. -/
lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  -- Instance search knows the upper bound `|Ω| ≤ exp 0`.
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

/-- For admissible data `D` over the parameters `P`, `20 log b ≤ log (M / Ω) ≤ 23 log b`. -/
lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) bigOmega_pos D.bigOmega_le_one)
  -- By sizes: `M ≤ b²²` and `1 / Ω ≤ x¹³`.
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LabelsAndIndexTypes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good labels, index types of hermitian spaces, the group 𝖦 and idempotent e₀

This file introduces primitive polynomials and good tuples of labels at one prime. Then, for
admissible data D, it introduces the index types and signs for the bases of the hermitian spaces
X_j, Y_j and W_j.

## Main definitions and results

* `New.IsPrimitivePolynomial`: irreducible labels with a root of order |k|^r − 1. They are stable
  under scaling the roots by an M-th root of unity if M² ∣ |k| − 1
  (`New.IsPrimitivePolynomial.scaleRoots`). The product of their roots has order |k| − 1
  (`New.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq`).
* `New.goodTuples`: tuples of labels, each without roots among the M-th roots of unity of its base
  field, of which at least one is primitive.
* `New.Data.X`, `New.Data.RowIndex`, `New.Data.Y`: the basis indices of X_j (rank `New.Data.n`), of
  Y_0 (rank r, `New.Data.card_rowIndex`) and of Y_j (`New.Data.RowIndex` and j blocks of size
  `New.Data.t`).
* `New.Data.chosenGL`, `New.Data.e₀`: the product of the groups GL_r over the residue fields at the
  chosen places above p₀, p₁, and the good idempotent in its group algebra. The idempotent is the
  sum of the idempotents `New.tupleIdem` over `New.Data.goodTupleFamilies`.
* `New.Data.isCentralProj_e₀`: `e₀` is a central idempotent.
* `New.Data.hyperplaneSum_mul_e₀`: `e₀` kills pure tensors with a factor `New.hyperplaneSum χ l`,
  `l ≠ 0`, `χ ^ q₂ = 1`.

Notions from other files:
* `New.Data`: the data D, with m lifts, block size t and ranks k, n_j = k + j (t + 1) and
  r = k + m − 1; s is its parameter `D.towerExp`, and q₂ = q₂(s) the integer `New.Parameters.q₂`.
* `New.Data.ChosenPlace`: the chosen places above the level prime p_i (i = 0, 1), the finite places
  of E that divide both p_i and the conjugate `D.piM` of an integer of K of norm p₀p₁.
* `New.IsLabel`: a label of degree r is a monic squarefree polynomial c of degree r with c(0) ≠ 0.
* `New.tupleIdem`: the tensor product of the label idempotents e_c of a tuple of polynomials.
* `New.piTensorElem`: the pure tensor ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i].
-/

noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

/-!
## Basis indices and signs of the hermitian spaces, the group 𝖦 and the idempotent e₀
For admissible data D, the spaces X_j, Y_j and W_j (`New.Data.spaceY`, `New.Data.spaceW`; W_j has
rank r) are hermitian spaces whose bases are indexed by the types defined here.
-/

/-! ## Centrality of e₀ and hyperplane sums -/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset

variable {P : Parameters} (D : Data P)

open scoped _root_.Classical in
/-- The element `D.e₀` of the group algebra ℂ[𝖦], the sum of the idempotents `New.tupleIdem` over
the families in `D.goodTupleFamilies`, is a central idempotent (self-adjoint by
`New.IsCentralProj.self_adjoint`). -/
lemma isCentralProj_e₀ : IsCentralProj D.e₀ := isCentralProj_sum_tupleIdem

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.RowChain
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Units

/-- An index has block number 0 if and only if it lies in the image of the first block R. -/
lemma New.blockNumber_eq_zero_iff {R T : Type} (j : ℕ) :
    ∀ i : BlockIndex R T j, blockNumber j i = 0 ↔ i ∈ Set.range (BlockIndex.firstBlock j) := by
  induction j with
  | zero => tauto
  | succ j ih =>
    -- `BlockIndex.firstBlock (j + 1)` is `Sum.inl` after `BlockIndex.firstBlock j`.
    change ∀ i : BlockIndex R T (j + 1),
      blockNumber (j + 1) i = 0 ↔ ∃ r : R, Sum.inl (BlockIndex.firstBlock j r) = i
    simpa!

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- For a tame character ϑ with modulus Q, the chain ι_μ = `lowerChain ϑ` of the m lifts with
characters μ_j⁰ϑ^j commutes with the group 𝖦 = `D.chosenGL`: for s in 𝖦 and a form y of principal
level on Y₀, ι_μ(s·y) is the right translate of ι_μ(y) by `firstBlockLift ϑ s`, an element of K₀ on
Y_m that reduces to diag(s, 1) at the chosen places and to 1 at Q. -/
lemma lowerChain_principalRep (ϑ : D.TameChar) (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ (D.principalRep (D.spaceY 0) s y) =
      algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ s) (lowerChain ϑ y) := by
  -- Apply `algFormRep_lowerChain` to `g = diag (s, 1)`, whose diagonal blocks after the first are
  -- `1`.
  let g : LevelReductionsY ϑ D.m :=
    firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s
  have h_row (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) (a b : D.Y D.m)
      (ha : blockNumber D.m a ≠ 0) : g x a b = if a = b then 1 else 0 := by
    cases x with
    | inl x => exact extendGL_apply_of_notMem_range _ (s x) (by rwa [← blockNumber_eq_zero_iff]) b
    | inr x => rfl
  have h_first (x : (D.levelPlaces ϑ).ChosenIndex) :
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val :=
    submatrix_extendGL _ (s x)
  have h_tri (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
      (g x).val.BlockTriangular (blockNumber D.m) := by
    -- An entry below the diagonal blocks lies off the diagonal, in a row outside block 0.
    intro a b hab
    rw [h_row x a b (Fin.ne_zero_of_lt hab), ite_eq_right fun h_eq : a = b ↦ hab.ne (by rw [h_eq])]
  have h_block (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex)
      (l : Fin D.m) : (g x).val.toSquareBlock (blockNumber D.m) l.succ = 1 := by
    simp +contextual [← ext_iff, one_apply, toSquareBlock_def, h_row]
  -- So all the character values in the law of the chain are 1.
  have h_scalar : ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      ∏ l : Fin D.m, chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
        ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det = 1 := by
    simp [h_block]
  refine Eq.symm ((algFormRep_lowerChain ϑ s y (firstBlockLift ϑ s) g (reduceFamily_liftResidue g)
    h_tri h_first).trans ?_)
  rw [h_scalar, one_smul]

end New.Data

end RowChain

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.TwistedLattice
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Real _root_.Submodule _root_.InnerProductSpace _root_.ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- Let `ι` consist of the prime `l = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_l`. If `x`
divides `l ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ l ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

/-- Let `ι` consist of a prime `l` and an isomorphism `ℂ ≃ ℚ̄_l`, and let `𝒪_ι = ι.integers` be the
ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y` into `M` with loss `a` and `u'`
carries `y'` into `M` with loss `a'`, then the block diagonal matrix with blocks `u` and `u'`
carries the union of the two families into `M` with loss `a + a'`. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {u' : Matrix S' S' ι.integers}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.prime.prop.pos), MulMemClass.coe_mul,
      map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

end PrimePadicIso

namespace TwistedLattice

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨e, he_nonneg, he_sum, hu⟩ := hy
  exact ⟨e, he_nonneg, fun U hU ↦ (he_sum U hU).trans hδ, hu⟩

/-- Let `L` be a twisted lattice on `V`. The index does not depend on the numbering of the family:
if `y ∘ f` has index at most `δ` for a bijection `f`, then so has `y`. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Let `L` be a twisted lattice on `V`, and let `e l ≥ 0` with `∑ e l log l ≤ δ` over every finite
set of primes. Suppose that for every prime `l` and every `ι ∣ l` (so `l = ι.prime`) the family `y`
lies in an `𝒪_ι`-module `M` all of whose finite families are taken into the vectors integral at `ι`
by matrices with determinant dividing `l ^ j` (`New.ColengthDvd`), where `j ≤ e l`. Then `y` has
index at most `δ` (`IndexLe`): for some `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` and each `ι ∣ l`, a matrix
`u` over `𝒪_ι` with `‖ι (det u)‖ ≥ l ^ (-δ_l)` takes `y` into the vectors integral at `ι`. -/
lemma indexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ} {e : ℕ → ℝ}
    (he_nonneg : ∀ l : ℕ, 0 ≤ e l)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e ι.prime ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨j, M, hj, hy, h_colength⟩ := h_local ι
  obtain ⟨u, hu_dvd, hu_mem⟩ := h_colength n y hy
  set l : ℕ := (ι.prime : ℕ)
  refine ⟨u, ?_, hu_mem⟩
  calc (l : ℝ) ^ (-e l) ≤ (l : ℝ) ^ (-(j : ℝ)) :=
        rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)
    _ = ((l : ℝ) ^ j)⁻¹ := by rw [rpow_neg l.cast_nonneg, rpow_natCast]
    _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu_dvd

/-- Let `L` be a twisted lattice on `V`. If two families have index at most `δ` and `δ'`, then their
union `Sum.elim y y'` has index at most `δ + δ'`. -/
lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  -- Add the numbers `δ_l` and put the two matrices in diagonal blocks.
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  obtain ⟨e', he'_nonneg, he'_sum, h_carries'⟩ := hy'
  refine ⟨e + e', fun l ↦ add_nonneg (he_nonneg l) (he'_nonneg l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simpa [add_mul, sum_add_distrib] using add_le_add (he_sum U hU) (he'_sum U hU)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries' ι
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- Let `t` be a finite set of indices, and suppose that for each `s ∈ t` every finite family in the
set `A s ⊆ V` has index at most `δ`. Then a finite family `y` with all its members in the union of
these sets has index at most `#t δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨0, fun _ ↦ le_rfl, by simp, fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    -- Split the family into the members of `A s` and the rest.
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

end Index

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

variable {L}

/-- Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1` for the trivial twist. For an
automorphism `σ` of `ℂ`, apply `σ` to the coordinates of `Θ₁ v` and pair the results by the rational
Gram matrix: `L.normSqAt v σ = ‖Θ₁ v‖_σ²` is the product of such a vector with itself, and a family
has covolume at most `c` (`CovolumeLe`) if for every `σ` the determinant of these products of its
members has absolute value at most `exp c`. If `‖Θ₁ z_i‖_σ² ≤ exp h` for all `i` and `σ`, then
`z_1, …, z_n` has covolume at most `n h`. This is Hadamard's inequality. -/
lemma covolumeLe_of_normSqAt_le {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe z (n * h) :=
  fun σ ↦ norm_det_formGram_le L.posDef_gramMatrix.posSemidef fun i ↦ hz i σ

end Covolume

end TwistedLattice

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.IntegralTargetForms
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The target forms as a twisted lattice

The target forms `D.targetForms` have no evident integral structure, so a target form is called
integral if its lifts are. The maps `Θ_ϑ`, with the inner products, conjugates and integrality of
algebraic forms, make the target a twisted lattice (`New.Data.targetLattice`). Its twists are the
`m`-fold twists `ϑ`, and `ϑ` is allowed at `l` if the norm of its modulus is prime to `l`. The file
identifies the integral vectors, the conjugate norms and the volumes of this lattice.

Notions from other files:
* `New.TwistedLattice`: maps `Θ_ϑ` from a space to inner product spaces with integral structures.
* `New.Data.targetForms`: the target forms, the good forms on the space `Y_0`.
* `New.Data.TameChar`: an automorphic character `ϑ` of `U(1)` of weight `0` whose tame part is
  supported on a finite set `Q` of places, its modulus.
* `New.Data.MFoldTwist`: a twist `ϑ` whose tame part `ψ` has `ψ_w^n ≠ 1` for `w ∈ Q`, `1 ≤ n ≤ m`.
* `New.Data.Θ`: the chain of `m` lifts with twist `ϑ`, from the target forms to forms on `Y_m`.
* `New.Data.lastResidueLevel`: the group of reductions that cuts out the level of the forms on
  `Y_m`.
* `New.LevelPlaces.LevelForm.integralForms`: the forms integral at an embedding `ℂ → ℂ_l`.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.New.LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- Let `y` be a target form: an automorphic form on the unitary group of the space `Y_0`, of
principal level at the chosen places, in the image of the idempotent `D.e₀`. Let `ι : ℂ ≃ ℚ̄_l`,
where `l = ι.prime`, and let `ι.place` be the embedding `ℂ → ℂ_l` that it gives. Then `y` is an
integral vector of the twisted lattice at `ι` if and only if `Θ_ϑ y` is integral at `ι.place` for
every `ϑ` with `ϑ.normQ` prime to `l`. -/
lemma mem_integralVectors_targetLattice {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ → D.Θ ϑ y ∈ integralForms ι.place :=
  TwistedLattice.mem_integralVectors

/-- Let `y` be a target form, `σ ∈ Aut ℂ`, and `φ = Θ₁ y` the lift of `y` to an algebraic form on
`Y_m` for the trivial twist, of level `K`. The coordinates of `y` in the twisted lattice are those
of the values `φ(g_c)` in the standard basis of the Weyl module, where `g_c` runs over
representatives of the classes `c ∈ Γ\G_f/K`. The left side is the sum over `c` of the squared norms
of the vectors `σ(φ(g_c))` for the Gram matrix of the Weyl module. The right side `‖φ‖²_σ` is the
same sum with the term at `c` divided by `#(Γ ∩ g_c K g_c⁻¹)`. They agree since these stabilisers
are trivial. -/
lemma normSqAt_targetLattice (y : D.targetForms) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ :=
  (normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 y)).symm

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.ShortColumns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Prime-by-prime divisibility measures; short forms span the ramified source forms

This file defines numbers that measure, prime by prime, how divisible the chain of theta lifts on
source forms must be, and shows that short algebraic forms span. `New.AlgForm` is the space of
algebraic forms of weight (κ, e) on the definite unitary group of `New.stdSpace`, with right
translation `New.algFormRep`. The source forms `New.Data.SourceForm` form its subspace fixed by
`New.Data.levelX` 0. `New.Data.piNPlaces` is the set of the f primes dividing π, where ππ̄ = N and f
is the number of infinite places of E. Short forms span at a free level.

## Main definitions and results

* `New.Data.localPrimeSum`: the exponent asked at p for a height y at an infinite place σ.
* `New.Data.localPrimeSumTotal`, `New.Data.gain`: the sum of these exponents over all infinite
  places, and the total exponent asked of the m lifts.
* `New.IsShort`: the values of a form are p-adically integral, and their conjugates under Aut(ℂ)
  have squared norm at most B.
* `New.span_isShort_eq_top`: at a free level K ≤ `New.stdLevel` the short forms span, for an
  explicit B.
* `New.Data.scalingGenerator`: for w ∣ π a scaling z_w at w (`New.Data.IsScalingAt`) of order N − 1
  modulo w.
* `New.Data.ramifiedSourceForms`: the source forms whose translates by the powers of each z_w have
  mean 0; `New.Data.ramifiedSourceForms_eq_range`: they are the image of ∏_{w∣π} (1 − z_w).
* `New.Data.span_isShort_ramifiedSourceForms_eq_top`: the short ramified source forms span the
  ramified source forms.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.weylGauge`: The gauge of ξ at g: the largest p-adic absolute value of a coordinate of
  g⁻¹·ι(ξ), with g⁻¹ acting in weight (κ, e).
* `New.weylNormSq`: The squared norm ξ* G ξ for the integer Gram matrix G = `New.weylGram`.
* `New.Data.chosenLevel`: The principal congruence subgroup of level `New.Data.piM`, whose prime
  divisors are the chosen places.

## Role in the proof

The exponents are used in `New.UpperBound.Divisibility.LocalDivisibility`, the short forms in
`New.Reduction.ShortAndEnough` and `New.Determinant.AuxiliaryForms.SpanningForms`.
-/

noncomputable section

/-!
## Prime-by-prime measures of the divisibility asked of the lifted map

The infinite places of E form the group (ℤ/q₁)^×, where q₁ = `New.Data.q₁` is a multiple of q₀. The
a-places (`New.Data.aPlaces`) are the places whose class is 1 modulo q₀; the b-places
(`New.Data.bPlaces`) are a set of places of class −1 modulo q₀, part of the data. The numbers m (of
lifts), k, x, x₁, b and the long order a = xb (`New.Data.a`) are those of `New.Data`.

* `New.Data.IsSmallNonsplit`, `New.Data.IsPlusMinusOneModLifts`, `New.Data.IsExceptional`: the
  classes of primes in the local proof; `New.Data.ceilLogLifts`: the base-p logarithm of m, rounded
  up.
-/

/-!
## Short forms and the ramified source forms

* `New.Data.finrank_ker_ramifyingOp_le`: the kernel of ∏_{w∈s} (1 − z_w) has dimension at most
  #s/(N − 1) times the dimension of the source forms.
* `New.Data.isShort_ramifyingOp`: ∏_{w∈s} (1 − z_w) keeps integrality and at most multiplies the
  squared-norm bound by 4^#s.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Submodule _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.Matrix.Norms.L2Operator _root_.MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-! ### Short forms -/

/-- Let `π` be a complex representation of a commutative group and `z w` a finite family of
elements with `π (z w) ^ r = 1`, where `r ≠ 0`. The vectors whose translates by `z w ^ i`,
`0 ≤ i < r`, have sum `0` for each `w` are the image of the product of the operators `1 - z w`. -/
lemma iInf_ker_sum_pow_eq_range {G V ι : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (π : Representation ℂ G V) (z : ι → G) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (hz : ∀ w : ι, π (z w) ^ r = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) =
      (π.asAlgebraHom (∏ w : ι, (1 - .of ℂ G (z w)))).range := by
  classical
  -- Compute in the commutative group algebra, with `σ w = ∑ i < r, z w ^ i`.
  let ρ : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ V := π.asAlgebraHom
  let y (w : ι) : MonoidAlgebra ℂ G := .of ℂ G (z w)
  let σ (w : ι) : MonoidAlgebra ℂ G := ∑ i ∈ range r, y w ^ i
  have h_mem (φ : V) :
      φ ∈ ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) ↔ ∀ w, ρ (σ w) φ = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ρ, σ, y, map_sum, map_pow,
      Representation.asAlgebraHom_of]
  change _ = (ρ (∏ w, (1 - y w))).range
  refine le_antisymm (fun φ hφ ↦ ?_) ?_
  · -- On a vector killed by `σ w` the element `r - σ w` is the scalar `r`; `1 - z w` divides it.
    have h_scalar (s : Finset ι) : ρ (∏ w ∈ s, (↑r - σ w)) φ = (r : ℂ) ^ #s • φ := by
      induction s using cons_induction with
      | empty => simp
      | cons w s hw ih =>
        have h_factor : ρ (↑r - σ w) φ = (r : ℂ) • φ := by
          simp [(h_mem φ).1 hφ w, Nat.cast_smul_eq_nsmul]
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, h_factor, card_cons,
          pow_succ, mul_smul]
    have h_dvd (w : ι) : 1 - y w ∣ ↑r - σ w := by
      have h_sum : ↑r - σ w = ∑ i ∈ range r, (1 - y w ^ i) := by simp [σ]
      rw [h_sum]
      exact dvd_sum fun i _ ↦ one_sub_dvd_one_sub_pow (y w) i
    obtain ⟨q, hq⟩ : ∏ w, (1 - y w) ∣ ∏ w, (↑r - σ w) :=
      prod_dvd_prod_of_dvd _ _ fun w _ ↦ h_dvd w
    rw [← smul_mem_iff _ (pow_ne_zero _ hr), ← h_scalar univ, hq, map_mul]
    exact ⟨ρ q φ, (Module.End.mul_apply _ _ φ).symm⟩
  · -- `σ w * (1 - z w) = 1 - z w ^ r` acts as `0`.
    rintro _ ⟨ψ, rfl⟩
    refine (h_mem _).2 fun w ↦ ?_
    have h_zero : ρ (σ w * (1 - y w)) = 0 := by
      rw [geom_sum_mul_neg, map_sub, map_one, map_pow, Representation.asAlgebraHom_of, hz,
        sub_self]
    rw [← Module.End.mul_apply, ← map_mul, prod_eq_mul_prod_compl w, ← mul_assoc, map_mul, h_zero,
      zero_mul, LinearMap.zero_apply]

/-- For levels `K' ≤ K` such that `classAut stdRatPoints K g` and `classAut stdRatPoints K' g` are
trivial for every `g`, the dimension of `levelSpace (algFormRep κ e) K'` is `[K : K']` times the
dimension of `levelSpace (algFormRep κ e) K`. -/
lemma relIndex_mul_finrank_levelSpace {K K' : Subgroup (Gf E n)} [IsLevel K] [IsLevel K']
    (h_le : K' ≤ K) (K_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (K'_free : ∀ g : Gf E n, classAut stdRatPoints K' g = ⊥) :
    (K'.relIndex K : ℝ) * Module.finrank ℂ (levelSpace (algFormRep κ e) K) =
      Module.finrank ℂ (levelSpace (algFormRep κ e) K') := by
  -- At a free level the dimension is the number of classes times the dimension of the weight,
  -- and the number of classes is multiplied by the index (`classSum_one_of_le`).
  simp only [finrank_levelSpace_smoothFormRep K_free, finrank_levelSpace_smoothFormRep K'_free,
    Nat.cast_mul, mul_assoc, card_classes_eq_classSum K_free, card_classes_eq_classSum K'_free,
    classSum_one_of_le h_le]

namespace Data

open _root_.GRHReadable.Representation _root_.Representation _root_.Module _root_.Matrix.Module _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup

/-! ### The levels and the scaling generators at the primes dividing `D.piN` -/

/-! ### Ramified source forms -/

lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 :=
  D.algFormCentralRep_scalingGenerator_pow w

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForms_eq_range {P : Parameters} (D : Data P) :
    D.ramifiedSourceForms = (D.ramifyingOp univ).range :=
  iInf_ker_sum_pow_eq_range D.centralRep D.scalingGenerator D.cast_N_sub_one_ne_zero
    D.centralRep_scalingGenerator_pow_eq_one

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  -- Some power `z_w ^ i` with `0 < i ≤ index` lies in `levelX 0`, and then `N - 1 ∣ i`.
  obtain ⟨i, hi_pos, hi_le, hi_mem, -⟩ := exists_pow_mem_of_relIndex_ne_zero
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen) h_mem
  exact (Nat.le_of_dvd hi_pos
    ((D.scalarFin_scalingGenerator_pow_mem_levelX_iff w i).1 hi_mem)).trans hi_le

/-- For admissible data `D`, a source form `φ` fixed by the norm-one finite idele `z` under
`D.centralRep` is fixed by right translation by the group generated by `D.levelX 0` and the scalar
matrix `scalarFin (D.X 0) z`. -/
lemma coe_mem_levelSpace_sup_zpowers {P : Parameters} (D : Data P) {z : unitary (𝔸f D.E)}
    {φ : D.SourceForm} (hφ : D.centralRep z φ = φ) :
    φ.val ∈ levelSpace (algFormRep D.columnCount (D.lastEntry 0))
      (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) z)) := by
  let F : Gf D.E (D.X 0) → WeylIndex (D.X 0) D.columnCount → ℂ := φ.val
  have h_level : D.levelX 0 ≤ rightStabilizer F := fun k hk g ↦ by
    simpa using levelSpace_smoothFormRep_apply φ.property 1 g ⟨k, hk⟩
  have h_fixed : algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val = φ.val := by
    rw [← coe_centralRep_apply, hφ]
  have h_scalar : scalarFin (D.X 0) z ∈ rightStabilizer F := fun g ↦ by
    have h_apply :
        (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val).val g = F g := by
      rw [h_fixed]
    simpa using h_apply
  refine mem_levelSpace.2 fun k ↦ ?_
  ext g a
  have h_eq : F (g * k) = F g := sup_le h_level (zpowers_le.2 h_scalar) k.property g
  simpa using congrFun h_eq a

/-- For admissible data `D`, let `w` be a prime of `E` dividing `π = D.piN`, where `π π̄ = N` is the
prime `D.N`. The chosen scaling `z_w = D.scalingGenerator w` acts on the space `D.SourceForm` of
source forms through `D.centralRep`, by right translation by its scalar matrix. The source forms
fixed by `z_w` form a subspace of dimension at most `1 / (N - 1)` times the dimension of all source
forms. -/
lemma finrank_ker_one_sub_scalingGenerator_le {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  classical
  -- The kernel is fixed by the level `K` generated by `levelX 0` and the scalar matrix of
  -- `z_w = D.scalingGenerator w`. Both levels are free, so the dimensions differ by the factor
  -- `[K : levelX 0]`, which is at least `N - 1`.
  let K : Subgroup (Gf D.E (D.X 0)) :=
    D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))
  have hK : K ≤ D.chosenLevel :=
    sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))
  have K_level : IsLevel K :=
    ⟨hK.trans levelOf_le_stdLevel, isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩
  have index_ge : D.N - 1 ≤ (D.levelX 0).relIndex K :=
    D.N_sub_one_le_relIndex_levelX w (zpowers_le.1 le_sup_right)
  have h_ker : finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) := by
    rw [← finrank_map_subtype_eq]
    refine finrank_mono (map_le_iff_le_comap.2 fun φ hφ ↦ ?_)
    have h_fixed : D.centralRep (D.scalingGenerator w) φ = φ :=
      (sub_eq_zero.1 (LinearMap.mem_ker.1 hφ)).symm
    exact D.coe_mem_levelSpace_sup_zpowers h_fixed
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have K_free : ∀ g : Gf D.E (D.X 0), classAut stdRatPoints K g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel hK h_rank
  have h_dim : ((D.levelX 0).relIndex K : ℝ) *
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) =
        finrank ℂ D.SourceForm :=
    relIndex_mul_finrank_levelSpace le_sup_left K_free D.classAut_levelX_zero_eq_bot
  have N_pos : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have cast_index_ge : (D.N - 1 : ℝ) ≤ (D.levelX 0).relIndex K :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 index_ge)
  refine (le_inv_mul_iff₀ N_pos).2 ?_
  calc (D.N - 1 : ℝ) * finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker
      ≤ (D.levelX 0).relIndex K *
          finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) :=
        mul_le_mul cast_index_ge (Nat.cast_le.2 h_ker) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = finrank ℂ D.SourceForm := h_dim

/-- The kernel of a product of two endomorphisms of a finite-dimensional space has dimension at most
the sum of the dimensions of the two kernels. -/
lemma _root_.GRHReadable.New.finrank_ker_mul_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f g : End ℂ V) : finrank ℂ (f * g).ker ≤ finrank ℂ f.ker + finrank ℂ g.ker := by
  have h_rank : Module.rank ℂ (f.ker.comap g) ≤ Module.rank ℂ f.ker + Module.rank ℂ g.ker := by
    simpa only [Cardinal.lift_id] using g.lift_rank_comap_le f.ker
  simp only [← finrank_eq_rank] at h_rank
  rw [End.mul_eq_comp, LinearMap.ker_comp]
  exact_mod_cast h_rank

lemma ramifyingOp_empty {P : Parameters} (D : Data P) : D.ramifyingOp ∅ = 1 := by
  simp [ramifyingOp]

/-- Adding a prime `w ∉ s` to `s` multiplies `D.ramifyingOp s` on the left by `1 - z_w`, where
`z_w = D.scalingGenerator w` acts on source forms through `D.centralRep`. -/
lemma ramifyingOp_cons {P : Parameters} (D : Data P) (w : D.piNPlaces) {s : Finset D.piNPlaces}
    (hw : w ∉ s) :
    D.ramifyingOp (cons w s hw) = (1 - D.centralRep (D.scalingGenerator w)) * D.ramifyingOp s := by
  simp [ramifyingOp]

/-- For admissible data `D`, let `s` be a finite set of primes of `E` dividing `π = D.piN`, where
`π π̄ = N` is the prime `D.N`. For `w ∈ s` the chosen scaling `z_w = D.scalingGenerator w` acts on
the space `D.SourceForm` of source forms by right translation by its scalar matrix. The kernel of
`D.ramifyingOp s`, the product of the operators `1 - z_w` over `w ∈ s`, has dimension at most
`#s / (N - 1)` times the dimension of all source forms. -/
lemma finrank_ker_ramifyingOp_le {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤ #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
  induction s using cons_induction with
  | empty => simp [ramifyingOp_empty, End.one_eq_id]
  | cons w s hw ih =>
    have h_ker : finrank ℂ (D.ramifyingOp (cons w s hw)).ker ≤
        finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
          finrank ℂ (D.ramifyingOp s).ker := by
      rw [D.ramifyingOp_cons w hw]
      exact finrank_ker_mul_le _ _
    calc (finrank ℂ (D.ramifyingOp (cons w s hw)).ker : ℝ)
        ≤ finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
            finrank ℂ (D.ramifyingOp s).ker := by exact_mod_cast h_ker
      _ ≤ (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm +
            #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) :=
          add_le_add (D.finrank_ker_one_sub_scalingGenerator_le w) ih
      _ = #(cons w s hw) * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
          rw [card_cons, Nat.cast_succ, add_one_mul, add_comm]

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForms {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
  have h_rank : (finrank ℂ D.ramifiedSourceForms + finrank ℂ (D.ramifyingOp univ).ker : ℝ) =
      finrank ℂ D.SourceForm := by
    rw [ramifiedSourceForms_eq_range, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]
  have h_ker : finrank ℂ (D.ramifyingOp univ).ker ≤
      D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm := by
    simpa [card_piNPlaces, div_eq_mul_inv, mul_assoc] using D.finrank_ker_ramifyingOp_le univ
  linarith

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.PrimeSums
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Prime sums: main amount, expected value and total remainder

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the remainders `R_q` of prime sums (`totalRemainder_eq`) and bounds `s_fin`,
`s_∞`, the direction amount and the main amount (`primeSum_le`, `jetSize_mem_Icc`,
`directionAmount_mem_Icc`, `le_mainAmount`). The modulus `q₀` is `P.q₀`.

Notions from other files:
* `lambdaKResidueClass d q n` is `Λ_K(n) = Λ(n) (1 - chiK d n)` if `n ≡ 1` modulo `q`, and `0`
  otherwise; `Λ` is the von Mangoldt function and `chiK d` is the Legendre symbol `(·/d)`.
* `primeRemainder d q z` is `R_q(z) = ∑_{n ≤ z} λ(n) (1 / n - 1 / z) - log z / φ(q) - c_q` with
  `λ = lambdaKResidueClass d q` and `c_q = (logDerivMean d q 1).re`. The function `logDerivMean d q`
  is `(∑_ψ (L'/L(quadTwist ψ d) - L'/L(ψ)) - 1) / φ(q)`, summed over the Dirichlet characters `ψ`
  modulo `q`, where `L = entireL` is the `L`-function made entire.
* `D.Φ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The class of a place modulo `q₀` is its image under `P.placeClass`, and `-n τ` stands for
  `D.placeOfInt (-n) * τ`. The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `D.primeSum y τ` is `s_fin(y, τ) = ∑_{n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `D.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

noncomputable section

open _root_.Real _root_.GRHReadable.Finset _root_.Finset

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [primeRemainder_eq_sum A hz hzA, ← sum_div]
  field_simp
  ring

namespace Data

open _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-- The set `D.aPlaces` of places `≡ 1` modulo `q₀` has `towerDeg towerExp = q₁ / q₀` elements. Here
`towerExp = D.towerExp` is the exponent with `2 ^ towerExp = m ^ 22` that selects the field
`E = P.E towerExp`, and `q₁ = P.q₁ towerExp` is the order of the root of unity that generates `E`
over `K`. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  card_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  rw [card_aPlaces]
  exact numInfPlaces_E D.towerExp

/-- If `-n τ` is a `b`-place, hence `≡ -1` modulo `q₀`, then `τ` is an `a`-place (`τ ≡ 1`) if and
only if `n ≡ 1` modulo `q₀`. -/
lemma mem_aPlaces_iff_of_mul_mem_bPlaces {n : ℕ} {τ : D.Φ}
    (hτ : D.placeOfInt (-n) * τ ∈ D.bPlaces) :
    τ ∈ D.aPlaces ↔ (n : ZMod P.q₀) = 1 := by
  have h_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
  have h_class : P.placeClass h_dvd (D.placeOfInt (-n)) * P.placeClass h_dvd τ = -1 :=
    (map_mul _ _ _).symm.trans (D.placeClass_of_mem_bPlaces _ hτ)
  calc τ ∈ D.aPlaces ↔ P.placeClass h_dvd τ = 1 := by rw [aPlaces, mem_filter_univ]
    _ ↔ P.placeClass h_dvd (D.placeOfInt (-n)) = -1 := by rw [← h_class, left_eq_mul]
    _ ↔ (n : ZMod P.q₀) = 1 := by simp [placeClass_placeOfInt_eq_neg_one_iff]

/-- As `τ` runs over the `a`-places `D.aPlaces`, the place `-n τ = D.placeOfInt (-n) * τ` lies in
`D.bPlaces` for `#D.bPlaces` values of `τ` if `n ≡ 1` modulo `q₀`, and for none otherwise. -/
lemma card_filter_mem_bPlaces (n : ℕ) :
    #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} =
      if (n : ZMod P.q₀) = 1 then #D.bPlaces else 0 := by
  split_ifs with hn
  · refine card_equiv (Equiv.mulLeft (D.placeOfInt (-n))) fun τ ↦ ?_
    simpa using fun hτ ↦ (D.mem_aPlaces_iff_of_mul_mem_bPlaces hτ).2 hn
  · simpa [filter_eq_empty_iff] using
      fun τ hτa hτb ↦ hn ((D.mem_aPlaces_iff_of_mul_mem_bPlaces (τ := τ) hτb).1 hτa)

/-- The contribution of one integer `n` to the sum of the prime sums `D.primeSum D.a τ` over the
places `τ ≡ 1` modulo `q₀` (the set `D.aPlaces`). So every `τ` gives the term of weight `a / x₁`,
and if `n ≡ 1` modulo `q₀` there is one correction to the weight `a / x` for each place of
`D.bPlaces`. -/
lemma sum_aPlaces_lambdaKResidueClass_mul_posPart (n : ℕ) :
    ∑ τ ∈ D.aPlaces, lambdaKResidueClass P.d 1 n * (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ)⁺
      =
      #D.aPlaces * (lambdaKResidueClass P.d 1 n * (D.a / n - D.a / D.x₁ : ℝ)⁺) +
        #D.bPlaces * (lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x : ℝ)⁺ -
          lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x₁ : ℝ)⁺) := by
  have h_term (σ : D.Φ) : (D.a / n - D.weight σ : ℝ)⁺ = (D.a / n - D.a / D.x₁ : ℝ)⁺ +
      if σ ∈ D.bPlaces then (D.a / n - D.a / D.x : ℝ)⁺ - (D.a / n - D.a / D.x₁ : ℝ)⁺ else 0 := by
    rw [cast_weight]
    split_ifs <;> ring
  have h_sum : ∑ τ ∈ D.aPlaces, (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ)⁺ =
      #D.aPlaces * (D.a / n - D.a / D.x₁ : ℝ)⁺ +
        #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} *
        ((D.a / n - D.a / D.x : ℝ)⁺ - (D.a / n - D.a / D.x₁ : ℝ)⁺) := by
    simp only [h_term, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [← mul_sum, h_sum, card_filter_mem_bPlaces, lambdaKResidueClass_eq_ite (q := P.q₀)]
  split_ifs <;> simp [mul_add, mul_sub, mul_left_comm]

/-- The sum over the `a`-places `τ` of the prime sums `D.primeSum a τ = s_fin(a, τ) = ∑_{1 ≤ n ≤ a}
Λ_K(n) (a / n - κ(-n τ))₊` is `a` times the remainders `#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁)`
plus `a` times the main terms `#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀)`. -/
lemma sum_aPlaces_primeSum :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
          #D.aPlaces * primeRemainder P.d 1 D.x₁) +
        D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
          #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  simp only [primeSum]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_lambdaKResidueClass_mul_posPart n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    log_exp D.logX, log_exp D.logX₁, Nat.totient_one, Nat.cast_one]
  ring

/-- The sum of `log κ(τ)` over all `D.f` places `τ` is `f log (a / x₁) - #Φ_b log (x / x₁)`. This
holds since the weight `κ = D.weight` is `a / x` on the set `Φ_b = D.bPlaces` of `b`-places and
`a / x₁` elsewhere. -/
lemma sum_log_weight :
    ∑ τ : D.Φ, log (D.weight τ) = D.f * (log D.a - D.logX₁) - #D.bPlaces * (D.logX - D.logX₁) := by
  have h_log (τ : D.Φ) :
      log (D.weight τ) = log D.a - D.logX₁ - if τ ∈ D.bPlaces then D.logX - D.logX₁ else 0 := by
    rw [cast_weight]
    split_ifs <;> simp [log_div, (HasLogBound.pos D).ne']
  simp [h_log, sum_sub_distrib, mul_sub]

/-- Let `s_main = D.mainPrimeSum = a (log a - f⁻¹ ∑_τ log κ(τ) + c₁)`, the sum running over all `f`
places with weights `κ = D.weight`. Then `#Φ_a s_main` equals
`a (#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀))`, the main term of the sum of `D.primeSum a τ`
over `τ ∈ Φ_a` in `sum_aPlaces_primeSum`. -/
lemma card_aPlaces_mul_mainPrimeSum :
    #D.aPlaces * D.mainPrimeSum =
      D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
        #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  have hf : (#D.aPlaces * P.q₀.totient : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← f_eq_card_aPlaces_mul]
    exact (HasLogBound.pos D).ne'
  rw [mainPrimeSum, sum_log_weight, f_eq_card_aPlaces_mul, Nat.cast_mul]
  field [left_ne_zero_of_mul hf, right_ne_zero_of_mul hf]

/-- The total remainder `∑_{τ ∈ Φ_a} (D.primeSum a τ - D.mainPrimeSum)` is
`a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
  rw [totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_aPlaces_primeSum,
    card_aPlaces_mul_mainPrimeSum, add_sub_cancel_right]

/-- For `0 ≤ y ≤ a = D.a`, `n ≥ 1` and a place `σ` (an element of `D.Φ`) of weight
`κ(σ) = D.weight σ`, the term `Λ_K(n) (y / n - κ(σ))₊` is at most `2 y Λ(n) / n` for `n` up to the
cut-off `x₁ = D.x₁`, and at most `0` for `n > x₁` because `κ(σ) ≥ a / x₁`. -/
lemma lambdaKResidueClass_mul_posPart_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (σ : D.Φ) {n : ℕ}
    (hn : 0 < n) :
    lambdaKResidueClass P.d 1 n * (y / n - D.weight σ : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with h_mem
  · have h_part : (y / n - D.weight σ : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (lambdaKResidueClass_le_two_mul_vonMangoldt n) h_part (posPart_nonneg _)
            (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · have hxn : D.x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using h_mem)).le
    have h_le : y / n ≤ D.weight σ :=
      calc y / n ≤ D.a / D.x₁ := by gcongr
        _ ≤ D.weight σ := (D.weight_mem_Icc σ).1
    rw [posPart_eq_zero.2 (sub_nonpos.2 h_le), mul_zero]

/-- For `0 ≤ y ≤ a = D.a` and every place `τ` (an element of `D.Φ`) the prime sum `s_fin(y,
τ) = ∑_{1 ≤ n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊` is at most `4 y log x₁`, as only `n ≤ x₁` count. -/
lemma primeSum_le {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ≤ 4 * y * D.logX₁ := by
  have h_log : log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (exp_nonneg _))
  calc D.primeSum y τ
      ≤ ∑ n ∈ Icc 1 D.a,
          if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum fun n hn ↦ D.lambdaKResidueClass_mul_posPart_le_ite hy hya _ (mem_Icc.1 hn).1
    _ ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (2 * D.logX₁) := by grw [← mul_sum, sum_vonMangoldt_div_le, h_log]
    _ = 4 * y * D.logX₁ := by ring

/-- For `0 ≤ y ≤ a` and every place `τ` the prime sum `D.primeSum y τ = ∑_{1 ≤ n ≤ a} Λ_K(n)
(y / n - κ(-n τ))₊` lies between `0` and `y log b`. -/
lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have h_scale : 4 * D.logX₁ ≤ D.logB := D.le_of_hasLogBound
  refine ⟨sum_nonneg fun n _ ↦ mul_nonneg (lambdaKResidueClass_nonneg P.d 1 n) (posPart_nonneg _),
    ?_⟩
  grw [D.primeSum_le hy hya, ← h_scale]
  linarith

/-- For an integer `y ≤ a` the quantity `s_∞(y) = D.jetSize y = log y! + y log (M / Ω)` satisfies
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. Here `M = D.M = p₀ p₁` is the principal level, a product of two
primes in `[b¹⁰, b¹¹]`, `Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) 2π / rd_E` with `γ`
Euler's constant and `rd_E` the root discriminant of `E`, and `log b = D.logB`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have h_fact : log y.factorial ≤ y * (2 * D.logB) := by
    have ha : (D.a : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨h_log_lower, h_log_upper⟩ :
      log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h_lower : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h_upper : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

/-- For a place `τ` of weight `y = D.weight τ`, the difference `s_∞(y) - s_fin(y, τ)` lies between
`y log b` and `25 y log b`. -/
lemma jetSize_sub_primeSum_mem_Icc (τ : D.Φ) :
    D.jetSize (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (D.weight τ * D.logB) (25 * D.weight τ * D.logB) := by
  have hκa : (D.weight τ : ℝ) ≤ D.a := D.le_of_hasLogBound
  obtain ⟨h_jet_lower, h_jet_upper⟩ : D.jetSize (D.weight τ) ∈
      Set.Icc (20 * D.weight τ * D.logB) (25 * D.weight τ * D.logB) :=
    D.jetSize_mem_Icc (mod_cast hκa)
  obtain ⟨h_prime_lower, h_prime_upper⟩ :
      D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * D.logB) :=
    D.primeSum_mem_Icc (Nat.cast_nonneg _) hκa τ
  constructor <;> linarith

/-- The direction amount `D.directionAmount = ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all `f`
places with weights `κ`, lies between `b #Φ_a` and `25 f b log b`. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  constructor
  · -- On the `b`-places `κ = b`, and there are at least `#Φ_a / log b` of them.
    calc D.b * #D.aPlaces ≤ D.b * (#D.bPlaces * D.logB) := by
          grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
      _ = ∑ τ ∈ D.bPlaces, D.weight τ * D.logB := by
        simp +contextual [D.weight_eq, ← D.exp_logB, mul_left_comm]
      _ ≤ ∑ τ : D.Φ, D.weight τ * D.logB := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ D.directionAmount := sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).1
  · calc D.directionAmount ≤ ∑ τ : D.Φ, 25 * D.weight τ * D.logB :=
          sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).2
      _ ≤ ∑ _τ : D.Φ, 25 * D.b * D.logB := by
          gcongr with τ
          exact D.weight_le_b τ
      _ = 25 * D.f * D.b * D.logB := by simp [mul_assoc, mul_left_comm]

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `x⁴ f a`. Here
`m ∈ [√x, 2 √x]` is the number of theta lifts, `k = r + 1 - m` is the rank of the source
(`r ∈ [x⁵, 3 x⁵]` that of the target), `x` is the first cut-off, `b` is the weight on `D.bPlaces`
and `a = x b`. -/
lemma le_mainAmount : D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  -- The first step is an inequality between products of the parameters, compared by logarithms.
  calc D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := D.le_of_hasLogBound
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.ArchimedeanSize
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Archimedean size of the composite lift, and passage to target forms by the good projection

The composite lift of a chain datum is `New.Data.restrictedChain` of the expansion of its glued
tensor, so its size (`New.Data.weylNormSq_compositeLift_le`) follows from the bound for
`New.Data.restrictedChain`. This map sends source forms (algebraic forms on `X_0`) to forms on
`Y_m`. Separately, a form `z` of principal level on `Y₀` (the side of the target forms) is replaced
by its good part `|𝖦| e₀ s z`. For the lift to `Y_m` (`lowerChainAtLevel`), this replacement keeps
integrality of any scalar multiple `c •` of it, and it enlarges the bound `exp B` on its values to a
bound `exp (x ^ 99 + B)` on the class sum.

## Main definitions and results

* `New.Data.rowSizeSum`, `New.Data.chainSize`: the size of the rows of one lift diagram, and the
  main term of the size of the chain.
* `New.Data.weylNormSq_restrictedChain_le`, `New.Data.weylNormSq_compositeLift_le`: the size bounds
  for the restricted chain and for the composite lift.
* `New.Data.lowerChain_goodProjTranslate_apply`: the lift of `|𝖦| e₀ s z` is a combination of right
  translates of the lift of `z`, with the coefficients of `|𝖦| e₀`.

Notions from other files:
* `New.Data.jetSize`: The size `s_∞(j) = log j! + j log (M / Ω)` of a derivative of order `j`.
* `New.Data.restrictedChain`: For coefficients `Ψ` on translations of the integral vacuum, the
  combination of the chains of `m` lifts of these translates, restricted to `Y_m`. `Ψ` is a weak
  chain datum (`New.Data.IsWeakChainDatum`) if the combined tensor is invariant and the coefficients
  are admissible.
* `New.Data.gain`: The divisibility at a prime `p` that is asked of the chain.
* `New.LevelPlaces.LevelForm.integralForms`: The forms φ whose value φ(g) has gauge `New.weylGauge`
  at most 1 for every g.
* `New.LevelPlaces.LevelForm.normSqAt`: The class sum of the squared Gram norms `New.weylNormSq` of
  the vectors σ(φ(g)).

## Relation to the literature

The untwisted chain of lifts enlarges squared norms of all conjugates by at most an explicit factor,
which gives the size side of the product formula. Related work on algebraic modular forms as values
on lattice classes: Gross, Algebraic modular forms, 1999; Greenberg–Voight, Lattice methods for
algebraic modular forms on classical groups, 2014.
-/

/-!
## Archimedean size bound for the composite of theta lifts on source forms

The map `New.Data.restrictedChain` is a combination, with coefficients `Ψ`, of chains of `m` theta
lifts `X_0 → X_1 → … → X_m`, followed by the restriction `New.Data.restrictToY` to `Y_m`. The proof
of `New.Data.weylNormSq_restrictedChain_le` multiplies four bounds: those for the single lifts
(`New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`), the class numbers, the size
of the coefficients and the bound for the restriction.
-/

/-!
## Passage to target forms by the good projection

A form `z` of principal level on `Y₀` is replaced by the target form `|𝖦| e₀ s z`, its good part
(`New.Data.goodProjTranslate s z`, for `s ∈ 𝖦`).

Here `𝖦 = New.Data.chosenGL` is a finite product of groups `GL_r` over residue fields, `New.Data.e₀`
is an element of its group algebra, and `New.Data.lowerChain`, `New.Data.lowerChainAtLevel` are the
same lift with two target types.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.New.LevelPlaces.LevelForm

attribute [local instance low] Fintype.ofFinite

lemma coe_lowerChainAtLevel_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (z : ↥(D.principalForms (D.spaceY 0))) :
    ((lowerChainAtLevel ϑ z).val : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
      lowerChain ϑ z := rfl

/-- Let `𝖦 = D.chosenGL` be the finite group `∏ GL_r(𝔽_w)` over the chosen places `w` above `p₀`,
`p₁`, let `e₀ = D.e₀` be the good idempotent in `ℂ[𝖦]`, and let `ι = lowerChain ϑ` be the composite
of the `m` lifts from `Y₀` to `Y_m` for the tame character `ϑ`. For `s ∈ 𝖦` and a form `z` of
principal level on `Y₀`, the value at `g` of `ι (|𝖦| e₀ s z)` is the sum over `t ∈ 𝖦` of `|𝖦| e₀(t)`
times the value of `ι z` at `g * firstBlockLift ϑ (t * s)`. -/
lemma lowerChain_goodProjTranslate_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (s : D.chosenGL) (z : ↥(D.principalForms (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
    (lowerChain ϑ (D.goodProjTranslate s z).val).val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) • (lowerChain ϑ z).val
        (g * firstBlockLift ϑ (t * s)) := by
  -- Expand the action of `e₀` as a sum over `𝖦`; the lift turns the action of `t * s` into right
  -- translation by `firstBlockLift ϑ (t * s)` (`lowerChain_principalRep`).
  simp [asAlgebraHom_eq_sum, ← Module.End.mul_apply, ← map_mul, lowerChain_principalRep, smul_sum,
    mul_smul]

/-- Passage to the good part keeps integrality. Let `j : ℂ → ℂ_l` be a ring homomorphism; a form is
integral at `j` if each value `φ(g)`, mapped by `j` and moved by `g⁻¹`, has coordinates of `l`-adic
absolute value at most `1`. Let `ι = lowerChainAtLevel ϑ` be the composite of the `m` lifts from
`Y₀` to `Y_m` for the tame character `ϑ`, with values in the forms of given level and character.
Let `𝖦 = D.chosenGL` be a finite product of groups `GL_r` over residue fields and `e₀ = D.e₀` the
central idempotent of `ℂ[𝖦]` that cuts out the good part. For `c ∈ ℂ`, `s ∈ 𝖦` and `z` of principal
level on `Y₀`, if `c • ι z` is integral at `j`, so is `c • ι (|𝖦| e₀ s z)`. -/
lemma goodProjTranslate_mem_integralForms {P : Parameters} {D : Data P} {l : ℕ} [Fact l.Prime]
    (j : PadicPlace l) {ϑ : D.TameChar} {c : ℂ} {z : ↥(D.principalForms (D.spaceY 0))}
    (h_integral : c • lowerChainAtLevel ϑ z ∈ integralForms j) (s : D.chosenGL) :
    c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val ∈ integralForms j := by
  -- The value at `g` is a sum of values of `c • lowerChainAtLevel ϑ z` at integral right translates
  -- of `g`, with algebraic integers as coefficients; the gauge is ultrametric.
  intro g
  have h_value : (c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
        c • (lowerChain ϑ z).val (g * firstBlockLift ϑ (t * s)) := by
    change c • (lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g = _
    simp only [coe_lowerChainAtLevel_apply, lowerChain_goodProjTranslate_apply, smul_sum,
      smul_comm c]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card D.chosenGL * D.e₀.coeff t) :=
    D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral _
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (firstBlockLift ϑ (t * s)).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans
    (h_integral _)

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.LocalDivisibility
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it uses the bound of
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` for the elementary divisors of the
normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`: for a full mark Λ, the bound
  for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.exists_colengthDvd_gaugeLe_compositeLift`: there is a module of source forms whose
  integral members have colength at most l in the integral source forms, with
  l ≤ allowedLoss(p) · dim (source forms), and on whose ramified members the composite lift of a
  chain datum has valuation at least gain(p) − allowedLoss(p).
* `New.Data.exists_err_gaugeLe_compositeLift`: the same bound for all primes p, on a submodule of
  the integral ramified source forms, with losses err(p) such that every finite sum ∑ err(p) log p
  is at most `New.Data.errorUnit`.

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.Real

namespace New.GaugeLe

/-! ## Gauge bounds under sums, scalars and larger exponents -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {d : Gf E n}

/-- Let `p ^ r` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value
`φ g` at `g * d` (`New.GaugeLe`), and let `β` be an integer with `β ≤ -r`. Then `p ^ (-β) • φ` has
these gauges at most `1`. -/
lemma zpow_neg_smul {r : ℝ} {β : ℤ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ)
    (hβ : β ≤ -r) : GaugeLe d 1 ((p : ℂ) ^ (-β) • φ) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have h_norm : ‖ιₚ ((p : ℂ) ^ (-β))‖ = p ^ (β : ℝ) := by simp [norm_p_eq_inv]
  have h_smul : GaugeLe d (p ^ (β + r)) ((p : ℂ) ^ (-β) • φ) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact hφ.smul _
  simpa using h_smul.rpow_mono (r' := 0) (by linarith)

end New.GaugeLe
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.ShortAndEnough
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `D.targetLattice` records which target forms are integral at each `ι`, and its `IndexLe y δ` says
  that at every `ι ∣ l` the family `y` becomes integral with loss `δ_l`, where `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

noncomputable section

namespace New.Data

open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-! ### The errors in the divisibility of the composite lift -/

lemma divisibilityError_nonneg (l : ℕ) : 0 ≤ D.divisibilityError l :=
  D.exists_err_gaugeLe_compositeLift.choose_spec.1 l

/-- The error `err_l` is zero if `l ≠ N` and either `l` splits in `K` (that is, the value at `l` of
the character `chiK P.d` of the imaginary quadratic field `K = ℚ(√-d)` is `1`) or `l` is at least
the cut-off `x₁`. -/
lemma divisibilityError_eq_zero {l : ℕ} (hN : l ≠ D.N) (hl : chiK P.d l = 1 ∨ D.x₁ ≤ l) :
    D.divisibilityError l = 0 := by
  obtain ⟨-, h_zero, -⟩ := D.exists_err_gaugeLe_compositeLift.choose_spec
  exact h_zero l hN hl

/-- For every finite set `U` of natural numbers, the sum over `l ∈ U` of `err_l log l`, with
`err_l = D.divisibilityError l`, is at most the unit of loss `D.errorUnit = f a log³ b`. -/
lemma sum_divisibilityError_mul_log_le (U : Finset ℕ) :
    ∑ l ∈ U, D.divisibilityError l * log l ≤ D.errorUnit := by
  obtain ⟨-, -, h_sum, -⟩ := D.exists_err_gaugeLe_compositeLift.choose_spec
  exact h_sum U

/-- Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`. Let
`gain_l = D.gain l` be the divisibility asked of the chain of lifts at `l`, and
`err_l = D.divisibilityError l` the error allowed in it. There are `j ≤ err_l · dim_ℂ D.SourceForm`
and an `𝒪`-module `S` of source forms with two properties.
* Every finite family of integral ramified source forms is carried into `S` by a square matrix over
  `𝒪` whose determinant divides `l ^ j` (`ColengthDvd`).
* For `φ ∈ S`, the form `B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l`: the
  `l`-adic gauge at `g` of its value at each finite adelic point `g` is at most
  `l ^ (err_l - gain_l)`.

Here `ϑ` runs over the twists whose level `ϑ.normQ` is prime to `l`, and `Ψ` over their chain data
(`IsChainDatum`), which are finitely supported coefficient functions on `D.Translations`, the tuples
of translations that define a chain of lifts. -/
lemma exists_colengthDvd_gaugeLe_divisibilityError (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    ∃ (j : ℕ) (S : Submodule embValRing D.SourceForm),
      j ≤ D.divisibilityError l * finrank ℂ D.SourceForm ∧
      ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
        (l ^ j) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → l.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 (l ^ (D.divisibilityError l - D.gain l)) (compositeLift ϑ Ψ φ) := by
  obtain ⟨-, -, -, h_local⟩ := D.exists_err_gaugeLe_compositeLift.choose_spec
  obtain ⟨j, S, hj, -, h_index, h_gauge⟩ := h_local l
  exact ⟨j, S, hj, h_index, h_gauge⟩

/-! ### The map from source forms to target forms -/

/-- Every `l` in `D.smallNonsplitPrimes ∪ {D.N}`, the set of primes indexing the product
`c_B = D.invGainFactor`, is prime. The non-split primes below `x₁` are prime by definition, and the
level `N` is prime. -/
lemma prime_of_mem_smallNonsplitPrimes_union {l : ℕ} (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    l.Prime := by
  rcases mem_union.1 hl with h_nonsplit | hN
  · obtain ⟨-, h_prime, -⟩ := mem_filter.1 h_nonsplit
    exact h_prime
  · rw [mem_singleton.1 hN]
    exact D.N_prime

/-- For a prime `l`, the absolute value in `ℂ_l` of `c_B = D.invGainFactor` is that of
`l ^ (-g_l)`. -/
lemma norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.invGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  push_cast [invGainFactor]
  rw [norm_prod, prod_eq_single l, norm_zpow]
  · intro p hp hpl
    have h_coprime : l.Coprime p :=
      (Nat.coprime_primes hl.out (D.prime_of_mem_smallNonsplitPrimes_union hp)).2 hpl.symm
    rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
  · -- If `l` is not in the product, then `g_l = 0`.
    rw [notMem_union, notMem_singleton]
    rintro ⟨h_notMem, hN⟩
    have h_cases : chiK P.d l = 1 ∨ D.x₁ ≤ l :=
      chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero hN h_cases]

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion φ)`. Each twist `ϑ` has
a chain datum `Ψ` (the data of the upper chain of lifts `B_ϑ = compositeLift ϑ Ψ`) with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. Here `ι_ϑ = D.lowerChain ϑ.toTameChar` is the lower chain of
lifts, from forms on `Y₀` to forms on `Y_m`, taken for the tame character `ϑ.toTameChar` underlying
the twist. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConst : ℂ) • compositeLift ϑ.toTameChar Ψ φ :=
    (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

/-! ### Theorem A -/

/-- The ramified source forms `D.ramifiedSourceForms` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- Let `l = ι.1` be the prime below `ι`, let `gain_l = D.gain l` be the divisibility asked of the
chain of lifts at `l` and `err_l = D.divisibilityError l` the error allowed in it. Suppose that
`B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l` at `ι`, for every twist `ϑ`
whose level `ϑ.normQ` is prime to `l` and every chain datum `Ψ` of `ϑ`. Then the target form
`y = s 𝔭 φ = D.normalizedPoincare s φ` is integral at `ι`: its lift `Θ_ϑ y` is integral at `ι` for
every `m`-fold twist `ϑ` of level prime to `l`. -/
lemma normalizedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.divisibilityError ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.1 := ι.place
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  -- As `g_l ≤ gain_l - err_l`, the form `B_ϑ φ` is `l ^ g_l` times an integral form.
  have h_gauge : GaugeLe 1 1
      (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1) • compositeLift ϑ.toTameChar Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  have h_norm : ‖ιₚ (D.invGainFactor : ℂ)‖ = ‖ιₚ (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1))‖ := by
    simp [norm_invGainFactor]
  -- With `z = c_ss⁻¹ 𝒫 φ`, the form `c_B ι_ϑ z = c_B B_ϑ φ` is integral at `ι`, as
  -- `v_ι(c_B) = -g_l`.
  have h_lift_mem :
      (D.invGainFactor : ℂ) • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈
        integralForms ι.place := fun g ↦ by
    show weylGauge D.columnsY (D.lastEntry D.m) g ((D.invGainFactor : ℂ) •
      (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ, weylGauge_smul, h_norm, ← weylGauge_smul]
    simpa using h_gauge g
  -- So is `Θ_ϑ s 𝔭 φ`, which is `c_B Θ_ϑ` of `#Ḡ` times the good part of a translate of `z`.
  have h_smul : D.Θ ϑ (D.normalizedPoincare s φ) =
      (D.invGainFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) :=
    (D.Θ ϑ).map_smul _ _
  rw [h_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_lift_mem s

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.normalizedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has
logarithmic index at most `δ = dim src · 2 · D.errorUnit` in `D.targetLattice`. Here `src` is the
space `D.ramifiedSourceForms`, and `D.errorUnit` is the unit of loss `D.f * D.a * D.logB ^ 3`. -/
lemma indexLe_of_mem_image_normalizedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  -- At `ι ∣ l` the map `s 𝔭` takes a submodule of colength `j ≤ err_l D_X` to integral target
  -- forms, `D_X` being the dimension of the space of all source forms. So `e l = D_X err_l` serves,
  -- and `D_X ≤ 2 dim src`.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.divisibilityError l)
    (fun l ↦ mul_nonneg (by positivity) (D.divisibilityError_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    simp only [mul_assoc _ (D.divisibilityError _), ← mul_sum]
    grw [sum_divisibilityError_mul_log_le, finrank_sourceForm_le_two_mul]
    push_cast
    exact le_of_eq (by ring)
  let : PadicPlace ι.1 := ι.place
  -- On `S` the chain has valuation at least `gain_l - err_l`, for all twists prime to `l`.
  obtain ⟨j, S, hj, h_index, h_gauge⟩ := D.exists_colengthDvd_gaugeLe_divisibilityError ι.1
  let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
    (D.normalizedPoincare s).restrictScalars _
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  have h_source : ColengthDvd M ((D.targetLattice.integralVectors ι).comap A) (ι.1 ^ j) :=
    h_index.comap _ (fun φ hφ ↦ ⟨hφ, φ.prop⟩) fun φ _ hφ ↦
      D.normalizedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦ h_gauge ϑ Ψ hΨ hϑ φ hφ
  have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  exact ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ Set.image_mono h_subset (hy i),
    h_source.map A le_sup_left (map_comap_le A _)⟩

/-- **Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with
`s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every
`ι`, has logarithmic index at most `δ = #t · dim src · 2 f a log³ b` in the target lattice. -/
theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ D.indexLe_of_mem_image_normalizedPoincare s) hy

/-! ### Theorem B -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.MainInequality
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Data end GRHReadable.New.Data
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and a bound `δ` for its index (`TwistedLattice.IndexLe`). Up to
errors,

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem,

where the lower bound is Theorem C. The main amount cancels.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.normalizedPoincare g`: the translate `g 𝔭` by `g : D.chosenGL` of a fixed linear map `𝔭` from
  the source `D.ramifiedSourceForms` to the target `D.targetForms`.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_short_integralRamified_eq_top` (size) and (b) `indexLe_normalizedPoincare`
  (index).
* Theorem B: `enough_forms`.
* Theorem C: `integral_forms_long`, from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `star_inequality`.
* The gains `∑ gain_l log l` in the size of the chain, against `log c_B`:
  `span_short_integralRamified_eq_top`.
* The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value
  `a (log (a / κ̄) + c₁)` of the prime sums:
  `jetSize_sub_mainPrimeSum_le`.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `mul_jetSize_sub_mainPrimeSum_sub_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `totalRemainder_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                              |
|----------|-------------------|-------------------------------------|
| size     | Theorem A (a)     | `f a log⁴ b`                        |
| index    | Theorems A (b), B | `20 log (1 + 2 b²) · f a log³ b`    |
| covolume | Theorem C         | `3 f a log⁴ b`                      |

The index enters twice, and the table shows the doubled amount. The family has `n ≥ dim / 2`
members, so `m rem` is at most twice the sum, and twice the sum is at most `f a log⁵ b`. The scales
are listed in `New.Reduction.Data.Sizes`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

namespace New

open _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Data _root_.Module _root_.Submodule

/-- **Main inequality.** For the data `D` we have `m rem ≤ f a log⁵ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`log log b ≥ 10¹² P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  -- Choose many independent images of short integral forms, bound their covolume and index from
  -- above, and compare with the lower bound `integral_forms_long`.
  obtain ⟨h_dim_pos, t, ht_card, h_fill⟩ : 0 < D.targetDim ∧ ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) :=
    D.enough_forms
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss
  let indexPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  -- The family: among the forms `D.normalizedPoincare g φ` with `g ∈ t` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  -- Covolume: each form has squared length at most `exp logNormSq`.
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Index: each translate in `t` contributes `2 · errorUnit` per dimension of the source.
  have h_index : D.targetLattice.IndexLe y (D.targetDim * indexPerDim) := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    refine (D.indexLe_normalizedPoincare t hy_int).mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)
        ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by grw [ht_card]
      _ = D.targetDim * indexPerDim := by ring
  -- Comparison: as `mainAmount + loss ≥ 0` and `n ≤ targetDim`, the terms `targetDim · mainAmount`
  -- cancel.
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss) ≤ n * logNormSq + 2 * (D.targetDim * indexPerDim) :=
    integral_forms_long h_indep h_many h_index h_cov
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_main : n * (D.mainAmount + loss) ≤ D.targetDim * (D.mainAmount + loss) :=
    mul_le_mul_of_nonneg_right hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
  let err : ℝ := 4 * loss + 2 * indexPerDim
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * err := by
    simp only [logNormSq, err] at h_long ⊢
    linarith [h_long, h_main]
  -- Divide by `n ≥ targetDim / 2 > 0`.
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half) zero_le_two
  -- The errors are of smaller order than `f a log⁵ b`.
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |err| := by grw [h_both, ← le_abs_self]
    _ ≤ n * 2 * |err| := by grw [h_half]
    _ = n * |2 * err| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_err]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.OneSidedBound
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The one-sided bound, and the theorem in half-plane form

For admissible data at an integer `x`, the main inequality and the prime number theorem at a much
larger cut-off `x₁` give the bound `R_{q₀}(x) ≤ x ^ (-1/2 + ε)` for large `x`; the one-sided
criterion turns it into the non-vanishing of all Dirichlet `L`-functions in `re s > 1/2`.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `18480` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
  Here `λ(n) = Λ(n) (1 - chiK d n)` for `n ≡ 1` modulo `q` and `0` otherwise, with `chiK d` the
  Legendre symbol modulo `d`; for odd `d` prime to `q`, `c_q` is the constant with `R_q(x) → 0`.
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

open _root_.DirichletCharacter _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ZMod

namespace New

/-- Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of the parameters `P`. Let
`R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`. Admissible data
`D` for `P` include scales `x = D.x`, `x₁ = D.x₁` and `b` (`D.logB = log b`) with
`(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and `log log b ≥ 10¹² P.constantBound`, and an
integer `m = D.m` in `[√x, 2 √x]`. Then `R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| + log
b · |R₁(x₁)|`. -/
lemma Data.primeRemainder_le_oai {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by
  -- Write `R_{q₀}(x)` through the total remainder, divide the main inequality by `m a #Φ_b`, and
  -- use `f = φ(q₀) #Φ_a` and `#Φ_a ≤ #Φ_b log b`, where `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
  have hm : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have h_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces]
    exact Data.HasLogBound.pos D
  have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_bPlaces_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_logB_pos).1 (h_aPlaces_pos.trans_le h_card)
  have h_ratio : (#D.aPlaces : ℝ) / #D.bPlaces ≤ D.logB := (div_le_iff₀' h_bPlaces_pos).2 h_card
  have h_main : D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m :=
    (le_div_iff₀' hm).2 (star_inequality D)
  calc primeRemainder P.d P.q₀ D.x
      = D.totalRemainder / (D.a * #D.bPlaces) + primeRemainder P.d P.q₀ D.x₁ -
          #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
        rw [D.totalRemainder_eq]
        field
    _ ≤ D.f * D.a * D.logB ^ 5 / D.m / (D.a * #D.bPlaces) + |primeRemainder P.d P.q₀ D.x₁| +
          #D.aPlaces / #D.bPlaces * |primeRemainder P.d 1 D.x₁| := by
        grw [h_main, le_abs_self (primeRemainder P.d P.q₀ D.x₁), sub_eq_add_neg, ← mul_neg,
          neg_le_abs]
    _ = P.q₀.totient * (#D.aPlaces / #D.bPlaces * D.logB ^ 5) / D.m +
          |primeRemainder P.d P.q₀ D.x₁| +
          #D.aPlaces / #D.bPlaces * |primeRemainder P.d 1 D.x₁| := by
        rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
        field
    _ ≤ P.q₀.totient * D.logB ^ 6 / D.m + |primeRemainder P.d P.q₀ D.x₁| +
          D.logB * |primeRemainder P.d 1 D.x₁| := by grw [h_ratio, ← pow_succ']

end New
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.primeRemainder_le_oai := @GRHReadable.New.Data.primeRemainder_le_oai
