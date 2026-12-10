-- Prove2me | solution 1 for GRHReadable.New.BesselSystem.isL2Contraction_gramSection
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:42:24.451917+00:00
-- url     : https://prove2.me/submissions/a60acdc7-52b6-4bde-9208-709807db4e83

import Mathlib
import Definitions.hex_1f.hex_b2.Def_GRHReadableT125
import Theorems.hex_f9.hex_0b.Thm_GRHReadable_New_RealPlace_lintegral_lintegral_gramSection_le

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real unitary group G₁, unipotent coordinates and Bessel functions

The form `(𝔰.middleGram N).splitGram` on the space Y₀ of column vectors indexed by `𝔰.BesselIndex`
is the sum of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Its
archimedean version is the complex form `New.Shape.J₁`, whose space has basis `e_a`, `x_i`, `z`,
`e*_a` with `h(z, z) = -1` for the hermitian form `h`, and frame `e_0, …, e_{ϱ-1}, z`. The file
embeds the unitary group of X₀ in U(Y₀) and in `G₁`. It gives explicit elements of the unipotent
groups 𝖴⁰ = `New.Shape.Form.besselU0` and 𝖴 = `New.Shape.Form.besselU`, and measures on them. It
then defines Bessel functions on `G₁`.

## Main definitions and results

* `New.exists_besselU_mul_toBesselH`: for N a unit, a coefficient ring with an element of trace one
  and an invertible hermitian form, every element of `besselS` is a product `u h` with `u` in
  `besselU` and `h` in the image of `New.toBesselH`.
* `New.Shape.G₁`, `New.Shape.J₁`: the group and its form.
* `New.RealPlace.unipotentOf`, `New.RealPlace.mem_besselU0_iff_unipotentOf`: a parametrization of
  the unipotent group `New.Shape.Form.besselU0` that fixes the frame.
* `New.RealPlace.embedH`: the unitary group of the `x_i` inside `G₁`.
* `New.Shape.besselHaar₀`, `New.Shape.besselHaar`: measures on 𝖴⁰ and 𝖴, pushed forward from
  Lebesgue measure on the parameters and, for 𝖴, from its product with the measure on 𝖴⁰.
* `New.IsBesselFunction`: bounded measurable functions that transform by a character under the
  unipotent group `New.Shape.Form.besselU` and by `rep` under `U(κ)`.

Notions from other files:
* `New.Shape.Form.splitGram T`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T. Identity blocks pair the first and last ϱ indices, T is the middle block, and all other
  entries are zero.
* `New.inclMatrix`: for a map u : m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.frameMatrix`: the square submatrix on the rows and columns of the frame.
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by the unipotent group 𝖴 =
  `New.Shape.Form.besselU` and the fixer H = `New.Shape.Form.besselH` of the basis vectors that
  are not indexed by κ.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`
and `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

/-!
## The real group G₁, frame and column matrices, free-entry coordinates

Definitions for the archimedean group `New.Shape.G₁`, the unitary group of the complex form
`New.Shape.J₁`. Its basis is `e_a`, `x_i`, `z`, `e*_a`, indexed by `New.Shape.BesselIndex`, also
written `SplitIndex 𝔰.ϱ 𝔰.MiddleIndex` or `Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ`, as `inl a`,
`inr (inl (inl i))`, `inr (inl (inr ()))`, `inr (inr a)`. The frame `New.Shape.besselFrame` is
`(f_0, …, f_ϱ) = (e_0, …, e_{ϱ-1}, z)`.
-/

section RealFrame

open _root_.GRHReadable.Matrix _root_.Matrix

 namespace New

namespace RealPlace

/-! ### Upper unitriangular matrices, and properties of `J₁` -/

end RealPlace

end New

end RealFrame

/-!
## Explicit elements of 𝖴⁰, H and 𝖴 in G₁

Explicit matrices for subgroups of the unitary group `New.Shape.G₁` of the form `New.Shape.J₁`, with
basis `e_a`, `x_i`, `z`, `e*_a`.

* `New.RealPlace.liftUnitriangular`: an element of `New.Shape.Form.besselU` with a given
  unitriangular block on the frame.
-/

section UnipotentCoords

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

/-! ### Matrices of basis columns -/

variable [Fintype m]

/-- The inclusion matrix of an injective map of indices has operator norm at most one. -/
theorem norm_inclMatrix_le_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {e : n → m} (h_inj : e.Injective) : ‖inclMatrix ℂ e‖ ≤ 1 := by
  -- `‖inclMatrix ℂ e‖ ^ 2` is the norm of `(inclMatrix ℂ e)ᴴ * inclMatrix ℂ e = 1`.
  refine le_of_sq_le_sq ?_ zero_le_one
  simp [sq, ← l2_opNorm_conjTranspose_mul_self, inclMatrix_gram_eq_one h_inj,
    IsStarProjection.norm_le]

/-! ### The explicit elements -/

/-! ### Membership in the subgroups -/

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.PackingAndSobolev
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Packing bounds for separated points and Sobolev trace inequalities
The first results count and sum over points `f i` of a finite-dimensional real normed space `V` at
mutual distance at least `m > 0`. Here `d = finrank ℝ V`. The remaining results bound the value of a
function at a point by `L²` norms of the function and of its derivatives, first on an interval and
then at the corner of a cube.

## Main definitions and results

* `New.encard_le_of_separated`: at most `(1 + 2R/m)^d` such points lie in the ball `‖x‖ ≤ R`,
  where `R ≥ 0`, by comparing volumes.
* `New.tsum_le_of_separated`: if `u i ≥ 1`, `‖f i‖ ≤ R * u i`, `R ≥ 0`, `d < A` and
  `A ≤ c (A - d)`, then `∑ u i ^ (-A) ≤ (1 + 2R/m)^d * c`, by the layer bound
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le`.
* `New.tsum_inv_pow_le_of_separated`: if the points satisfy `‖f i‖ ≥ m` and `n ≥ d + 2`, then
  `∑ ‖f i‖⁻¹ ^ n ≤ (5/m)^n`.
* `New.sobolev_trace`: if `‖g'‖ ≤ b` pointwise on `[0, ε]`, where `0 < ε ≤ 1`, then
  `‖g 0‖² ≤ ∫₀^ε (2/ε) (‖g‖² + b²)`.
* `New.sobolev_trace_cube`: its iteration over the coordinates of a cube `[0, ε] ^ D` and a
  parameter space, for functions `f i` indexed by the words `i` in a finite alphabet, where the
  norms of the partial derivatives of `f i` are bounded by `Λ ∑ l, ‖f (l :: i)‖`, the sum over the
  letters `l`.
-/

/-! ## Packing bounds and sums over separated points -/

/-! ## Sobolev trace inequality on an interval and at the corner of a cube -/

section SobolevChain

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.Fintype _root_.Measure _root_.MeasureTheory.Measure

/-- One-dimensional Sobolev trace inequality: let `g` take values in a real inner product space,
let `0 < ε ≤ 1`, and suppose that at every `t ∈ [0, ε]` it has a derivative of norm at most `b t`.
Then `‖g 0‖² ≤ ∫₀^ε (2/ε) (‖g t‖² + (b t)²) dt`. -/
lemma New.sobolev_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E}
    {b : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ t ∈ Icc 0 ε, ∃ c : E, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  -- The function `φ t = ‖g t‖ ^ 2 * (t - ε) / ε` goes from `-‖g 0‖ ^ 2` to `0`, so `‖g 0‖ ^ 2`
  -- is at most the length of the image of `[0, ε]`, hence at most `∫ |φ'|`.
  choose! g' hg' norm_g'_le using h_deriv
  let φ (t : ℝ) : ℝ := ‖g t‖ ^ 2 * (t - ε) * ε⁻¹
  let φ' (t : ℝ) : ℝ := (2 * inner ℝ (g t) (g' t) * (t - ε) + ‖g t‖ ^ 2 * 1) * ε⁻¹
  have φ_deriv (t : ℝ) (ht : t ∈ Icc 0 ε) : HasDerivWithinAt φ (φ' t) (Icc 0 ε) t :=
    (((hg' t ht).norm_sq.mul ((hasDerivAt_id t).sub_const ε)).mul_const ε⁻¹).hasDerivWithinAt
  have φ'_le (t : ℝ) (ht : t ∈ Icc 0 ε) : |φ' t| ≤ 2 / ε * (‖g t‖ ^ 2 + b t ^ 2) := by
    -- Cauchy–Schwarz and `|t - ε| ≤ ε ≤ 1` bound the numerator; then `(u + v)² ≤ 2 (u² + v²)`.
    have numerator_le :
        |2 * inner ℝ (g t) (g' t) * (t - ε) + ‖g t‖ ^ 2| ≤ (‖g t‖ + ‖g' t‖) ^ 2 :=
      calc _ ≤ 2 * |inner ℝ (g t) (g' t)| * |t - ε| + ‖g t‖ ^ 2 :=
            (abs_add_le ..).trans (by simp [abs_mul])
        _ ≤ 2 * (‖g t‖ * ‖g' t‖) * 1 + ‖g t‖ ^ 2 := by
          grw [abs_real_inner_le_norm, show |t - ε| ≤ 1 by grind]
        _ ≤ (‖g t‖ + ‖g' t‖) ^ 2 := by nlinarith [sq_nonneg ‖g' t‖]
    calc |φ' t| = |2 * inner ℝ (g t) (g' t) * (t - ε) + ‖g t‖ ^ 2| / ε := by
          simp [φ', abs_mul, abs_of_pos hε, div_eq_mul_inv]
      _ ≤ 2 * (‖g t‖ ^ 2 + b t ^ 2) / ε := by grw [numerator_le, add_sq_le, norm_g'_le t ht]
      _ = 2 / ε * (‖g t‖ ^ 2 + b t ^ 2) := by ring
  calc ‖g 0‖ₑ ^ 2 = volume (Icc (φ 0) (φ ε)) := by simp [φ, hε.ne']
    _ ≤ volume (φ '' Icc 0 ε) :=
      measure_mono (intermediate_value_Icc hε.le (HasDerivWithinAt.continuousOn φ_deriv))
    _ ≤ ∫⁻ t in Icc 0 ε, .ofReal |φ' t| := by
      simpa using addHaar_image_le_lintegral_abs_det_fderiv volume measurableSet_Icc φ_deriv
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun t ht ↦ ofReal_mono (φ'_le t ht)

/-- The trace inequality integrated over a parameter `ω` with a measure `σ`: let `g t ω` and the
`h l t ω`, for `l` in a finite type `L`, take values in `ℂ ^ I` and be measurable in `(t, ω)`, let
`0 < ε ≤ 1`, and suppose that, for almost all `ω`, the function `t ↦ g t ω` has at every point `t`
of `[0, ε]` a derivative of norm at most `Λ ∑ l, ‖h l t ω‖`. Then
`∫ ‖g 0 ω‖² dω ≤ ∫₀^ε (2/ε) (∫ ‖g t ω‖² dω + |L| Λ² ∑ l, ∫ ‖h l t ω‖² dω) dt`. -/
lemma New.lintegral_sobolev_trace {Ω I L : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] {g : ℝ → Ω → EuclideanSpace ℂ I}
    {h : L → ℝ → Ω → EuclideanSpace ℂ I} (hg : Measurable ↿g) (hh : ∀ l : L, Measurable ↿(h l))
    {ε Λ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ t ∈ Icc 0 ε, ∃ c : EuclideanSpace ℂ I,
      HasDerivAt (fun s : ℝ ↦ g s ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖h l t ω‖) :
    ∫⁻ ω : Ω, ‖g 0 ω‖ₑ ^ 2 ∂σ ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε) *
      (∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ +
        ENNReal.ofReal (card L * Λ ^ 2) * ∑ l : L, ∫⁻ ω : Ω, ‖h l t ω‖ₑ ^ 2 ∂σ) := by
  have g_meas (t : ℝ) : Measurable (g t) := hg.comp measurable_prodMk_left
  have h_meas (l : L) (t : ℝ) : Measurable (h l t) := (hh l).comp measurable_prodMk_left
  calc ∫⁻ ω : Ω, ‖g 0 ω‖ₑ ^ 2 ∂σ
    _ ≤ ∫⁻ ω, (∫⁻ t in Icc 0 ε,
        .ofReal (2 / ε * (‖g t ω‖ ^ 2 + (∑ l, Λ * ‖h l t ω‖) ^ 2))) ∂σ :=
      lintegral_mono_ae (h_deriv.mono fun ω hω ↦ sobolev_trace hε hε_le hω)
    _ ≤ ∫⁻ t in Icc 0 ε, (∫⁻ ω,
        .ofReal (2 / ε * (‖g t ω‖ ^ 2 + card L * ∑ l, (Λ * ‖h l t ω‖) ^ 2)) ∂σ) := by
      grw [lintegral_lintegral_swap (by fun_prop), sq_sum_le_card_mul_sum_sq, Finset.card_univ]
    _ = _ := by
      -- Distribute the integral over `ω` over the sums.
      simp (disch := intros; first | positivity | fun_prop) [mul_pow, lintegral_finsetSum,
        ofReal_add, ofReal_sum_of_nonneg, Finset.mul_sum, mul_assoc]

/-- Sobolev trace at the corner of a cube. Let `D` and `L` be finite types and, for every word
(list) `i` in the alphabet `L`, let `f i x ω` be measurable in `x ∈ ℝ ^ D` and a parameter `ω`.
Let `0 < ε ≤ 1`. Assume that for almost all `ω` every partial derivative of `f i` on the cube
`[0, ε] ^ D` exists and has norm at most `Λ ∑ l, ‖f (l :: i)‖` (here `update x d t` is the point
`x` with its coordinate `d` changed to `t`), and that the integral of `‖f i‖²` over the cube and
`ω` is at most `K` for all words `i` of length at most `|D|`. Then, for the empty word `[]`,
`∫ ‖f [] 0 ω‖² dω ≤ (2 (1 + (|L| Λ)²) / ε) ^ |D| * K`. -/
lemma New.sobolev_trace_cube {Ω I L D : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → EuclideanSpace ℂ I) (h_meas : ∀ i : List L, Measurable ↿(f i))
    {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L) (d : D) (x : D → ℝ) (t : ℝ),
      update x d t ∈ Icc 0 (fun _ : D ↦ ε) →
      ∃ f' : EuclideanSpace ℂ I,
        HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    (h_cube : ∀ i : List L, i.length ≤ card D →
      ∫⁻ x : D → ℝ in Icc 0 fun _ : D ↦ ε, ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] 0 ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  -- Remove the variable coordinates one at a time: induction on the set `s` of coordinates
  -- integrated over, the others being `0`. Each coordinate costs the factor `c` by
  -- `New.lintegral_sobolev_trace`.
  set c : ℝ := 2 / ε * (1 + (card L * Λ) ^ 2)
  let normSq (i : List L) (x : D → ℝ) : ℝ≥0∞ := ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ
  let μ (_ : D) : Measure ℝ := volume.restrict (Icc 0 ε)
  have normSq_meas (i : List L) : Measurable (normSq i) := by fun_prop
  let bound (i : List L) (d : D) (x : D → ℝ) : ℝ≥0∞ := ∫⁻ t, .ofReal (2 / ε) *
    (normSq i (update x d t) +
      .ofReal (card L * Λ ^ 2) * ∑ l, normSq (l :: i) (update x d t)) ∂μ d
  -- The trace inequality for the slice of `f i` through `x` in the direction `d`.
  have trace (i : List L) (d : D) (x : D → ℝ) (hx : x ∈ Icc 0 fun _ : D ↦ ε) (hxd : x d = 0) :
      normSq i x ≤ bound i d x := by
    have in_cube (t : ℝ) (ht : t ∈ Icc 0 ε) : update x d t ∈ Icc 0 fun _ : D ↦ ε :=
      ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hx.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hx.2 j⟩⟩
    have h_zero : update x d 0 = x := update_eq_self_iff.2 hxd.symm
    simpa [normSq, bound, μ, h_zero] using lintegral_sobolev_trace
      (g := fun t ↦ f i (update x d t)) (h := fun l t ↦ f (l :: i) (update x d t))
      (by fun_prop) (fun l ↦ by fun_prop) hε hε_le
      (h_deriv.mono fun ω hω t ht ↦ hω i d x t (in_cube t ht))
  -- `(∫⋯∫⁻_s, normSq i ∂μ) 0` integrates `normSq i` over the coordinates in `s`, the others
  -- being `0`.
  suffices h_induction : ∀ (s : Finset D) (M : ℝ≥0∞),
      (∀ i : List L, i.length ≤ s.card → (∫⋯∫⁻_s, normSq i ∂μ) 0 ≤ M) →
      normSq [] 0 ≤ .ofReal (c ^ s.card) * M by
    simp_rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0] at h_cube
    exact h_induction .univ K h_cube
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert d s hd_notMem ih =>
    intro M hM
    rw [s.card_insert_of_notMem hd_notMem] at hM ⊢
    rw [pow_succ, ofReal_mul (by positivity), mul_assoc]
    -- Apply the induction hypothesis with `c * M` in place of `M`; `hM` covers both `i` and the
    -- longer words `l :: i`.
    refine ih _ fun i hi ↦ ?_
    simp_rw [lmarginal_insert' _ (normSq_meas _) hd_notMem] at hM
    have slice_meas (j : List L) :
        Measurable fun y : s → ℝ ↦ ∫⁻ t, normSq j (update (updateFinset 0 s y) d t) ∂μ d :=
      ((normSq_meas j).comp measurable_update').lintegral_prod_right'.comp measurable_updateFinset
    calc (∫⋯∫⁻_s, normSq i ∂μ) 0
      _ ≤ (∫⋯∫⁻_s, bound i d ∂μ) 0 := by
        simp_rw [lmarginal, μ, ← restrict_pi_pi]
        refine setLIntegral_mono' (by measurability) fun y hy ↦ trace i d _ ?_ ?_
        · simp only [← pi_univ_Icc, mem_univ_pi] at hy ⊢
          intro j
          by_cases hj : j ∈ s <;> simp_all [updateFinset, hε.le]
        · simp [updateFinset, hd_notMem]
      _ = .ofReal (2 / ε) * ((∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq i (update x d t) ∂μ d) ∂μ) 0 +
          .ofReal (card L * Λ ^ 2) *
            ∑ l, (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq (l :: i) (update x d t) ∂μ d) ∂μ) 0) := by
        simp (disch := intros; fun_prop) only [bound, lmarginal, lintegral_const_mul,
          lintegral_add_left, lintegral_finsetSum]
      _ ≤ .ofReal (2 / ε) * (M + .ofReal (card L * Λ ^ 2) * ∑ l : L, M) := by
        gcongr with l
        · exact hM i (by lia)
        · exact hM (l :: i) (by simpa)
      _ = .ofReal c * M := by simp (disch := positivity) [c, ofReal_add, ofReal_mul, mul_pow]; ring

end SobolevChain
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.GramSection
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁

For `γ` in the unitary group `New.Shape.G₁`, let `Z(γ) = New.realFrameGram γ = Fᴴ J₁ γ F` be the
matrix of products of the frame `F = (e₁, …, e_ϱ, z)` with its translate by `γ`. Let
`Ω = New.Shape.openCell` be the open set of invertible `Z` for which `ξ(Z) = invCorner Z`, the last
diagonal entry of `Z⁻¹`, has absolute value less than `1`. The file writes down an explicit matrix
`γ_Z` for `Z ∈ Ω` and proves that it is real differentiable with polynomial bounds.

## Main definitions and results

* `New.RealPlace.sectionMatrix`: a matrix in two variables `Z`, `W`, equal to `γ_Z` at `W = Zᴴ`.
* `New.RealPlace.differentiableAt_sectionMatrix`,
  `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le`: the matrix is real differentiable in
  `Z`, with polynomial bounds for it and its derivative.
  `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` asks for bounds at the point `Z` only.
* `New.RealPlace.gramSection`: on `Ω` the matrix is an isometry of `J₁`
  (`New.RealPlace.sectionMatrix_isometry`), so it is the matrix of an
  element `γ_Z` of `G₁` (`New.RealPlace.coe_gramSection`).
* `New.RealPlace.measurable_gramSection`: the section is measurable.
* `New.RealPlace.realFrameGram_gramSection`: `Z(γ_Z) = Z` for `Z ∈ Ω`.
* `New.RealPlace.exists_eq_mul_gramSection_mul`: by Witt's theorem, `Z(γ) = Z ∈ Ω` determines `γ` up
  to factors `unipotentOf q * embedH k`, which fix the frame, on both sides.

Notions from other files:
* `New.Shape.BesselIndex`: the index set of the basis `e₁, …, e_ϱ`, `x_k` (`k ∈ κ`), `z`,
  `e*₁, …, e*_ϱ`; `k₀ = New.Shape.k₀` is a distinguished index in `κ`.
* `New.Shape.J₁`: the Gram matrix of the hermitian form defining `G₁`, with `ϱ` hyperbolic pairs
  `e_a, e*_a`, the identity on the span `X₀` of the `x_k` (`k ∈ κ`), and `h(z, z) = -1`.
* `New.Shape.frameCols`, `New.Shape.dualFrameCols`: the matrices `F` and `F'` whose columns are the
  basis vectors `(e₁, …, e_ϱ, z)` and `(e*₁, …, e*_ϱ, x_{k₀})`.
* `New.Shape.FrameMatrix`: the complex `(ϱ+1) × (ϱ+1)` matrices; `New.Shape.top` is the last index.
-/

noncomputable section

/-!
## The matrix γ_Z on Ω and bounds for it and its derivative

The matrices have a second argument `W`, and `γ_Z` is the value at `W = Zᴴ`. Norms of matrices are
`L²` operator norms.
-/

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin _root_.Metric _root_.Real _root_.Complex _root_.Function.Complex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Shape

variable {𝔰 : Shape}

/-! ### The open set `Ω` -/

lemma conjTranspose_mem_openCell_iff {Z : 𝔰.FrameMatrix} : Zᴴ ∈ 𝔰.openCell ↔ Z ∈ 𝔰.openCell := by
  simp [mem_openCell, invCorner_conjTranspose]

/-- For invertible `Z`, the number `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`, with `D_ϱ` the
leading minor of order `ϱ`) equals `|det Z|² ν(Z)²`. -/
lemma gramDiscReal_eq_norm_det_sq_mul {Z : 𝔰.FrameMatrix} (hdet : det Z ≠ 0) :
    gramDiscReal Z = ‖det Z‖ ^ 2 * oneSubNormSqInvCorner Z := by
  have h_minor : leadingMinor Z 𝔰.top.castSucc = (Z.submatrix castSucc castSucc).det := rfl
  -- Cramer's rule
  have h_corner : invCorner Z = (Z.submatrix castSucc castSucc).det / det Z := by
    simp [invCorner, Z.inv_def, adjugate_fin_succ_eq_det_submatrix, div_eq_inv_mul]
  simp [gramDiscReal, frameDisc, oneSubNormSqInvCorner, h_minor, h_corner, mul_conj', ← ofReal_pow,
    field]

/-- The set Ω (`openCell`: `Z` invertible and the last diagonal entry of `Z⁻¹` of absolute value
less than `1`) is the set where `𝗀(Z) = |det Z|² - |D_ϱ|²` (`gramDiscReal`) is positive, with `D_ϱ`
the leading minor of order `ϱ`. -/
lemma mem_openCell_iff {Z : 𝔰.FrameMatrix} : Z ∈ 𝔰.openCell ↔ 0 < gramDiscReal Z := by
  by_cases hdet : Z.det = 0
  · simp [mem_openCell, gramDiscReal, frameDisc, hdet, mul_conj', ← ofReal_pow]
  · rw [gramDiscReal_eq_norm_det_sq_mul hdet, mul_pos_iff_of_pos_left (by positivity)]
    simp [mem_openCell, oneSubNormSqInvCorner, hdet]

lemma isOpen_openCell : IsOpen 𝔰.openCell := by
  rw [show 𝔰.openCell = gramDiscReal ⁻¹' Set.Ioi 0 from Set.ext fun _ ↦ mem_openCell_iff]
  exact isOpen_Ioi.preimage continuous_gramDiscReal

/-! ### Differentiability -/

/-- For `Z`, `W` in Ω the number `1 - ξ(Z) ξ(W)` lies in the slit plane. Here `ξ` is `invCorner`,
the last diagonal entry of the inverse. -/
lemma one_sub_invCorner_mul_mem_slitPlane {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : 1 - invCorner Z * invCorner W ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  grw [norm_neg, norm_mul, (mem_openCell.1 hW).2.le, mul_one, (mem_openCell.1 hZ).2]

lemma differentiable_diagLast_apply (i j : Fin (𝔰.ϱ + 1)) :
    Differentiable ℂ fun x : ℂ ↦ diagLast (𝔰 := 𝔰) x i j := by
  revert i j
  simp [diagonal, eq_comm, diagLast, forall_fin_succ']

/-- The matrix `sectionMatrix Z W` is holomorphic in `(Z, W)` on `Ω × Ω`, where `Ω` is
`𝔰.openCell`. -/
lemma differentiableAt_sectionMatrix_uncurry {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : DifferentiableAt ℂ (uncurry sectionMatrix) (Z, W) := by
  -- Each entry is a polynomial in the entries of `Z`, `Z⁻¹`, `W⁻¹`, `diagLast s`, `diagLast s⁻¹`,
  -- where `s` is the square root of `1 - invCorner Z * invCorner W`.
  have hZ_unit : IsUnit Z := by simp [isUnit_iff_isUnit_det, (mem_openCell.1 hZ).1]
  have hW_unit : IsUnit W := by simp [isUnit_iff_isUnit_det, (mem_openCell.1 hW).1]
  have h_slit := one_sub_invCorner_mul_mem_slitPlane hZ hW
  have hs_ne : (1 - invCorner Z * invCorner W).sqrt ≠ 0 := by
    simp [Complex.sqrt, slitPlane_ne_zero h_slit]
  have h_diag := differentiable_diagLast_apply (𝔰 := 𝔰)
  refine differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦ ?_
  simp only [uncurry_def, sectionMatrix, sectionFrame, sectionCoeff, invCorner,
    nonsing_inv_eq_ringInverse, mul_apply, Matrix.add_apply, Matrix.sub_apply] at h_slit hs_ne ⊢
  fun_prop (disch := assumption)

/-- The matrix `sectionMatrix Y Yᴴ` of the section γ_Y (`gramSection`) is a real differentiable
function of `Y` at every point `Z` of Ω (`openCell`). -/
lemma differentiableAt_sectionMatrix {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    DifferentiableAt ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z := by
  -- Restrict the holomorphic map of two variables to the real subspace `W = Zᴴ`.
  exact ((differentiableAt_sectionMatrix_uncurry hZ
    (conjTranspose_mem_openCell_iff.2 hZ)).restrictScalars ℝ).comp Z
    (f := fun Y : 𝔰.FrameMatrix ↦ (Y, star Y)) (by fun_prop)

/-! ### Bounds -/

lemma norm_complex_sqrt_eq_sqrt_norm (z : ℂ) : ‖z.sqrt‖ = √‖z‖ := by
  simp [norm_cpow_of_imp, sqrt_eq_rpow, Complex.sqrt]

lemma norm_diagLast_le (s : ℂ) : ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖ := by
  simp [pi_norm_le_iff_of_nonempty, diagLast, forall_fin_succ']

/-- If `‖Z⁻¹‖ ≤ P` and `‖W⁻¹‖ ≤ P` (operator norms), then `‖sectionCoeff Z W‖ ≤ 2 + 8 P²`. Here
`sectionCoeff Z W` is the matrix with last row `(0, …, 0, -1)` and other entries
`-(W⁻¹)_{a,last} (Z⁻¹)_{last,b}`, halved unless `b` is last. -/
lemma norm_sectionCoeff_le {Z W : 𝔰.FrameMatrix} {P : ℝ} (hZ : ‖Z⁻¹‖ ≤ P) (hW : ‖W⁻¹‖ ≤ P) :
    ‖sectionCoeff Z W‖ ≤ 2 + 8 * P ^ 2 := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hZ
  have h_head : ‖(diagLast 0 - 1 : 𝔰.FrameMatrix)‖ ≤ 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  have h_half : ‖(1 - diagLast 2⁻¹ : 𝔰.FrameMatrix)‖ ≤ 5 / 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  calc _ ≤ 2 + (1 + ‖(0 : ℂ)‖) * P * (5 / 2) * P * (1 + ‖(2 : ℂ)‖) := by
        grw [sectionCoeff, norm_sub_le, h_head, norm_mul₃_le, norm_mul₃_le, hW, h_half, hZ,
          norm_diagLast_le, norm_diagLast_le]
    _ = 2 + 15 / 2 * P ^ 2 := by
        simp only [norm_zero, Complex.norm_ofNat]
        ring
    _ ≤ 2 + 8 * P ^ 2 := by linarith [sq_nonneg P]

/-- For `Z`, `W` in Ω the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s| ≤ 2`.
Here `ξ` is `invCorner`, the last diagonal entry of the inverse. -/
lemma norm_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : ‖(1 - invCorner Z * invCorner W).sqrt‖ ≤ 2 := by
  rw [norm_complex_sqrt_eq_sqrt_norm, sqrt_le_left zero_le_two]
  grw [norm_sub_le, norm_mul, (mem_openCell.1 hZ).2, (mem_openCell.1 hW).2]
  norm_num

/-- For `Z`, `W` in Ω, the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s⁻¹| ≤ 2 / ν(Z)`. -/
lemma norm_inv_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) :
    ‖(1 - invCorner Z * invCorner W).sqrt⁻¹‖ ≤ 2 * (√(oneSubNormSqInvCorner Z))⁻¹ := by
  have h_lower : oneSubNormSqInvCorner Z / 2 ^ 2 ≤ ‖1 - invCorner Z * invCorner W‖ := by
    grw [← norm_sub_norm_le, norm_mul, (mem_openCell.1 hW).2, norm_one, oneSubNormSqInvCorner]
    nlinarith [(mem_openCell.1 hZ).2]
  have hν_pos : 0 < oneSubNormSqInvCorner Z := oneSubNormSqInvCorner_pos hZ
  grw [norm_inv, norm_complex_sqrt_eq_sqrt_norm, ← h_lower]
  simp [div_eq_mul_inv]

/-- Let `P ≥ 8`. Let Ω = `𝔰.openCell` be the matrices that are invertible and whose inverse has last
diagonal entry of absolute value below 1. Let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at
most `P` (`IsBoundedInCell`). Let `W` lie in Ω with `‖W⁻¹‖ ≤ P`. Then `sectionMatrix Z W` has
operator norm at most `P ^ 12`. -/
lemma norm_sectionMatrix_le_pow {Z W : 𝔰.FrameMatrix} {P : ℝ} (hP : 8 ≤ P)
    (hZ : IsBoundedInCell Z P) (hW : W ∈ 𝔰.openCell) (hW_inv : ‖W⁻¹‖ ≤ P) :
    ‖sectionMatrix Z W‖ ≤ P ^ 12 := by
  have hF : ‖𝔰.frameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  have hF' : ‖𝔰.dualFrameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  set s : ℂ := (1 - invCorner Z * invCorner W).sqrt
  have hs : ‖s‖ ≤ 2 := norm_sqrt_one_sub_invCorner_mul_le hZ.mem_openCell hW
  have hs_inv : ‖s⁻¹‖ ≤ 2 * P := (norm_inv_sqrt_one_sub_invCorner_mul_le hZ.mem_openCell hW).trans
    (by grw [hZ.inv_sqrt_oneSubNormSqInvCorner_le])
  have h_frame : ‖sectionFrame Z W‖ ≤ (5 + 8 * P ^ 2) * P := by
    grw [sectionFrame, l2_opNorm_mul, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, hF, hF',
      norm_sectionCoeff_le hZ.norm_inv_le hW_inv, norm_diagLast_le, hs, hZ.norm_le]
    linarith
  have h_dual : ‖(𝔰.frameCols * W⁻¹ - sectionFrame Z W * sectionCoeff W Z) *
      diagLast (𝔰 := 𝔰) s⁻¹‖ ≤ (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
    grw [l2_opNorm_mul, norm_sub_le, l2_opNorm_mul, l2_opNorm_mul, h_frame, hF,
      norm_sectionCoeff_le hW_inv hZ.norm_inv_le, hW_inv, norm_diagLast_le, hs_inv, one_mul]
  calc _ ≤ 3 + (5 + 8 * P ^ 2) * P + (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
        grw [sectionMatrix, norm_add_le, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, norm_sub_le,
          norm_sub_le, h_dual, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, h_frame, hF, hF,
          hF', hF', norm_one]
        linarith
    _ ≤ P ^ 12 := by
      -- In `t = P - 8 ≥ 0` the difference has nonnegative coefficients.
      obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ 8 + t = P := exists_nonneg_add_of_le hP
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- Let `P ≥ 8` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `P`
(`IsBoundedInCell`). Then the matrix `sectionMatrix Z Zᴴ` of γ_Z has operator norm at most
`P ^ 12`. -/
lemma IsBoundedInCell.norm_sectionMatrix_le_pow {Z : 𝔰.FrameMatrix} {P : ℝ}
    (hZ : IsBoundedInCell Z P) (hP : 8 ≤ P) : ‖sectionMatrix Z Zᴴ‖ ≤ P ^ 12 := by
  refine RealPlace.norm_sectionMatrix_le_pow hP hZ
    (conjTranspose_mem_openCell_iff.2 hZ.mem_openCell) ?_
  simpa [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using hZ.norm_inv_le

/-- Let r > 0 and P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖ and 1/ν(y) at most P
(`IsBoundedInCell`). Then the real derivative at Z of the matrix `sectionMatrix Y Yᴴ` of γ_Y has
norm at most 2P¹²/r. -/
lemma norm_fderiv_sectionMatrix_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r) (hP : 8 ≤ P)
    (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r := by
  -- With an independent variable `w` for `xᴴ` the matrix is holomorphic in `(x, w)` and bounded by
  -- `P ^ 12` on the ball about `(Z, Zᴴ)`; the Schwarz lemma then bounds the derivative.
  have h_pair : ∀ p ∈ ball (Z, Zᴴ) r,
      DifferentiableAt ℂ (uncurry sectionMatrix) p ∧ ‖uncurry sectionMatrix p‖ ≤ P ^ 12 := by
    rintro ⟨x, w⟩ hp
    obtain ⟨hx, hw⟩ : x ∈ ball Z r ∧ wᴴ ∈ ball Z r := by
      -- Taking adjoints preserves the distance from `w` to `Zᴴ`.
      simpa [dist_eq_norm, ← l2_opNorm_conjTranspose (w - Zᴴ)] using hp
    have hw_mem : w ∈ 𝔰.openCell := conjTranspose_mem_openCell_iff.1 (hball wᴴ hw).mem_openCell
    have hw_inv : ‖w⁻¹‖ ≤ P := by
      simpa [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using (hball wᴴ hw).norm_inv_le
    exact ⟨differentiableAt_sectionMatrix_uncurry (hball x hx).mem_openCell hw_mem,
      norm_sectionMatrix_le_pow hP (hball x hx) hw_mem hw_inv⟩
  choose h_hol h_bound using h_pair
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [ball_mem_nhds Z hr] with y hy
  show ‖sectionMatrix y yᴴ - sectionMatrix Z Zᴴ‖ ≤ 2 * P ^ 12 / r * ‖y - Z‖
  have hy_pair : (y, yᴴ) ∈ ball (Z, Zᴴ) r := by
    simpa [← conjTranspose_sub, dist_eq_norm, l2_opNorm_conjTranspose] using hy
  simpa [← conjTranspose_sub, l2_opNorm_conjTranspose] using norm_sub_le_of_holomorphic_bdd
    (fun p hp ↦ (h_hol p hp).differentiableWithinAt) h_bound hy_pair

/-- Let `r > 0` and `P ≥ 8`. Suppose every `y` in `ball Z r` satisfies `IsBoundedInCell y P`: `y`
lies in Ω, meaning `y` is invertible and the last diagonal entry ξ(y) of y⁻¹ has modulus < 1, and
‖y⁻¹‖, ‖y‖ and 1/ν(y) are at most P. Then `sectionMatrix Z Zᴴ`, the matrix of the section γ_Z ∈ G₁,
has operator norm at most P¹². The real derivative of `Y ↦ sectionMatrix Y Yᴴ` at `Z` has norm at
most 2P¹²/r. -/
lemma norm_sectionMatrix_le_and_norm_fderiv_le {Z : 𝔰.FrameMatrix} {P r : ℝ} (hr : 0 < r)
    (hP : 8 ≤ P) (hball : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
    ‖sectionMatrix Z Zᴴ‖ ≤ P ^ 12 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ 2 * P ^ 12 / r :=
  ⟨(hball Z (mem_ball_self hr)).norm_sectionMatrix_le_pow hP,
    norm_fderiv_sectionMatrix_le hr hP hball⟩

section Perturbation

/-- Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then a matrix `Y` within `T ^ (-6)` of `Z` is invertible, `‖Y⁻¹‖ ≤ 2 T`, and
`Y⁻¹` is within `2 T ^ (-4)` of `Z⁻¹`. -/
lemma IsBoundedInCell.isUnit_det_and_norm_inv_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsUnit Y.det ∧ ‖Y⁻¹‖ ≤ 2 * T ∧ ‖Y⁻¹ - Z⁻¹‖ ≤ 2 * T⁻¹ ^ 4 := by
  -- `Y = Z (1 + Z⁻¹ (Y - Z))` is invertible, and `Y⁻¹ - Z⁻¹ = Y⁻¹ (Z - Y) Z⁻¹` is small.
  rw [mem_ball_iff_norm] at hY
  have hZ_unit : IsUnit Z.det := (RealPlace.mem_openCell.1 hZ.mem_openCell).1.isUnit
  have h_small : T * (T ^ 6)⁻¹ ≤ 2⁻¹ := by
    grw [show T * (T ^ 6)⁻¹ = (T ^ 5)⁻¹ by field, ← hT]
    norm_num
  have hY_unit : IsUnit Y.det := by
    have h_lt : ‖-(Z⁻¹ * (Y - Z))‖ < 1 := by
      grw [norm_neg, norm_mul_le, hZ.norm_inv_le, hY, h_small]
      norm_num
    rw [show Y = Z * (1 - -(Z⁻¹ * (Y - Z))) by
      simp [Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ hZ_unit], det_mul]
    exact hZ_unit.mul ((isUnit_iff_isUnit_det _).1 (Units.oneSub _ h_lt).isUnit)
  have h_diff : ‖Y⁻¹ - Z⁻¹‖ ≤ ‖Y⁻¹‖ * (T * (T ^ 6)⁻¹) := by
    have h_eq : Y⁻¹ - Z⁻¹ = Y⁻¹ * -((Y - Z) * Z⁻¹) := by
      simp [sub_mul, mul_sub, mul_nonsing_inv _ hZ_unit, nonsing_inv_mul_cancel_left _ _ hY_unit]
    grw [h_eq, norm_mul_le, norm_neg, norm_mul_le, hY, hZ.norm_inv_le, mul_comm T]
  have hY_inv : ‖Y⁻¹‖ ≤ 2 * T := by
    grw [h_small] at h_diff
    linarith [norm_le_insert' Y⁻¹ Z⁻¹, hZ.norm_inv_le]
  refine ⟨hY_unit, hY_inv, ?_⟩
  grw [h_diff, hY_inv, show 2 * T * (T * (T ^ 6)⁻¹) = 2 * T⁻¹ ^ 4 by field]

/-- If `T > 0` and `Z` lies in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T` (`IsBoundedInCell`),
then `ν(Z)² = oneSubNormSqInvCorner Z` is at least `T ^ (-2)`. -/
lemma IsBoundedInCell.inv_sq_le_oneSubNormSqInvCorner {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 0 < T) : T⁻¹ ^ 2 ≤ oneSubNormSqInvCorner Z :=
  (le_sqrt' (by positivity)).1
    (inv_le_of_inv_le₀ (sqrt_pos.2 (oneSubNormSqInvCorner_pos hZ.mem_openCell))
      hZ.inv_sqrt_oneSubNormSqInvCorner_le)

/-- Write `ν(Z)² = 1 - |ξ(Z)|²` (`oneSubNormSqInvCorner`), with `ξ(Z)` the last diagonal entry of
`Z⁻¹`. Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then `(1 - 8 / T ^ 2) ν(Z)² ≤ ν(Y)²` for `Y` within `T ^ (-6)` of `Z`. -/
lemma IsBoundedInCell.mul_oneSubNormSqInvCorner_le {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    (1 - 8 * T⁻¹ ^ 2) * oneSubNormSqInvCorner Z ≤ oneSubNormSqInvCorner Y := by
  -- The corner entry moves by at most `2 / T ^ 4`, while `oneSubNormSqInvCorner Z ≥ 1 / T ^ 2`.
  obtain ⟨-, -, h_diff⟩ := hZ.isUnit_det_and_norm_inv_le hT hY
  have h_corner : ‖invCorner Y‖ ≤ ‖invCorner Z‖ + 2 * T⁻¹ ^ 4 := by
    grw [norm_le_insert' (invCorner Y) (invCorner Z), ← h_diff]
    exact add_le_add_right (norm_apply_le_l2_opNorm (A := Y⁻¹ - Z⁻¹) 𝔰.top 𝔰.top) _
  have h_sq : ‖invCorner Y‖ ^ 2 ≤ ‖invCorner Z‖ ^ 2 + 8 * T⁻¹ ^ 4 := by
    have h_pow_le : T⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    grw [h_corner]
    nlinarith [(RealPlace.mem_openCell.1 hZ.mem_openCell).2, show 0 ≤ T⁻¹ ^ 4 by positivity]
  have h_lower : T⁻¹ ^ 2 ≤ oneSubNormSqInvCorner Z :=
    hZ.inv_sq_le_oneSubNormSqInvCorner (by linarith)
  simp only [oneSubNormSqInvCorner] at h_lower ⊢
  nlinarith

/-- Let `T ≥ 4` and let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T`
(`IsBoundedInCell`). Then every `Y` within `T ^ (-6)` of `Z` lies in Ω and satisfies the same bounds
with `2 T` in place of `T`. -/
lemma IsBoundedInCell.of_mem_ball {Z : 𝔰.FrameMatrix} {T : ℝ} {Y : 𝔰.FrameMatrix}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) (hY : Y ∈ ball Z (T ^ 6)⁻¹) :
    IsBoundedInCell Y (2 * T) := by
  obtain ⟨hY_unit, hY_inv, -⟩ := hZ.isUnit_det_and_norm_inv_le hT hY
  have hνY_lower : ((2 * T)⁻¹) ^ 2 ≤ oneSubNormSqInvCorner Y := by
    have h_inv : T⁻¹ ^ 2 ≤ 4⁻¹ ^ 2 := by gcongr
    calc ((2 * T)⁻¹) ^ 2 = 4⁻¹ * T⁻¹ ^ 2 := by ring
      _ ≤ (1 - 8 * T⁻¹ ^ 2) * oneSubNormSqInvCorner Z := by
        nlinarith [hZ.inv_sq_le_oneSubNormSqInvCorner (by linarith), sq_nonneg T⁻¹]
      _ ≤ oneSubNormSqInvCorner Y := hZ.mul_oneSubNormSqInvCorner_le hT hY
  have h_norm : ‖Y‖ ≤ 2 * T := by
    have h_radius : (T ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith [norm_le_insert' Y Z, hZ.norm_le, mem_ball_iff_norm.1 hY]
  have hνY_pos : 0 < oneSubNormSqInvCorner Y := hνY_lower.trans_lt' (by positivity)
  exact ⟨⟨hY_unit.ne_zero, by simpa [oneSubNormSqInvCorner] using hνY_pos⟩, hY_inv, h_norm,
    inv_le_of_inv_le₀ (by positivity) ((le_sqrt' (by positivity)).2 hνY_lower)⟩

end Perturbation

/-- Let `T ≥ 4` and let `𝔰` be a shape (ϱ, κ, k₀). Let `Z` be a complex `(ϱ+1) × (ϱ+1)` matrix in Ω,
with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at most `T` (`IsBoundedInCell`). Then `sectionMatrix Z Zᴴ` has
operator norm at most `T ^ 18`, and its real derivative in `Z` has norm at most `T ^ 25`. -/
theorem IsBoundedInCell.norm_sectionMatrix_le {Z : 𝔰.FrameMatrix} {T : ℝ}
    (hZ : IsBoundedInCell Z T) (hT : 4 ≤ T) :
    ‖sectionMatrix Z Zᴴ‖ ≤ T ^ 18 ∧
      ‖fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ sectionMatrix Y Yᴴ) Z‖ ≤ T ^ 25 := by
  obtain ⟨h_value, h_deriv⟩ :=
    RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le (by positivity) (by linarith) fun Y hY ↦
      hZ.of_mem_ball hT hY
  have h_two : (2 * T) ^ 12 ≤ T ^ 18 :=
    calc (2 * T) ^ 12 = 4 ^ 6 * T ^ 12 := by ring
      _ ≤ T ^ 6 * T ^ 12 := by gcongr
      _ = T ^ 18 := by ring
  refine ⟨h_value.trans h_two, h_deriv.trans ?_⟩
  calc 2 * (2 * T) ^ 12 / (T ^ 6)⁻¹ ≤ T * T ^ 18 * T ^ 6 := by
        grw [div_inv_eq_mul, h_two, show 2 ≤ T by linarith]
    _ = T ^ 25 := by ring

/-! ## The Gram section and double cosets over the open cell -/

open _root_.GRHReadable.New.IsHermitianInvolution

/-- The section `Z ↦ γ_Z` (`gramSection`), from the complex `(ϱ+1) × (ϱ+1)` matrices to the unitary
group `G₁` of the form `𝔰.J₁`, is measurable. Here `γ_Z` has the matrix `sectionMatrix Z Zᴴ` for `Z`
in the open set Ω (`openCell`) and is the identity off Ω. -/
@[fun_prop]
theorem measurable_gramSection : Measurable (gramSection : 𝔰.FrameMatrix → 𝔰.G₁) := by
  classical
  -- `sectionMatrix` is continuous on the open set `𝔰.openCell`; off it `gramSection` is constant.
  have h_cont : ContinuousOn (fun Z : 𝔰.FrameMatrix ↦ sectionMatrix Z Zᴴ) 𝔰.openCell := fun _ hZ ↦
    (differentiableAt_sectionMatrix hZ).continuousAt.continuousWithinAt
  have h_meas : Measurable fun Z : 𝔰.FrameMatrix ↦
    if Z ∈ 𝔰.openCell then sectionMatrix Z Zᴴ else 1 :=
    h_cont.measurable_piecewise continuousOn_const isOpen_openCell.measurableSet
  -- The σ-algebra of `𝔰.G₁` is the pullback of that of the matrices.
  exact .subtype_mk (measurable_comap_iff.2 h_meas)

/-- For `Z` in the open cell Ω (`𝔰.openCell`), the matrix of the section γ_Z = `gramSection Z` ∈ G₁
is the explicit matrix `sectionMatrix Z Zᴴ`. -/
theorem coe_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
      sectionMatrix Z Zᴴ :=
  ite_eq_left hZ

/-- Near each `Z` in Ω, the matrix of `γ_Y` agrees with `New.RealPlace.sectionMatrix Y Yᴴ`. -/
lemma gramSection_eventuallyEq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (fun Y : 𝔰.FrameMatrix ↦ ((gramSection Y : GL 𝔰.BesselIndex ℂ) :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) =ᶠ[nhds Z] fun Y : 𝔰.FrameMatrix ↦
        sectionMatrix Y Yᴴ :=
  .mono (isOpen_openCell.mem_nhds hZ) fun _ ↦ coe_gramSection

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.SobolevBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding bounds over G₁ and the L² bound at the section γ_Z via Sobolev

`New.Shape.G₁` is the complex unitary group of the shape `𝔰`, with index set
`New.Shape.BesselIndex`. `𝖴 = New.Shape.Form.besselU` is its Bessel unipotent group, and
`𝖴⁰ = New.Shape.Form.besselU0` is the subgroup of `𝖴` fixing the frame e₁, …, e_ϱ, z; their Haar
measures are `New.Shape.besselHaar` and `New.Shape.besselHaar₀`. An unfolding inequality bounds
suitable integrals over `G₁` by integrals over `𝖴∖G₁`. An `L²` bound on the quotient `𝖴∖G₁` for
convolutions, the hypothesis `New.RealPlace.HasSchurBound`, then gives an `L²` bound on a bounded
part of the orbit of the section `γ_Z = New.RealPlace.gramSection Z`, at the price of a power of a
size bound `P`.

## Main definitions and results

* `New.lintegral_mul_le_of_frameMatrix_le`: the unfolding bound on `G₁`.
* `New.RealPlace.HasDerivWords`: families that behave like iterated right derivatives on `G₁`.
* `New.RealPlace.lintegral_gramSection_integral_le`: the bound for the convolution at `γ_Z (u h)⁻¹`,
  integrated over `h ∈ U(κ)` and the `u ∈ 𝖴⁰` with `‖u‖ ≤ P ^ 20`. Sobolev's inequality on a small
  cube at `Z` (`New.sobolev_trace_cube`) replaces the value at `Z` by mean squares of derivatives,
  which are bounded by integrals over `𝖴∖G₁`.

Notions from other files:
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by `𝖴` and by the image of `U(κ)` under
  `New.RealPlace.embedH`.
* `New.besselQuotMeasure`: the measure on `G₁` that integrates a `𝖴`-invariant function over
  `𝖴∖G₁`.
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|², D_ϱ the leading principal minor of order
  ϱ. In the coordinates `γ_Z` Haar measure has density at least c_G 𝗀(Z)^{|κ|−1}, with
  c_G = `New.Shape.openCellConst` (`New.RealPlace.lintegral_gramSection_le`).
* `New.realFrameGram`: for y in `G₁`, the matrix of hermitian products of the frame vectors with
  their images under y; it sends `γ_Z` to Z when Z lies in the open cell Ω = `New.Shape.openCell`.
* `New.RealPlace.IsBoundedInCell Z P`: Z lies in Ω, and ‖Z⁻¹‖, ‖Z‖ and (1 − |ξ|²)^{−1/2} are at
  most P, where ξ is the last diagonal entry of Z⁻¹.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

/-!
## An unfolding bound over G₁ for suitable weights

`New.frameMatrix` is the block of a matrix on the frame; the entries of that block above the
diagonal are coordinates on 𝖴⁰∖𝖴.
-/

section SobolevCell

open _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Matrix.Norms.L2Operator _root_.Real

lemma New.Shape.mem_fixerBall {𝔰 : Shape} {R : ℝ}
    {ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0} :
    ω ∈ 𝔰.fixerBall R ↔ ‖(ω.2 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R :=
  Iff.rfl

lemma New.Shape.measurableSet_fixerBall (𝔰 : Shape) (R : ℝ) : MeasurableSet (𝔰.fixerBall R) :=
  measurableSet_le (by fun_prop) measurable_const

/-- The complex matrices of size `ϱ + 1` have real linear coordinates `e` such that `x ↦ Z + e x`
preserves Lebesgue measure and the operator norm of `e x` is at most `2 (ϱ + 1) ^ 2` times the
supremum norm of `x`. -/
lemma New.RealPlace.exists_real_coordinates {𝔰 : Shape} (Z : 𝔰.FrameMatrix) :
    ∃ e : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix,
      MeasurePreserving (fun x : 𝔰.FrameCoord → ℝ ↦ Z + e x) ∧
      ∀ x : 𝔰.FrameCoord → ℝ, ‖e x‖ ≤ 2 * (𝔰.ϱ + 1) ^ 2 * ‖x‖ := by
  let e : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix :=
    (basisOneI.smulTower (A := 𝔰.FrameMatrix)
      (stdBasis ℂ (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)))).equivFun.symm.toContinuousLinearEquiv
  have e_apply (x : 𝔰.FrameCoord → ℝ) (a b : Fin (𝔰.ϱ + 1)) :
      e x a b = x (0, a, b) + x (1, a, b) * I := by
    simp [e, ite_and, sum_prod_type, stdBasis_eq_single, Matrix.sum_apply, single_apply]
  -- The map `e` matches the sums of squares, so it matches the volumes.
  have h_vol : MeasurePreserving e := HasGaussianIntegral.measurePreserving e.toLinearEquiv
    fun x ↦ show ∑ a, ∑ b, ‖e x a b‖ ^ 2 = ∑ i, x i ^ 2 by
      simp [e_apply, sum_prod_type, ← sq, RCLike.norm_sq_eq_def, Finset.sum_add_distrib]
  refine ⟨e, h_vol.add_left volume Z, fun x ↦ ?_⟩
  have entry_le (a b : Fin (𝔰.ϱ + 1)) : ‖e x a b‖ ≤ 2 * ‖x‖ := by
    grw [e_apply, norm_add_le, norm_mul, norm_I, mul_one, norm_real, norm_real, norm_le_pi_norm,
      norm_le_pi_norm, two_mul]
  grw [l2_opNorm_le_of_apply entry_le, Fintype.card_fin, Nat.cast_succ]
  linarith

/-- Let `8 ≤ P` and let `p` be a curve of complex matrices of size `ϱ + 1` whose derivative at `t`
has operator norm at most `P ^ 2 / 4`. Let `Y = p t` be invertible with |ξ| < 1, ξ the last diagonal
entry of `Y⁻¹` (the open cell), and with ‖Y‖, ‖Y⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`
(`IsBoundedInCell`). If `‖k‖ ≤ P ^ 20`, then `g s = gramSection (p s) * k` is differentiable at `t`
and its logarithmic derivative `A = g⁻¹ g'` has norm at most `P ^ 85`. -/
lemma New.RealPlace.exists_hasDerivAt_gramSection_mul_norm_le {𝔰 : Shape} {P t : ℝ}
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix} (hP : 8 ≤ P) (hp : HasDerivAt p p' t)
    (hp' : 4 * ‖p'‖ ≤ P ^ 2) (h_cell : IsBoundedInCell (p t) P)
    {k : 𝔰.G₁} (hk : ‖(k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20) :
    ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
      HasDerivAt
        (fun s : ℝ ↦ ((gramSection (p s) * k : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((gramSection (p t) * k : 𝔰.G₁) * A) t ∧
      ‖A‖ ≤ P ^ 85 := by
  have hΩ : p t ∈ 𝔰.openCell := h_cell.mem_openCell
  let D : 𝔰.FrameMatrix →L[ℝ] Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
    fderiv ℝ (fun Z ↦ sectionMatrix Z Zᴴ) (p t)
  obtain ⟨sec_le, D_le⟩ : ‖sectionMatrix (p t) (p t)ᴴ‖ ≤ P ^ 18 ∧ ‖D‖ ≤ P ^ 25 :=
    h_cell.norm_sectionMatrix_le (by linarith)
  have fderiv_sec : HasFDerivAt (fun Z ↦ ↑(gramSection Z)) D (p t) :=
    (differentiableAt_sectionMatrix hΩ).hasFDerivAt.congr_of_eventuallyEq
      (gramSection_eventuallyEq hΩ)
  let g : 𝔰.G₁ := gramSection (p t) * k
  let g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := D p' * k
  have deriv_g : HasDerivAt (fun s ↦ ↑(gramSection (p s) * k)) g' t :=
    (fderiv_sec.comp_hasDerivAt t hp).mul_const _
  have norm_inv_g : ‖((g⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 18 * P ^ 20 := by
    grw [U.norm_inv, coe_mul, Units.val_mul, norm_mul_le, coe_gramSection hΩ, sec_le, hk]
  have speed_le : ‖p'‖ ≤ P ^ 2 := by linarith [norm_nonneg p']
  have norm_g' : ‖g'‖ ≤ P ^ 25 * P ^ 2 * P ^ 20 := by
    grw [norm_mul_le, hk, D.le_opNorm, D_le, speed_le]
  refine ⟨(g⁻¹ : 𝔰.G₁) * g', deriv_g.congr_deriv (Units.mul_inv_cancel_left _ _).symm, ?_⟩
  exact (norm_mul_le_of_le norm_inv_g norm_g').trans_eq (by ring)

/-- Let the family `V` satisfy `HasDerivWords V Λ`: along a curve in `G₁` with `γ' = γ X` and
`‖X‖ ≤ C`, the derivative of `V w ∘ γ` exists and has norm at most `Λ C ∑ l, ‖V (l :: w) γ‖`. Let
`P ≥ 8`, and let every `Y` within `P⁻⁶` of `Z` be invertible with |ξ| < 1 and with ‖Y‖, ‖Y⁻¹‖ and
(1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of `Y⁻¹` (`IsBoundedInCell`); then
`gramSection Y ∈ G₁` has `Y` as the matrix of hermitian products of the frame vectors e₁, …, e_ϱ, z
with their images. Along a curve `p` of matrices with constant derivative of operator norm at
most `P ^ 2 / 4`, at a time `t₀` with `p t₀` within `P⁻⁶` of `Z`, the function
`t ↦ V w (gramSection (p t) * k)` with `‖k‖ ≤ P ^ 20` is differentiable, with derivative of norm
at most `Λ P ^ 85` times the sum of the norms of the `V (l :: w)` at `gramSection (p t₀) * k`. -/
lemma New.RealPlace.HasDerivWords.exists_hasDerivAt_gramSection_mul {𝔰 : Shape} {I L : Type}
    [Fintype I] [Fintype L] {P Λ t₀ : ℝ} {V : List L → 𝔰.G₁ → EuclideanSpace ℂ I}
    (hV : HasDerivWords V Λ) (hP : 8 ≤ P) {Z : 𝔰.FrameMatrix}
    (h_cell : ∀ Y ∈ ball Z (P ^ 6)⁻¹, IsBoundedInCell Y P)
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix}
    (hp : ∀ t : ℝ, HasDerivAt p p' t) (hp' : 4 * ‖p'‖ ≤ P ^ 2) (ht₀ : p t₀ ∈ ball Z (P ^ 6)⁻¹)
    {k : 𝔰.G₁} (hk : ‖(k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20) (w : List L) :
    ∃ v : EuclideanSpace ℂ I,
      HasDerivAt (fun t : ℝ ↦ V w (gramSection (p t) * k)) v t₀ ∧
      ‖v‖ ≤ ∑ l : L, Λ * P ^ 85 * ‖V (l :: w) (gramSection (p t₀) * k)‖ := by
  let γ (t : ℝ) : 𝔰.G₁ := gramSection (p t) * k
  have log_deriv (t : ℝ) (ht : p t ∈ ball Z (P ^ 6)⁻¹) :
      ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
        HasDerivAt (fun s ↦ ↑(γ s)) (γ t * A) t ∧ ‖A‖ ≤ P ^ 85 :=
    exists_hasDerivAt_gramSection_mul_norm_le hP (hp t) hp' (h_cell _ ht) hk
  choose! X hX using log_deriv
  exact hV w γ X (P ^ 85) t₀ <|
    ((hp t₀).continuousAt.eventually_mem (isOpen_ball.mem_nhds ht₀)).mono hX

/-- The cost of one real coordinate: if `8 ≤ P` and `0 ≤ N Λ ≤ P ^ 44`, the factor
`2 (1 + (N Λ') ^ 2) / ε` of `sobolev_trace_cube` at `ε = P⁻⁸` and `Λ' = Λ P ^ 85`, times `2 P ^ 2`,
is at most `P ^ 275`. -/
lemma New.RealPlace.sobolev_const_mul_le_pow {P N Λ : ℝ} (hP : 8 ≤ P) (h_nonneg : 0 ≤ N * Λ)
    (h_le : N * Λ ≤ P ^ 44) :
    2 / (P ^ 8)⁻¹ * (1 + (N * (Λ * P ^ 85)) ^ 2) * (2 * P ^ 2) ≤ P ^ 275 := by
  have one_le : 1 ≤ P := by linarith
  calc
    _ = 4 * P ^ 10 * (1 + (N * Λ * P ^ 85) ^ 2) := by field
    _ ≤ 4 * P ^ 10 * (P ^ 258 + (P ^ 44 * P ^ 85) ^ 2) := by
      gcongr
      exact one_le_pow₀ one_le
    _ = 8 * P ^ 268 := by ring
    _ ≤ P ^ 275 := by grw [hP, ← pow_succ', pow_le_pow_right₀ one_le (by norm_num : 268 + 1 ≤ 275)]

/-- For `P ≥ 8 r`, where `r = 𝔰.r` is the size of the matrices in `G₁`, there are real coordinates
`x ↦ Z + e x` on the complex matrices of size `ϱ + 1`, preserving Lebesgue measure, in which the
coordinate vectors have operator norm at most `P ^ 2 / 4` and the cube of the `x` with all
coordinates in `[0, P⁻⁸]` lies within `P⁻⁶` of `Z`. -/
lemma New.RealPlace.exists_real_coordinates_mapsTo_ball {𝔰 : Shape} {P : ℝ} (hP : 8 * 𝔰.r ≤ P)
    (Z : 𝔰.FrameMatrix) :
    ∃ e : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix,
      MeasurePreserving (fun x : 𝔰.FrameCoord → ℝ ↦ Z + e x) ∧
      (∀ j : 𝔰.FrameCoord, 4 * ‖e (Pi.single j 1)‖ ≤ P ^ 2) ∧
      MapsTo (fun x : 𝔰.FrameCoord → ℝ ↦ Z + e x) (Icc 0 fun _ : 𝔰.FrameCoord ↦ (P ^ 8)⁻¹)
        (ball Z (P ^ 6)⁻¹) := by
  -- The size of the matrices is `r = ϱ + (k + 1) + ϱ`.
  replace hP : 8 * ((𝔰.ϱ : ℝ) + (𝔰.k + 1 + 𝔰.ϱ)) ≤ P := by simpa using hP
  have P_pos : 0 < P := hP.trans_lt' (by positivity)
  have h_dim : (16 : ℝ) * (𝔰.ϱ + 1) ^ 2 ≤ P ^ 2 := by nlinarith only [hP]
  obtain ⟨e, e_preserving, norm_e_le⟩ : ∃ e : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix,
      MeasurePreserving (fun x ↦ Z + e x) ∧ ∀ x, ‖e x‖ ≤ 2 * (𝔰.ϱ + 1) ^ 2 * ‖x‖ :=
    exists_real_coordinates Z
  replace norm_e_le (x : 𝔰.FrameCoord → ℝ) : ‖e x‖ ≤ P ^ 2 * ‖x‖ / 8 := by
    grw [norm_e_le, ← h_dim]
    linarith
  refine ⟨e, e_preserving, fun j ↦ ?_, fun x hx ↦ add_mem_ball_iff_norm.2 ?_⟩
  · grw [norm_e_le, Pi.norm_single, norm_one]
    linarith [sq_nonneg P]
  · have norm_x_le : ‖x‖ ≤ (P ^ 8)⁻¹ := by
      simpa [abs_of_pos P_pos] using dist_le_of_mem_pi_Icc hx (left_mem_Icc.2 (hx.1.trans hx.2))
    calc ‖e x‖ ≤ P ^ 2 * (P ^ 8)⁻¹ / 8 := by grw [norm_e_le, norm_x_le]
      _ = (P ^ 6)⁻¹ / 8 := by field
      _ < (P ^ 6)⁻¹ := div_lt_self (by positivity) (by norm_num)

/-- Let `P ≥ 8 r`, where `r = 𝔰.r` is the size of the matrices in `G₁`, and let `n = ϱ + 1`. Let `Z`
be a complex `n × n` matrix (`FrameMatrix`) such that every `Y` within `P⁻⁶` of `Z` is invertible
with |ξ| < 1 and with ‖Y‖, ‖Y⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of
`Y⁻¹` (`IsBoundedInCell`), and has `0 < c ≤ gramDiscReal Y` = |det Y|² − |det Y₀|², Y₀ the upper
left `ϱ × ϱ` block of `Y`. Let `HasDerivWords V Λ` hold: along a curve in `G₁` with `γ' = γ X` and
`‖X‖ ≤ C`, the derivative of `V w ∘ γ` exists and has norm at most `Λ C ∑ l, ‖V (l :: w) γ‖`; let
`0 ≤ Λ` and `card L * Λ ≤ P ^ 44`. Let the `V w` be measurable with norms left invariant under the
Bessel subgroup `besselS`, and let `K` bound their squared norms in `L²(𝖴∖G₁)` (`besselQuotMeasure`)
for the words `w` of length at most `2 n ^ 2`. Then the integral of `‖V [] (γ_Z (u h)⁻¹)‖ ^ 2` over
the `ω = (h, u)` in `U(κ) × 𝖴⁰` with `‖u‖ ≤ P ^ 20` (`fixerBall`), for Haar measure times
`openCellConst * c ^ (|κ| - 1)` (`fixerMeasure`), is at most `P ^ (550 n ^ 2) K`. -/
theorem New.RealPlace.lintegral_gramSection_le_of_hasDerivWords {𝔰 : Shape} {I L : Type}
    [Fintype I] [Fintype L] {P c Λ : ℝ} {Z : 𝔰.FrameMatrix} (hP : 8 * 𝔰.r ≤ P) (hc : 0 < c)
    (h_disc : ∀ Y ∈ ball Z (P ^ 6)⁻¹, c ≤ gramDiscReal Y)
    (h_cell : ∀ Y ∈ ball Z (P ^ 6)⁻¹, IsBoundedInCell Y P)
    {V : List L → 𝔰.G₁ → EuclideanSpace ℂ I} (hV : HasDerivWords V Λ) (hΛ_nonneg : 0 ≤ Λ)
    (hΛ : card L * Λ ≤ P ^ 44) (hV_meas : ∀ w : List L, Measurable (V w))
    (hV_inv : ∀ w : List L, besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖V w g‖ₑ)
    {K : ENNReal} (hK : ∀ w : List L,
      w.length ≤ 2 * 𝔰.n ^ 2 → ∫⁻ g : 𝔰.G₁, ‖V w g‖ₑ ^ 2 ∂besselQuotMeasure ≤ K) :
    ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 in 𝔰.fixerBall (P ^ 20),
        ‖V [] (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹)‖ₑ ^ 2 ∂𝔰.fixerMeasure c ≤
      ENNReal.ofReal (P ^ (550 * 𝔰.n ^ 2)) * K := by
  -- Sobolev's inequality on a cube of side `P⁻⁸` at `Z`, in the `2 n ^ 2` real coordinates of the
  -- matrix; the integrals over the cube are bounded by `lintegral_lintegral_gramSection_le`.
  have one_le_rank : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 card_pos
  obtain ⟨eight_le, one_le⟩ : 8 ≤ P ∧ 1 ≤ P := by constructor <;> linarith
  let cube : Set (𝔰.FrameCoord → ℝ) := Icc 0 fun _ ↦ (P ^ 8)⁻¹
  let Q : Set 𝔰.FrameMatrix := ball Z (P ^ 6)⁻¹
  obtain ⟨e, e_preserving, speed_le, e_mapsTo⟩ := exists_real_coordinates_mapsTo_ball hP Z
  have cube_subset : cube ⊆ (fun x ↦ Z + e x) ⁻¹' Q := e_mapsTo.subset_preimage
  let shift (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) : 𝔰.G₁ :=
    ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹
  let f (w : List L) (x : 𝔰.FrameCoord → ℝ)
      (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) : EuclideanSpace ℂ I :=
    V w (gramSection (Z + e x) * shift ω)
  set μ := 𝔰.fixerMeasure c
  set B := 𝔰.fixerBall (P ^ 20)
  have deriv_bound (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) (hω : ω ∈ B)
      (w : List L) (j : 𝔰.FrameCoord) (x : 𝔰.FrameCoord → ℝ) (t₀ : ℝ) (ht₀ : update x j t₀ ∈ cube) :
      ∃ f' : EuclideanSpace ℂ I, HasDerivAt (fun t ↦ f w (update x j t) ω) f' t₀ ∧
        ‖f'‖ ≤ ∑ l, Λ * P ^ 85 * ‖f (l :: w) (update x j t₀) ω‖ := by
    have deriv_line (t : ℝ) : HasDerivAt (fun t ↦ Z + e (update x j t)) (e (Pi.single j 1)) t :=
      (e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x j t)).const_add Z
    have norm_shift : ‖(shift ω : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20 := by
      simp only [shift, _root_.mul_inv_rev, ← map_inv, norm_embedH_mul, U.norm_inv]
      exact Shape.mem_fixerBall.1 hω
    exact hV.exists_hasDerivAt_gramSection_mul eight_le h_cell deriv_line (speed_le j)
      (cube_subset ht₀) norm_shift w
  have cube_bound (w : List L) (hw : w.length ≤ 2 * 𝔰.n ^ 2) :
      ∫⁻ x in cube, ∫⁻ ω in B, ‖f w x ω‖ₑ ^ 2 ∂μ ≤ .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * K := by
    have hw_inv : besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖V w g‖ₑ ^ 2 :=
      fun s hs g ↦ congrArg (· ^ 2) (hV_inv w s hs g)
    calc
      _ ≤ ∫⁻ x in (fun x ↦ Z + e x) ⁻¹' Q, ∫⁻ ω, ‖f w x ω‖ₑ ^ 2 ∂μ := by
        grw [← cube_subset, setLIntegral_le_lintegral B]
      _ = ∫⁻ Y in Q, ∫⁻ ω, ‖V w (gramSection Y * shift ω)‖ₑ ^ 2 ∂μ :=
        e_preserving.setLIntegral_comp_preimage measurableSet_ball
          (f := fun Y ↦ ∫⁻ ω, ‖V w (gramSection Y * shift ω)‖ₑ ^ 2 ∂μ) (by fun_prop)
      _ ≤ .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ g, ‖V w g‖ₑ ^ 2 ∂besselQuotMeasure :=
        lintegral_lintegral_gramSection_le one_le hc measurableSet_ball h_disc h_cell
          (by fun_prop) hw_inv
      _ ≤ _ := by grw [hK w hw]
  -- Each of the `2 n ^ 2` coordinates costs `a` in Sobolev's inequality and `2 P ^ 2` on the cube.
  let a : ℝ := 2 / (P ^ 8)⁻¹ * (1 + (card L * (Λ * P ^ 85)) ^ 2)
  have cost_le : a * (2 * P ^ 2) ≤ P ^ 275 := sobolev_const_mul_le_pow eight_le (by positivity) hΛ
  calc
    _ = ∫⁻ ω in B, ‖f [] 0 ω‖ₑ ^ 2 ∂μ := by simp only [f, shift, B, μ, map_zero, add_zero]
    _ ≤ .ofReal (a ^ card 𝔰.FrameCoord) * (.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * K) :=
      sobolev_trace_cube f (by fun_prop) (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le))
        (ae_restrict_of_forall_mem (𝔰.measurableSet_fixerBall _) deriv_bound)
        fun w hw ↦ cube_bound w (by simpa [← sq] using hw)
    _ = .ofReal ((a * (2 * P ^ 2)) ^ (2 * 𝔰.n ^ 2)) * K := by
      simp (disch := positivity) [mul_pow a, ENNReal.ofReal_mul, mul_assoc, ← sq]
    _ ≤ .ofReal ((P ^ 275) ^ (2 * 𝔰.n ^ 2)) * K := by gcongr
    _ = _ := by norm_num [← pow_mul, ← mul_assoc]

lemma New.RealPlace.convolutionWeight_nil {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ) :
    convolutionWeight R φ [] = φ :=
  rfl

lemma New.RealPlace.convolutionWeight_cons {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ)
    (a b c d : 𝔰.BesselIndex) (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) :
    convolutionWeight R φ (((a, b), c, d) :: i) y =
      convolutionWeight R φ i y * (y⁻¹.val a d * y.val c b / R ^ 2) :=
  rfl

lemma New.RealPlace.measurable_convolutionWeight {𝔰 : Shape} (R : ℝ) {φ : 𝔰.G₁ → ℂ}
    (hφ : Measurable φ) (i : List 𝔰.ConvolutionDerivIndex) :
      Measurable (convolutionWeight R φ i) := by
  induction i with
  | nil => exact hφ
  | cons l i ih => exact ih.mul (by fun_prop)

/-- Let `0 < R` and let the function `φ` on `G₁` vanish at every `y` of operator norm greater than
`R`. The weight `convolutionWeight R φ i` at `y` is `φ y` times one factor for each letter of the
word `i`: an entry of `y⁻¹` times an entry of `y`, divided by `R ^ 2`. Its norm at `y` is at most
`‖φ y‖`. -/
lemma New.RealPlace.norm_convolutionWeight_le {𝔰 : Shape} {R : ℝ} (hR : 0 < R) {φ : 𝔰.G₁ → ℂ}
    (hφ_supp : ∀ y : 𝔰.G₁, φ y ≠ 0 → ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R)
    (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) : ‖convolutionWeight R φ i y‖ ≤ ‖φ y‖ := by
  induction i with
  | nil => rfl
  | cons l i ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := l
    grw [convolutionWeight_cons, norm_mul, ih]
    by_cases hy : φ y = 0
    · simp [hy]
    -- Both entries have norm at most `‖y‖ = ‖y⁻¹‖ ≤ R`.
    have entry_le : ‖y.val c b‖ ≤ R := (norm_apply_le_l2_opNorm c b).trans (hφ_supp y hy)
    have inv_entry_le : ‖y⁻¹.val a d‖ ≤ R := by
      grw [norm_apply_le_l2_opNorm, U.norm_inv, hφ_supp y hy]
    grw [norm_div, norm_mul, entry_le, inv_entry_le]
    simp [abs_of_pos hR, hR.ne', ← sq]

/-- Let `V w` be bounded continuous functions on `G₁` such that along a curve `γ` in `G₁` with
`γ' = γ X` the derivative of `V w ∘ γ` is `∑ X a b • V ((a, b) :: w) ∘ γ`. Since
`g e^X y = g y e^(y⁻¹ X y)`, a derivative of `g ↦ ∫ ψ i y • V w (g y)` is a sum of such integrals in
which the weight gains an entry of `y⁻¹` and an entry of `y`. If the integrable weights `ψ` carry
these factors divided by `R ^ 2`, the integrals `W i g = ∫ ψ i y • V (i.map Prod.fst) (g y)` satisfy
`HasDerivWords W (R ^ 2)`: along a curve with `γ' = γ X` and `‖X‖ ≤ C` the derivative of `W i ∘ γ`
exists and has norm at most `R ^ 2 C ∑ l, ‖W (l :: i) γ‖`, over the letters `l = ((a, b), c, d)`. -/
lemma New.RealPlace.hasDerivWords_integral {𝔰 : Shape} {I : Type} [Fintype I] {R : ℝ} (hR : 0 < R)
    {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}
    (V_bounded : ∀ w : List 𝔰.EntryIndex, IsBoundedMeasurable (V w))
    (V_deriv : ∀ (w : List 𝔰.EntryIndex) (γ : ℝ → 𝔰.G₁)
      (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * X) t →
      HasDerivAt (V w ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t))
        t)
    {ψ : List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ}
    (ψ_cons : ∀ (a b c d : 𝔰.BesselIndex) (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁),
      ψ (((a, b), c, d) :: i) y = ψ i y * (y⁻¹.val a d * y.val c b / R ^ 2))
    (ψ_int : ∀ i : List 𝔰.ConvolutionDerivIndex, Integrable (ψ i)) :
    HasDerivWords
      (fun (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) ↦ ∫ y : 𝔰.G₁,
        ψ i y • V (i.map Prod.fst) (g * y))
      (R ^ 2) := by
  -- Differentiate under the integral; the `V w` are bounded and the weights integrable.
  intro i γ X C t₀ h_curve
  let T (i : List 𝔰.ConvolutionDerivIndex) (g y : 𝔰.G₁) : EuclideanSpace ℂ I :=
    ψ i y • V (i.map Prod.fst) (g * y)
  have T_int (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) : Integrable (T i g) :=
    (V_bounded _).integrable_smul (ψ_int i) g
  -- The letter `((a, b), c, d)` enters the derivative with the entry `(d, c)` of `R ^ 2 • X t`.
  let coeff (t : ℝ) : 𝔰.ConvolutionDerivIndex → ℂ := fun (_, c, d) ↦ (R ^ 2 • X t) d c
  let F' (t : ℝ) (y : 𝔰.G₁) : EuclideanSpace ℂ I := ∑ l, coeff t l • T (l :: i) (γ t) y
  let N : Set ℝ := {t | HasDerivAt (fun s ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
    (γ t * X t) t ∧ ‖X t‖ ≤ C}
  have t₀_mem : t₀ ∈ N := h_curve.self_of_nhds
  have coeff_le (t : ℝ) (ht : t ∈ N) (l : 𝔰.ConvolutionDerivIndex) : ‖coeff t l‖ ≤ R ^ 2 * C := by
    grw [norm_apply_le_l2_opNorm, norm_smul, ht.2, Real.norm_of_nonneg (by positivity)]
  have T_deriv (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) : HasDerivAt (fun t ↦ T i (γ t) y) (F' t y) t := by
    let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := y⁻¹ * X t * y
    have log_deriv : HasDerivAt (fun s ↦ ((γ s * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((γ t * y : 𝔰.G₁) * Y) t := by simpa [Y, mul_assoc] using ht.1.mul_const _
    -- The entries of `Y = y⁻¹ * X t * y` bring the new factors of the weights.
    have Y_apply (a b : 𝔰.BesselIndex) :
        ψ i y * Y a b = ∑ c, ∑ d, coeff t ((a, b), c, d) * ψ (((a, b), c, d) :: i) y := by
      simp only [Y, coeff, ψ_cons, InvMemClass.coe_inv, coe_units_inv, mul_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.smul_apply, real_smul, ofReal_pow]
      congr! 2
      field
    have F'_eq : ψ i y • ∑ a, ∑ b, Y a b • V ((a, b) :: i.map Prod.fst) (γ t * y) = F' t y := by
      simp only [F', T, sum_prod_type, List.map_cons, Finset.smul_sum, smul_smul, Y_apply,
        Finset.sum_smul]
    exact ((V_deriv _ (fun s ↦ γ s * y) Y t log_deriv).fun_const_smul (ψ i y)).congr_deriv F'_eq
  choose M hM using fun w ↦ (V_bounded w).bounded
  have hC : 0 ≤ C := (norm_nonneg _).trans t₀_mem.2
  have F'_le (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) :
      ‖F' t y‖ ≤ ∑ l, R ^ 2 * C * (‖ψ (l :: i) y‖ * M ((l :: i).map Prod.fst)) := by
    grw [norm_sum_le, norm_smul_le, coeff_le t ht, norm_smul_le, hM]
  have deriv_integral : HasDerivAt (fun t ↦ ∫ y, T i (γ t) y) (∫ y, F' t₀ y) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := N) h_curve (.of_forall (by fun_prop))
      (T_int i (γ t₀)) (by fun_prop) (.of_forall F'_le) (by fun_prop) (.of_forall T_deriv)).2
  refine ⟨∫ y, F' t₀ y, deriv_integral, ?_⟩
  calc
    _ = ‖∑ l, coeff t₀ l • ∫ y, T (l :: i) (γ t₀) y‖ := by
      simp (disch := fun_prop) only [F', integral_finsetSum, integral_smul]
    _ ≤ _ := by grw [norm_sum_le, norm_smul_le, coeff_le t₀ t₀_mem]

/-- Let `P ≥ 8 r`, where `r = 𝔰.r` is the size of the matrices in `G₁`, and let `n = ϱ + 1`. Let `F`
and its iterated right derivatives `V w` be Bessel functions of type `rep`, that is, bounded
functions that transform on the left by a fixed character under the unipotent group `𝖴` and by the
unitary representation `rep` under `U(κ)`, such that `g ↦ ∫ ψ y • V w (g y)` has squared norm at
most `P ^ (2 |w|) D ∫ ‖ψ‖ ^ 2` in `L²(𝖴∖G₁)` when `|w| ≤ 2 n ^ 2` (`HasSchurBound`). Let `Z` be a
complex `n × n` matrix (`FrameMatrix`) such that every `Y` within `P⁻⁶` of `Z` is invertible with
|ξ| < 1 and with ‖Y‖, ‖Y⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of `Y⁻¹`
(`IsBoundedInCell`), and has `0 < c ≤ gramDiscReal Y` = |det Y|² − |det Y₀|², Y₀ the upper left
`ϱ × ϱ` block of `Y`. Let the measurable integrable function `φ` vanish where the operator norm
exceeds `P ^ 20`. Then the integral of `‖∫ φ y • F (γ_Z (u h)⁻¹ y)‖ ^ 2` over the `ω = (h, u)` in
`U(κ) × 𝖴⁰` with `‖u‖ ≤ P ^ 20` (`fixerBall`), for Haar measure times
`openCellConst * c ^ (|κ| - 1)` (`fixerMeasure`), is at most `P ^ (2000 n ^ 2) D ∫ ‖φ‖ ^ 2`. -/
theorem New.RealPlace.lintegral_gramSection_integral_le {𝔰 : Shape} {I : Type} [Fintype I]
    [DecidableEq I] {P c : ℝ} {D : ENNReal} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} {Z : 𝔰.FrameMatrix} (hP : 8 * 𝔰.r ≤ P)
    (hF_schur : HasSchurBound F rep P D) (hc : 0 < c)
    (h_disc : ∀ Y ∈ ball Z (P ^ 6)⁻¹, c ≤ gramDiscReal Y)
    (h_cell : ∀ Y ∈ ball Z (P ^ 6)⁻¹, IsBoundedInCell Y P)
    {φ : 𝔰.G₁ → ℂ} (hφ : Measurable φ) (hφ_int : Integrable φ)
    (hφ_supp : ∀ y : 𝔰.G₁, φ y ≠ 0 → ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20) :
    ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 in 𝔰.fixerBall (P ^ 20),
        ‖∫ y : 𝔰.G₁, φ y • F (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹ * y)‖ₑ ^ 2
        ∂𝔰.fixerMeasure c ≤
      ENNReal.ofReal (P ^ (2000 * 𝔰.n ^ 2)) * D * ∫⁻ y : 𝔰.G₁, ‖φ y‖ₑ ^ 2 := by
  -- The weighted integrals of the derivatives `V w` of `F` form a family of derivatives whose
  -- first member is `g ↦ ∫ φ y • F (g y)`; apply `lintegral_gramSection_le_of_hasDerivWords`.
  have one_le_rank : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 card_pos
  have rank_le : (𝔰.r : ℝ) ≤ P := by linarith
  have one_le : 1 ≤ P := by linarith
  obtain ⟨V, hF, V_bessel, V_deriv, V_schur⟩ :
      ∃ V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I),
        F = V [] ∧
        (∀ w, IsBesselFunction rep (V w)) ∧
        (∀ w (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
          HasDerivAt (fun s ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * X) t →
          HasDerivAt (V w ∘ γ) (∑ a, ∑ b, X a b • V ((a, b) :: w) (γ t)) t) ∧
        ∀ w, w.length ≤ 2 * 𝔰.n ^ 2 → SchurLe (V w) (.ofReal (P ^ (2 * w.length)) * D) := by
    simpa only [HasSchurBound, forall_and] using hF_schur
  let ψ : List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ := convolutionWeight (P ^ 20) φ
  have ψ_meas (i : List 𝔰.ConvolutionDerivIndex) : Measurable (ψ i) :=
    measurable_convolutionWeight _ hφ i
  have norm_ψ_le (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) : ‖ψ i y‖ ≤ ‖φ y‖ :=
    norm_convolutionWeight_le (by positivity) hφ_supp i y
  have ψ_int (i : List 𝔰.ConvolutionDerivIndex) : Integrable (ψ i) :=
    hφ_int.mono (ψ_meas i).aestronglyMeasurable (.of_forall (norm_ψ_le i))
  let W (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) : EuclideanSpace ℂ I :=
    ∫ y, ψ i y • V (i.map Prod.fst) (g * y)
  have W_deriv : HasDerivWords W ((P ^ 20) ^ 2) :=
    hasDerivWords_integral (by positivity) (fun w ↦ (V_bessel w).toIsBoundedMeasurable) V_deriv
      (convolutionWeight_cons (P ^ 20) φ) ψ_int
  have W_inv (i : List 𝔰.ConvolutionDerivIndex) : besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖W i g‖ₑ :=
    fun s hs g ↦ (V_bessel (i.map Prod.fst)).enorm_integral_besselS_mul hs (ψ i) g
  -- There are `r ^ 4` letters, and each costs `(P ^ 20) ^ 2`.
  have letters_le : card 𝔰.ConvolutionDerivIndex * (P ^ 20) ^ 2 ≤ P ^ 44 := by
    calc
      _ = (𝔰.r : ℝ) ^ 4 * P ^ 40 := by
        simp only [card_prod, Nat.cast_mul]
        ring
      _ ≤ P ^ 44 := by grw [rank_le, ← pow_add]
  -- Schur's bound for the derivatives, at the price `P ^ 2` for each letter.
  have schur (i : List 𝔰.ConvolutionDerivIndex) (hi : i.length ≤ 2 * 𝔰.n ^ 2) :
      ∫⁻ g, ‖W i g‖ₑ ^ 2 ∂besselQuotMeasure ≤
        .ofReal (P ^ (2 * (2 * 𝔰.n ^ 2))) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
    grw [V_schur (i.map Prod.fst) (by simpa using hi) (ψ i) (ψ_int i), i.length_map, hi,
      enorm_le_iff_norm_le.2 (norm_ψ_le i _)]
  calc
    _ ≤ .ofReal (P ^ (550 * 𝔰.n ^ 2)) *
        (.ofReal (P ^ (2 * (2 * 𝔰.n ^ 2))) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2) := by
      simpa only [W, ψ, convolutionWeight_nil, List.map_nil, ← hF] using
        lintegral_gramSection_le_of_hasDerivWords hP hc h_disc h_cell W_deriv (by positivity)
          letters_le (by fun_prop) W_inv schur
    _ ≤ _ := by
      grw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add,
        show 550 * 𝔰.n ^ 2 + 2 * (2 * 𝔰.n ^ 2) ≤ 2000 * 𝔰.n ^ 2 by lia]

end SobolevCell
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.OpenCellBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounds near a point of Ω and the open cell bound for a Bessel system

Write Ω = `New.Shape.openCell`, 𝗀(Z) = |det Z|² − |D_ϱ|² and ν(Z)² = 1 − |ξ|², where ξ is the last
diagonal entry of Z⁻¹. At and near a point `Z` of Ω (so `0 < 𝗀(Z)`) the matrix, its inverse, 𝗀 and ν
obey explicit size bounds. Such bounds on a ball supply the hypothesis of
`New.RealPlace.lintegral_gramSection_integral_le`. For a Bessel system, a family of kernels is then
shown to be an `L²` contraction at each `γ` in `New.Shape.G₁` whose frame Gram matrix lies in Ω,
provided that some `y` and `γ⁻¹ y` both lie in a frame box of large enough size.

## Main definitions and results

* `New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal`: if `M⁻¹ ≤ 𝗀(Z)` and the entries of `Z` are
  at most `M ^ 2`, a power of `M` bounds the matrix, its inverse and `1 / ν`.
* `New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`: on a small ball about such a `Z` the
  matrix stays in Ω with these bounds, and 𝗀 drops by at most a factor two.
* `New.BesselSystem.exists_isOpenCellBound`: the family of shifted kernels is a contraction from
  `L²(ν)` to `L²(m)`, with `m` a probability measure and `ν` of total mass at most `pairingBoundSq`
  (`New.BesselSystem.IsOpenCellBound`).

Notions from other files:
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|² for a (ϱ+1)×(ϱ+1) complex matrix Z
  (`New.Shape.FrameMatrix`), where D_l (`New.leadingMinor`) is the leading principal minor of order
  l.
* `New.Shape.openCell`: The set of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last
  diagonal entry ξ of absolute value less than 1; `New.RealPlace.oneSubNormSqInvCorner` is
  ν² = 1 − |ξ|².
* `New.RealPlace.gramSection`: For Z in Ω, an element γ_Z of G₁ whose frame Gram matrix
  (`New.realFrameGram`) is Z.
* `New.frameBox`: The set of y in G₁ such that every vector y⁻¹f_a of the moved frame
  (`New.frameVector`) has Euclidean norm at most a given bound.
* `New.besselLength`: For y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S
  (`New.Shape.Form.besselS`).
* `New.BesselSystem 𝔰 B f`: a Bessel function `besselFn .full` on G₁ with values in ℂ^I, its cut
  `besselFn .cut` and their bounds. The real `B ≥ 8 r` (r the rank of G₁) sets the scale of the
  bounds, the natural number `f` the rate of decay, and |I| / `deg` is the constant of Schur's
  bound.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

/-!
## Sizes at and near a point of Ω

Norms of matrices are `L²` operator norms.
-/

namespace New.RealPlace

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Fintype _root_.Metric _root_.Matrix.Norms.L2Operator

theorem euclidean_enorm_sq_eq_sum {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖u‖ₑ ^ 2 = ∑ i : I, ‖u i‖ₑ ^ 2 := by
  simp [enorm, u.nnnorm_eq, ← ENNReal.coe_pow]

end New.RealPlace

/-!
## The open cell bound for a Bessel system

Let `γ` in `New.Shape.G₁` have its frame Gram matrix in the open cell, and let `X` be a Bessel
system (`New.BesselSystem`). For shifts `t` in `besselFixer`, the products of the values of
`X.besselFn` at `γ t y` and at `t y` form a kernel, which is integrated against `φ y` over a compact
set. The mean of its squared norm over the shifts is at most `∫ ‖φ‖² dν` for a finite measure `ν` of
total mass at most `pairingBoundSq`. In this part the letter `Ω` in the code denotes a subset of
`besselU0`.
-/

section OpenCellBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Matrix.Norms.L2Operator _root_.ProbabilityTheory _root_.ENNReal _root_.Metric _root_.IdemSemiring _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate _root_.Fin _root_.Matrix.Fin

/-- Let `W` be a Bessel function on the unitary group `G₁` with values in `ℂ^I`. It is bounded and
measurable. Under left translation it transforms in two ways: by the character
`n ↦ wave (simpleRootSum n)` of the block unitriangular subgroup `besselU`, where `simpleRootSum n`
is the sum of the entries of `n` just above the diagonal on the frame; and by the unitary
representation `rep` of the unitary group `U(κ)` of the positive definite middle part. Let `ψ` be
integrable and let `s, t` lie in the Bessel subgroup `besselS`, which these two groups generate. The
squared Hilbert–Schmidt norm of the integral of `ψ y * W (s * g * y) ⊗ conj (W (t * y))` does not
depend on `s` and `t`. It equals the sum of the squared norms of the columns at `s = t = 1`. -/
lemma New.sum_enorm_sq_integral_mul_star {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hW : IsBesselFunction rep W) {ψ : 𝔰.G₁ → ℂ} (hψ : Integrable ψ) {s t : 𝔰.G₁}
    (hs : s ∈ besselS) (ht : t ∈ besselS) (g : 𝔰.G₁) :
    ∑ i : I × I, ‖∫ y : 𝔰.G₁, ψ y * (W (s * g * y) i.1 * star (W (t * y) i.2))‖ₑ ^ 2 =
      ∑ j : I, ‖∫ y : 𝔰.G₁, (ψ y * star (W y j)) • W (g * y)‖ₑ ^ 2 := by
  -- the norm of a mean of `W` is invariant under `besselS`; read this in coordinates
  have h_coord {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) (b : 𝔰.G₁) :
      ‖∫ y, β y • W (b * y)‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    simp only [euclidean_enorm_sq_eq_sum, eval_integral_piLp (hW.integrable_smul hβ b).eval_piLp,
      PiLp.smul_apply, smul_eq_mul]
  have h_invariant {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) {a : 𝔰.G₁} (ha : a ∈ besselS) (b : 𝔰.G₁) :
      ∑ i, ‖∫ y, β y * W (a * b * y) i‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    rw [← h_coord hβ, hW.enorm_integral_besselS_mul ha, h_coord hβ]
  -- each row: conjugate the integrals and remove `t`
  have h_row (i : I) : ∑ j, ‖∫ y, ψ y * (W (s * g * y) i * star (W (t * y) j))‖ₑ ^ 2 =
      ∑ j, ‖∫ y, ψ y * star (W y j) * W (s * g * y) i‖ₑ ^ 2 := by
    have h_int : Integrable fun y ↦ star (ψ y * W (s * g * y) i) :=
      Complex.conjCLE.integrable_comp_iff.mpr ((hW.integrable_smul hψ (s * g)).eval_piLp i)
    have h_conj : ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (t * 1 * y) j)‖ₑ ^ 2 =
        ∑ j, ‖∫ y, conj (star (ψ y * W (s * g * y) i) * W (1 * y) j)‖ₑ ^ 2 := by
      simp only [integral_conj, RCLike.enorm_conj, h_invariant h_int ht 1]
    simpa [mul_assoc, mul_comm, mul_left_comm] using h_conj
  -- each column: remove `s`
  have h_int (j : I) : Integrable fun y ↦ ψ y * star (W y j) :=
    hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  rw [sum_prod_type, sum_congr rfl fun i _ ↦ h_row i, Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ (h_invariant (h_int j) hs g).trans (h_coord (h_int j) g).symm

/-- Let `W` be a continuous Bessel function on the unitary group `G₁`. Let `A` be compact, `g`
measurable, and `s` and all `t x` in the Bessel subgroup `besselS`. Suppose that
`∫_S ‖∫ β y • W (g x * y)‖² dμ(x) ≤ K ∫ ‖β‖²` for all measurable integrable weights `β` that vanish
off `A`. Then the kernel `W (s * g x * y) ⊗ conj (W (t x * y))`, integrated against volume on `A`,
has operator norm at most one (`IsL2Contraction`) from `L²` of `(μ S)⁻¹ K` times the measure of
density `‖W‖²` on `A` to `L²` of `μ` conditioned on `S`. -/
lemma New.isL2Contraction_of_columns {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : C(𝔰.G₁, EuclideanSpace ℂ I)}
    (hW : IsBesselFunction rep W) {A : Set 𝔰.G₁} (hA : IsCompact A)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {S : Set T} {s : 𝔰.G₁} {g t : T → 𝔰.G₁}
    (hs : s ∈ besselS) (ht : ∀ x : T, t x ∈ besselS) (hg : Measurable g) {K : ℝ≥0∞}
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x : T in S, ‖∫ y : 𝔰.G₁, β y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2) :
    IsL2Contraction μ[|S] (volume.restrict A)
      (((μ S)⁻¹ * K) • volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2)
      fun (i : I × I) (x : T) (y : 𝔰.G₁) ↦ W (s * g x * y) i.1 * conj (W (t x * y) i.2) := by
  -- Apply `h_bound` column by column, to the weights `β j`.
  intro φ C hφ hC
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hψ : Integrable (A.indicator φ) := (volume.integrableOn_of_bounded hA.measure_ne_top
    hφ.aestronglyMeasurable (.of_forall hC)).integrable_indicator hA_meas
  let β (j : I) (y : 𝔰.G₁) : ℂ := A.indicator φ y * star (W y j)
  have hβ (j : I) : Integrable (β j) := hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  have h_columns (x : T) :
      ∑ i : I × I, ‖∫ y in A, φ y * (W (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2 =
        ∑ j, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 := by
    rw [← sum_enorm_sq_integral_mul_star hW hψ hs (ht x)]
    simp [← integral_indicator hA_meas, Set.indicator_mul_left]
  have h_column (j : I) :
      ∫⁻ x in S, ‖∫ y, β j y • W (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β j y‖ₑ ^ 2 :=
    h_bound (β j) (by fun_prop) (hβ j) fun y hy ↦
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hy)
  have h_weight : ∑ j, ∫⁻ y, ‖β j y‖ₑ ^ 2 =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂volume.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hβ j).aestronglyMeasurable.enorm.pow_const 2,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    simp [β, Set.indicator, apply_ite, mul_comm, mul_pow, euclidean_enorm_sq_eq_sum, mul_sum]
  refine (lintegral_congr h_columns).trans_le ?_
  grw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_finsetSum _ (by fun_prop),
    h_column, ← mul_sum, h_weight, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc]

/-- Schur's bound at the section `γ_Z = gramSection Z`, in operator form, for the uncut function
`W = X.besselFn .full` of a Bessel system `X` with scale `B`. For `P ≥ B ^ 5` the field
`X.hasSchurBound` gives `HasSchurBound` with the two constants `P` and `D = |I| / X.deg`: `W` and
its right derivatives `V` of each order `l ≤ 2 n²` are Bessel functions, and `φ ↦ ∫ φ(y) V(g y) dy`
has squared norm at most `P ^ (2 l) D` as a map from `L²(G₁)` to functions of `g` in
`L²(besselU∖G₁)` (`SchurLe`). Here `n = ϱ + 1` and `I = X.Index`.

Let `8 r ≤ P` and `B ^ 5 ≤ P`, where `r` is the size of the matrices in `G₁`, and let `0 < c`. On
the ball of radius `(P ^ 6)⁻¹` about `Z`, let `c ≤ gramDiscReal Y` and `IsBoundedInCell Y P` hold.
Let `A` be a compact set of norm at most `P ^ 20` that contains a subset `Ω` of the frame-fixing
unipotent subgroup `besselU0`, and let `s` and all `t x` lie in the Bessel subgroup. Let `μ` be
`openCellConst · c ^ (|κ| - 1)` times Haar measure (`fixerMeasure`) on the pairs `x = (h, v)` in
`U(κ) × besselU0` (`FixerFactors`). Let `K = P ^ (2000 n²) D`.

For `x` drawn from `m`, which is `μ` conditioned on `v ∈ Ω`, put `k_(i,j)(x, y) = W_i (s γ_Z (v h)⁻¹
y) · conj (W_j (t x * y))`. Then `IsL2Contraction` says that, for bounded measurable `φ`, the mean
over `m` of `∑_(i,j) |∫_A φ(y) k_(i,j)(x, y) dy|²` is at most `∫ |φ|²` with respect to
`(μ (U(κ) × Ω))⁻¹ K` times the measure of density `‖W‖²` on `A`. -/
lemma New.BesselSystem.isL2Contraction_gramSection_oai {𝔰 : Shape} {B P c : ℝ} {f : ℕ}
    (X : BesselSystem 𝔰 B f) {Z : 𝔰.FrameMatrix} (hP : 8 * 𝔰.r ≤ P) (hBP : B ^ 5 ≤ P) (hc : 0 < c)
    (h_ball : ∀ {Y : 𝔰.FrameMatrix},
      Y ∈ ball Z (P ^ 6)⁻¹ → c ≤ gramDiscReal Y ∧ IsBoundedInCell Y P)
    {A : Set 𝔰.G₁} (hA : IsCompact A)
    (hA_norm : ∀ y ∈ A, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20)
    {Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0} (hΩ : ∀ v ∈ Ω, (v : 𝔰.G₁) ∈ A) {s : 𝔰.G₁}
    (hs : s ∈ besselS) {t : 𝔰.FixerFactors → 𝔰.G₁} (ht : ∀ x : 𝔰.FixerFactors, t x ∈ besselS)
    {μ : Measure 𝔰.FixerFactors} (hμ : μ = 𝔰.fixerMeasure c)
    {K : ℝ≥0∞} (hK : K = .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * (.ofReal X.deg⁻¹ * card X.Index)) :
    IsL2Contraction μ[|.univ ×ˢ Ω] (volume.restrict A)
      (((μ (.univ ×ˢ Ω))⁻¹ * K) •
        volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
      fun (i : X.Index × X.Index) (x : 𝔰.FixerFactors) (y : 𝔰.G₁) ↦
        X.besselFn .full (s * (gramSection Z * (x.2 * embedH x.1)⁻¹) * y) i.1 *
          conj (X.besselFn .full (t x * y) i.2) := by
  let g₀ (x : 𝔰.FixerFactors) : 𝔰.G₁ := gramSection Z * (x.2 * embedH x.1)⁻¹
  have hΩ_ball : .univ ×ˢ Ω ⊆ 𝔰.fixerBall (P ^ 20) :=
    fun x hx ↦ Shape.mem_fixerBall.2 (hA_norm x.2 (hΩ x.2 hx.2))
  have h_schur (β : 𝔰.G₁ → ℂ) (hβ_meas : Measurable β) (hβ_int : Integrable β)
      (hβ_supp : Function.support β ⊆ A) :
      ∫⁻ x in .univ ×ˢ Ω, ‖∫ y, β y • X.besselFn .full (g₀ x * y)‖ₑ ^ 2 ∂μ ≤
        K * ∫⁻ y, ‖β y‖ₑ ^ 2 := by
    grw [hΩ_ball, hμ, hK]
    exact lintegral_gramSection_integral_le hP (X.hasSchurBound P hBP) hc
      (fun Y hY ↦ (h_ball hY).1) (fun Y hY ↦ (h_ball hY).2) hβ_meas hβ_int
      fun y hy ↦ hA_norm y (hβ_supp hy)
  exact isL2Contraction_of_columns (X.isCutPair.isBesselFunction .full) hA hs ht (by fun_prop)
    h_schur

end OpenCellBound
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.BesselSystem.isL2Contraction_gramSection_oai := @GRHReadable.New.BesselSystem.isL2Contraction_gramSection_oai
