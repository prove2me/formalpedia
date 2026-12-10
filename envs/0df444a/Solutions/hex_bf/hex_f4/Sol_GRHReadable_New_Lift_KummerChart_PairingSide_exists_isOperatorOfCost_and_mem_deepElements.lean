-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:48:24.527028+00:00
-- url     : https://prove2.me/submissions/41202869-7786-434c-a661-12ecf9f548de

import Mathlib
import Definitions.hex_f3.hex_80.Def_GRHReadableT143

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period matrices over a chart: lattice bases and existence for crystalline lattices

This file studies period matrices over a chart `c` (`New.Lift.Chart`). `A_inf ⊂ B⁺ = A_max[1/p]` are
the period rings `New.Period.Ainf`, `New.Period.BPlus`, and `amaxImage` is the image of `A_max` in
`B⁺`. A chart gives a subring `S` of `A_inf` with elements `z` and `E`. Here `E` is `ξ` times a
unit, and `ξ` generates the kernel of `θ`. `S_B` denotes `New.Lift.Chart.bicommutant`. Write
`μ = [ε] - 1` (`New.Period.mu`) and `τ = [ε^{1/p}] - 1` (`New.Period.tau`). Then `E τ` is `μ` times
a unit.

## Main definitions and results

* `New.Lift.Chart.IsPeriodMatrix`: period matrices `U` over `B⁺` of height `h`.
* `New.Lift.Chart.IsPeriodMatrix.exists_basis`: a basis `Q`, `Z` for `U`
  (`New.Lift.Chart.IsPeriodBasis`): the `x` over `A_inf` with `E ^ h x ∈ U S_B ^ d` are the `S`-span
  of the columns of a nonsingular matrix `Q`.
* `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`: elements of `New.Period.Bmax` fixed by
  `Γ` come from `c.bicommutant`, an `S`-subalgebra of `New.Period.BPlus` in which `p` is invertible
  (defined as a commutant, `New.Lift.Chart.bicommutant`).
* `New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`: if the Hodge–Tate jumps lie in `[-a, b]`, an
  invariant basis `M` gives the period matrix `(E τ) ^ a M` of height `a + b`
  (`New.Lift.Chart.IsPeriodMatrix`).

Notions from other files:
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = ∑_{i<p} [ε^{1/p}]^i of A_inf, with ξτ = μ; brackets denote Teichmüller lifts, and ε = (1,
  ζ_p, ζ_{p²}, …) is `New.Period.epsTilt`.
* `New.Lift.Chart.z`, `New.Lift.Chart.E`: For a chart, the images in S of X and of the series X^e
  A + p, A a unit of Λ[[X]]. Here Λ = `New.Lift.WittFq` = W(F_{p^f}).
* `New.Period.jump`: The multiplicity of an integer as a Hodge–Tate jump of ρ at an embedding.
* `New.Lift.Chart.IsChartOf`: The field of the chart contains the field fixed by the image of j:
  Γ → G_p: every g in G_p that fixes Λ pointwise and fixes θ(z) lies in the image of j.
* `New.Lift.Chart.extendToBPlus`: a chosen `S`-linear extension to `B⁺` of an `S`-linear map
  `A_inf → A_inf`; it maps `amaxImage` into itself.
* `New.Period.frobEnd`: the Frobenius endomorphism `φ` of the period rings.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`New.Period.exists_Ainf_eq_of_contraction`.
-/

section PeriodMatrixBasis

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.New.Period.BPlus _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period.Amax _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

/-! ### Lifting the exponent -/

/-- Lifting the exponent. Let f: A_inf → R be a surjective ring map, v a non-unit dividing x − 1,
with p·f(x − 1)·f(v) dividing f(x − 1)^p. For n ≠ 0, f(x^n − 1) divides p^{v_p(n)} f(x − 1). -/
lemma lifting_the_exponent {R : Type*} [CommRing R] {f : Ainf →+* R} (hf : Surjective f)
    (x v : Ainf) {n : ℕ} (hv : ¬IsUnit v) (hvx : v ∣ x - 1)
    (h_dvd : p * f (x - 1) * f v ∣ f (x - 1) ^ p) (hn : n ≠ 0) :
    f (x ^ n - 1) ∣ p ^ padicValNat p n * f (x - 1) := by
  -- Write `n = n' * p ^ k` with `p ∤ n'` and `x ^ n' = 1 + (x - 1) * s`. Raising to the power
  -- `p ^ k` gives `f (x ^ n - 1) = p ^ k * f (x - 1) * f (s + v * y)`, and `s + v * y` is a unit.
  set s : Ainf := ∑ i ∈ .range (n.divMaxPow p), x ^ i with hs
  obtain ⟨y, hy⟩ : ∃ y : Ainf, (1 + f (x - 1) * f s) ^ p ^ padicValNat p n =
      1 + p ^ padicValNat p n * f (x - 1) * (f s + f v * f y) :=
    hf.exists.mp (ZMod.exists_one_add_mul_pow_prime_pow_eq out (map_dvd f hvx) h_dvd (f s) _)
  have hs_unit : IsUnit s := isUnit_geom_sum (fun h_unit ↦ hv (isUnit_of_dvd_unit hvx h_unit))
    (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn)
  -- `A_inf` is `v`-adically complete, so an element congruent to a unit modulo `v` is a unit.
  have h_complete : IsAdicComplete (span {v}) Ainf := isAdicComplete_span_singleton hv
  have h_unit : IsUnit (s + v * y) := isUnit_of_dvd_sub hs_unit (by simp : v ∣ s + v * y - s)
  have h_geom : (x - 1) * s = x ^ n.divMaxPow p - 1 := by rw [hs, mul_geom_sum]
  have h_pow : x ^ n = (1 + (x - 1) * s) ^ p ^ padicValNat p n := by
    simp [h_geom, ← pow_mul, Nat.divMaxPow_mul_pow_padicValNat]
  have h_eq : f (x ^ n - 1) = p ^ padicValNat p n * f (x - 1) * f (s + v * y) := by
    calc f (x ^ n - 1) = (1 + f (x - 1) * f s) ^ p ^ padicValNat p n - 1 := by simp [h_pow]
      _ = p ^ padicValNat p n * f (x - 1) * f (s + v * y) := by
          rw [hy, add_sub_cancel_left, map_add f, map_mul f]
  rw [h_eq]
  exact (h_unit.map f).mul_right_dvd.mpr dvd_rfl

end New.Lift

end PeriodMatrixBasis

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`New.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- Bound for the different of a chart: write the Kummer chart as S = Λ⟦z⟧ ⊂ A_inf with
Λ = `WittFq k.f` (Witt vectors of a finite field), let E = `k.E` ∈ S be the image of X^e A + p, and
let e be the ramification index of the chart. Then there is a polynomial P over Λ with E ∣ P(z) in S
such that θ(P'(z)) divides p^d in O_C, where θ : A_inf → O_C is Fontaine's map, where
d = `differentBound` is 0 if e = 1 and v_p(e) + 1 otherwise. -/
lemma exists_derivative_dvd_p_pow :
    ∃ P : (WittFq k.f)[X],
      k.E ∣ aeval k.z P ∧ theta (aeval k.z P.derivative).val ∣ p ^ k.differentBound := by
  -- Take `P = X ^ e - R`, with `R` the remainder of `z ^ e` modulo `E`. If `θ (P'(z))` did not
  -- divide `p ^ (v_p e + 1)`, this power would divide `P'`, whose top coefficient is `e`.
  -- Weierstrass division: `rem s` is the one polynomial of degree `< e` with `E ∣ s - (rem s)(z)`.
  have h_division : ∀ s : k.S, ∃ r : (WittFq k.f)[X]_k.e, k.frobE 0 ∣ s - r.val.aeval k.z ∧
      ∀ r' : (WittFq k.f)[X]_k.e, k.frobE 0 ∣ s - r'.val.aeval k.z → r' = r :=
    k.weierstrass_division 0 (one_mul k.e)
  choose rem h_rem h_uniq using h_division
  set R : (WittFq k.f)[X] := (rem (k.z ^ k.e)).val
  have hR : k.frobE 0 ∣ k.z ^ k.e - R.aeval k.z := h_rem (k.z ^ k.e)
  have hR_deg : ∀ i, k.e ≤ i → R.coeff i = 0 := by
    simpa [degreeLT] using (rem (k.z ^ k.e)).property
  have hP_dvd : k.E ∣ aeval k.z (X ^ k.e - R) := by simpa [Chart.frobE] using hR
  refine ⟨X ^ k.e - R, hP_dvd, ?_⟩
  unfold differentBound
  split_ifs with he_one
  · -- for `e = 1` the remainder `R` is a constant, so `P' = 1`
    have hR_derivative : R.derivative = 0 := by
      ext i
      simp [coeff_derivative, hR_deg (i + 1) (by omega)]
    simp [he_one, hR_derivative]
  set m : ℕ := padicValNat p k.e + 1
  -- divisibility in `O_C` is total, so it suffices to exclude `p ^ m ∣ θ (P'(z))`
  refine (dvd_total _ _).resolve_right fun h_dvd ↦ ?_
  apply pow_succ_padicValNat_not_dvd (p := p) (NeZero.ne k.e)
  -- the quotient can be taken in `S` modulo `E`: apply `exists_frobE_dvd_sub_of_dvd` to an
  -- `S`-linear retraction of `A_inf` onto `S`
  have h_theta_zero (r : Ainf) : thetaPhiInv 0 r = theta r := by
    simpa using thetaPhiInv_phi_pow 0 r
  have h_dvd_zero : thetaPhiInv 0 ((p ^ m : k.S) : Ainf) ∣
      thetaPhiInv 0 (aeval k.z (X ^ k.e - R).derivative).val := by simpa [h_theta_zero] using h_dvd
  -- (the type of `hx` is left to the elaborator: stated, it sends the check into long unfolding)
  obtain ⟨x, hx⟩ := k.exists_frobE_dvd_sub_of_dvd 0 k.coord₀ (p ^ m) _ h_dvd_zero
  rw [k.coord₀_coe] at hx
  -- `P'` and `p ^ m • rem x` have degree `< e` and are both remainders of `p ^ m * x` modulo `E`
  have h_deg : (X ^ k.e - R).derivative ∈ (WittFq k.f)[X]_k.e := by
    simp only [degreeLT, Submodule.mem_iInf, LinearMap.mem_ker, lcoeff_apply]
    intro i hi
    simp [coeff_derivative, coeff_X_pow, hR_deg (i + 1) (by omega), show i + 1 ≠ k.e by omega]
  -- the polynomials are left to unification: written out, elaboration times out
  have h_left : (⟨_, h_deg⟩ : (WittFq k.f)[X]_k.e) = rem (p ^ m * x) :=
    h_uniq (p ^ m * x) ⟨_, h_deg⟩ (dvd_sub_comm.mp hx)
  have h_mul : k.frobE 0 ∣ p ^ m * x - (p ^ m • rem x).val.aeval k.z := by
    simpa [mul_sub] using (h_rem x).mul_left (p ^ m)
  have h_right : p ^ m • rem x = rem (p ^ m * x) := h_uniq (p ^ m * x) _ h_mul
  have h_eq : (X ^ k.e - R).derivative = p ^ m • (rem x).val :=
    congrArg Subtype.val (h_left.trans h_right.symm)
  -- the coefficient of `X ^ (e - 1)` in `P'` is `e`, so `p ^ m` divides `e` in `Λ`
  have h_coeff : ((p ^ m : ℕ) : WittFq k.f) ∣ (k.e : WittFq k.f) := by
    have h_top : (X ^ k.e - R).derivative.coeff (k.e - 1) = (k.e : WittFq k.f) := by
      simp [coeff_derivative, hR_deg, NeZero.one_le]
    exact ⟨(rem x).val.coeff (k.e - 1), by rw [← h_top, h_eq, coeff_smul, nsmul_eq_mul]⟩
  -- pass from `Λ` to `O_C` by `θ`, and on to `ℕ` by `p`-adic norms
  have h_coeff_OC : ((p ^ m : ℕ) : OC) ∣ (k.e : OC) := by
    simpa using (theta.comp (algebraMap (WittFq k.f) Ainf)).map_dvd h_coeff
  have h_norm : ‖((k.e : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    simpa [← PadicComplex.norm_extends', valRingCp.dvd_iff_norm_le, norm_p_eq_inv] using h_coeff_OC
  exact_mod_cast (Padic.norm_int_le_pow_iff_dvd _ _).mp h_norm

lemma not_frobE_dvd_p (a : ℕ) : ¬(k.frobE a).val ∣ p := by simp [frobE_dvd_iff, NeZero.ne]

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

/-- The coordinate z is a Teichmüller lift, so φ^a z = z^(p^a). -/
lemma phi_pow_smul_z : φ ^ a • k.z.val = k.z ^ p ^ a := by simp [phi_pow_smul, k.z_eq_teichmuller]

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

variable {a}

namespace KummerChart

variable (g : k.galMonoid)

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

lemma galMonoid_smul_mem_hodgeFil (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n :=
  smul_mem_hodgeFil _ hx

lemma algebraMap_bicommutant_mem_valueField (b : k.bicommutant) :
    algebraMap k.bicommutant BdR b ∈ valueField a :=
  subset_adjoin _ _ ⟨(b, 1), by simp⟩

/-- The field `𝒦_a` is generated by the images of `S_B` and of `φ^{-a} S`. -/
lemma valueField_eq_adjoin_union :
    valueField a = IntermediateField.adjoin (localFieldOf k.subgroup)
      (Set.range (algebraMap k.bicommutant BdR) ∪ Set.range fun s : k.S ↦ phiInvToBdR a s) := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.forall_mem_range.mpr fun (b, s) ↦
      mul_mem (subset_adjoin _ _ (.inl ⟨b, rfl⟩)) (subset_adjoin _ _ (.inr ⟨s, rfl⟩)))
  · exact IntermediateField.adjoin_le_iff.mpr (Set.union_subset
      (Set.forall_mem_range.mpr algebraMap_bicommutant_mem_valueField)
      (Set.forall_mem_range.mpr phiInvToBdR_mem_valueField))

/-- The image in B_dR of an element `s` of S is the image of `s` under S_B → B_dR: both maps
factor through B^+. -/
private lemma algebraMap_ainf_eq_algebraMap_bicommutant (s : k.S) :
    algebraMap Ainf BdR s =
      algebraMap k.bicommutant BdR ⟨Chart.ainfToBPlus s, k.ainfToBPlus_mem_bicommutant s⟩ :=
  rfl

/-- The field `𝒦_0` is contained in `𝒦_a`. -/
lemma valueField_zero_le : valueField 0 ≤ valueField a := by
  rw [valueField_eq_adjoin_union (a := 0)]
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    (Set.forall_mem_range.mpr algebraMap_bicommutant_mem_valueField)
    (Set.forall_mem_range.mpr fun s ↦ ?_))
  -- At level `0` the image of `S` lies in the image of `S_B`.
  rw [show phiInvToBdR 0 (s : Ainf) = algebraMap Ainf BdR s by simp [phiInvToBdR],
    algebraMap_ainf_eq_algebraMap_bicommutant]
  exact algebraMap_bicommutant_mem_valueField _

/-- Let `g` and `t 0, …, t (m - 1)` be elements of the Galois monoid of the chart, that is, elements
(0, γ) of ℤ × Γ with γ in the subgroup Γ', each acting through γ. Let `x` be an element of `𝒦_a`
(the subfield of `B_dR` generated over the fixed field of Γ' by `S_B` and φ^{-a} S) that lies in
Fil⁰ = B_dR^+. Suppose that for every `s` in `S`, `φ^a E` divides `g (∑ l, t l s) - ∑ l, t l s` in
A_inf; then `g (∑ l, t l x) - ∑ l, t l x` lies in Fil¹ = t B_dR^+. -/
lemma smul_sub_mem_hodgeFil_of_valueField {m : ℕ} (t : Fin m → k.galMonoid)
    (hx : x ∈ valueField a) (hx_int : x ∈ hodgeFil 0)
    (hg : ∀ s : k.S,
      (k.frobE a : Ainf) ∣ g • ∑ l : Fin m, t l • (s : Ainf) - ∑ l : Fin m, t l • (s : Ainf)) :
    g • ∑ l : Fin m, t l • x - ∑ l : Fin m, t l • x ∈ hodgeFil 1 := by
  -- By density, `p ^ e * x ≡ r` modulo `hodgeFil 1` for some `e` and some `r` in `Ainf`.
  obtain ⟨y, hy⟩ : ∃ y : BdRPlus, algebraMap BdRPlus BdR y = x := by
    simpa using mem_hodgeFil.mp hx_int
  obtain ⟨e, r, hr⟩ : ∃ e : ℕ, ∃ r : Ainf,
      algebraMap Ainf BdRPlus xi ^ 1 ∣ p ^ e * y - algebraMap Ainf BdRPlus r :=
    y.exists_Ainf_approx 1
  -- Read this as a relation with coefficients `1`, `φ ^ a • r` between `p ^ e • x` and `-1`, and
  -- apply the retraction `k.coord₀ : Ainf → S` to the coefficients: `r` is replaced by `φ^{-a} s`.
  let s : k.S := k.coord₀ (φ ^ a • r)
  have h_rel : ∑ l : Fin 2, phiInvToBdR a (![1, φ ^ a • r] l) * ![p ^ e • x, -1] l ∈
      hodgeFil 1 := by
    simpa [phiInvToBdR, ← hy, sub_eq_add_neg, IsScalarTower.algebraMap_apply Ainf BdRPlus BdR] using
      algebraMap_mem_hodgeFil_iff_xi_pow_dvd.mpr hr
  have approx : p ^ e • x - phiInvToBdR a s ∈ hodgeFil 1 := by
    simpa [← sub_eq_add_neg] using sum_phiInvToBdR_map_mul_mem_of_mem_valueField k.coord₀
      ![p ^ e • x, -1]
      ![1, φ ^ a • r] (Fin.forall_fin_two.mpr ⟨nsmul_mem hx (p ^ e), neg_mem (one_mem _)⟩) h_rel
  -- By `hg` the claim holds for `φ^{-a} s`, hence for `p ^ e • x`; `p` is prime to `k.frobE a`.
  refine (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_p a) e).mp ?_
  have h_fix_s :
      phiInvToBdR a (g • ∑ l, t l • (s : Ainf) - ∑ l, t l • (s : Ainf)) ∈ hodgeFil 1 :=
    phiInvToBdR_mem_hodgeFil_one_iff.mpr (hg s)
  have approx_sum : ∑ l, t l • (p ^ e • x - phiInvToBdR a s) ∈ hodgeFil 1 :=
    sum_mem fun l _ ↦ galMonoid_smul_mem_hodgeFil (t l) approx
  have h_fix_approx : g • ∑ l, t l • (p ^ e • x - phiInvToBdR a s) ∈ hodgeFil 1 :=
    galMonoid_smul_mem_hodgeFil g approx_sum
  -- `p ^ e` times the claim is the sum of `h_fix_approx` and `h_fix_s` minus `approx_sum`
  simpa [mul_sub, mul_sum, smul_sum, smul_sub, ← sub_eq_add_neg] using
    sub_mem (add_mem h_fix_approx h_fix_s) approx_sum

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

/-! ### Saturation of a submodule -/

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-- The map induced by an O-linear `F : L → L'` sends the A_inf-span of the `1 ⊗ y`, y in L, into
the corresponding span for L'. -/
lemma wittMap_mem_ainfLattice (F : L.Carrier →ₗ[O.O] L'.Carrier) :
    x ∈ L.ainfLattice → L.wittMap L' F x ∈ L'.ainfLattice := fun hx ↦
  mapsTo_span (f := (L.wittMap L' F).restrictScalars Ainf) (by simp) hx

/-- Composing an invariant functional on `L'` with the map induced by `F` gives an invariant
functional on `L`. -/
lemma Hom.comp_wittMap_mem_forms {μ : L'.Functional} :
    μ ∈ L'.forms → μ ∘ₗ F.wittMap ∈ L.forms := by
  intro hμ t g
  -- `F.wittMap (1 ⊗ t) = 1 ⊗ F t`, and `F` commutes with `ρ g`.
  simpa [F.isIntertwining] using hμ (F t) g

/-- Let `F : L → L'` be an equivariant map of lattices with jump sets, and let
`F.wittMap : W(C^♭) ⊗ L → W(C^♭) ⊗ L'` be its extension of scalars. Then `F.wittMap` sends
`L.kisinAinf` into `L'.kisinAinf`. Here `kisinAinf` is the A_inf-module of those x in A_inf[1/τ] ⊗ L
with μ(φ^n x) ∈ B_dR^+ for all n ≥ 1 and all μ in `forms`. -/
lemma Hom.wittMap_mem_kisinAinf : x ∈ L.kisinAinf → F.wittMap x ∈ L'.kisinAinf := by
  rintro ⟨⟨r, hr, hrx⟩, h_fil⟩
  -- `F.wittMap` commutes with `r` and maps the lattice of `L` into that of `L'`.
  have h_lattice : r • F.wittMap x ∈ L'.ainfLattice := by
    simpa using wittMap_mem_ainfLattice F.toLinearMap hrx
  refine ⟨⟨r, hr, h_lattice⟩, fun n μ hμ ↦ ?_⟩
  -- `F.wittMap` commutes with `φ`, and `μ ∘ F.wittMap` is again invariant
  simpa [F.wittMap_smul] using h_fil n _ (F.comp_wittMap_mem_forms hμ)

/-- The map induced by an equivariant `F : L → L'` sends the Kisin module of L into that of L'. -/
lemma Hom.wittMap_mem_kisinModule (hx : x ∈ L.kisinModule) : F.wittMap x ∈ L'.kisinModule := by
  obtain ⟨hx_ainf, hx_value⟩ := hx
  exact ⟨F.wittMap_mem_kisinAinf hx_ainf, fun μ hμ ↦ hx_value _ (F.comp_wittMap_mem_forms hμ)⟩

/-! ### The projectors to the letters -/

/-- x lies in the part at the letter i exactly when ζ acts on it as the Teichmüller lift ω(i). -/
lemma mem_letterPart_iff_mulZeta :
    x ∈ letterPart i ↔ L.mulZeta.wittMap x = k.letterTeich i • x :=
  sub_eq_zero.trans (inv_smul_eq_iff (g := k.letterTeich.toHomUnits i))

/-- If `m` in ℤ × Γ sends ω(i)⁻¹ to ω(i')⁻¹, it carries the projector to the letter i into the
projector to the letter i'. -/
lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj, smul_comm m, smul_sum, smul_eq_val_smul, h_teich,
    frobGroup_smul_smul]
  | h_add x y hx hy => simp [hx, hy]

/-- An element `g` of the Galois monoid of the chart commutes with the projector to each letter. -/
lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by
  -- `g` comes from `Γ'`, which fixes the Teichmüller lift `letterTeich i⁻¹`
  obtain ⟨γ, hγ⟩ := g.property
  refine smul_letterProj ?_ x
  rw [← hγ]
  exact (fixes γ).1 _

/-- The projector to the letter i takes values in the part at the letter i. -/
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by
  -- Let `q` be the order of `k.Letter`. The geometric sum gives
  -- `(letterOp i - 1) * ∑ n < q, letterOp i ^ n = letterOp i ^ q - 1`, and `letterOp i ^ q = 1`
  -- because `ζ ^ q = 1` and `i⁻¹ ^ q = 1`.
  have hζ : O.ζ.val ^ Fintype.card k.Letter = 1 := by simpa using O.ζ.property
  have h_order (y : L.Ambient) : (L.letterOp i ^ Fintype.card k.Letter) y = y := by
    induction y using DiagTensor.induction with
    | h_mk a t => simp [← map_pow, hζ, map_one]
    | h_add y z hy hz => rw [map_add, hy, hz]
  change ((L.letterOp i - 1) * L.letterProj i) x = 0
  simp [letterProj, mul_geom_sum, h_order]

/-- x lies in the part at the letter i exactly when the projector to i fixes it. -/
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by
  constructor
  · -- if `letterOp i` fixes `x`, so do its powers, and `letterProj i` is their average
    intro hx
    simp_all [letterProj, End.pow_apply, letterPart, Function.iterate_fixed, sub_eq_zero,
      invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  · intro h_fixed
    simpa [h_fixed] using (letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i)

/-- The part at each letter is stable under the Galois monoid of the chart, in both directions. -/
lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i := by
  simp [mem_letterPart_iff_letterProj, k.galMonoid.smul_def, ← gal_smul_letterProj,
    smul_left_cancel_iff]

/-! ### Small facts on the Kisin module and the constants -/

/-! ### Invariant functionals and their conjugates -/

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

/-- For a unit `ω` and an integer `n`, the elements `ω ^ |n| - 1` and `ω ^ n - 1` are associated:
for negative `n` they differ by the unit `-ω ^ n`. -/
lemma associated_pow_natAbs_sub_one {R : Type*} [CommRing R] (ω : Rˣ) (n : ℤ) :
    Associated (ω.val ^ n.natAbs - 1) ((ω ^ n).val - 1) := by
  cases n with
  | ofNat m => simp
  | negSucc m => exact ⟨-ω⁻¹ ^ (m + 1), by simp [sub_mul, ← mul_pow]⟩

/-- If `g` in the Galois group `Γ'` of the chart multiplies `E` by `ω`, then `ω - 1` is divisible
by the product `k.zTau` of the coordinate `z` with the element `τ = [ε^{1/p}] - 1` of `A_inf`. -/
lemma zTau_dvd_sub_one_of_mul_eq_smul_E {g : k.subgroup} {ω : Ainf}
    (hω : k.E.val * ω = toGp g.val • k.E.val) : k.zTau ∣ ω - 1 := by
  have h_dvd : k.zTau * k.E.val ∣ toGp g.val • k.E.val - k.E.val :=
    zTau_mul_E_dvd_smul_sub ⟨inr g.val, g, rfl⟩ k.E
  rwa [← hω, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at h_dvd

/-- Let `g` in the Galois group `Γ'` of the Kummer chart multiply the coordinate `z` by
`[ε] ^ p ^ a` and `E` by `ω`. Then `θ (ω - 1)` divides `p ^ (d + a) θ(δ)` in `O_C`. Here `θ` is
Fontaine's map `A_inf → O_C`, `δ = k.zTau` is the product of `z` with the element
`τ = [ε^{1/p}] - 1` of `A_inf`, and `d = differentBound` bounds the different of the chart. -/
lemma theta_sub_one_dvd_pow_mul_theta_zTau {g : k.subgroup} {ω : Ainf}
    (hz : toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp g.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by
  -- Apply Taylor's formula at `z` to a polynomial `F` with `F(z) = E G` and
  -- `θ F'(z) ∣ p ^ differentBound`, divide by `E` and apply `θ`.
  obtain ⟨F, ⟨G, hG : aeval k.z F = k.E * G⟩, hF'⟩ := k.exists_derivative_dvd_p_pow
  obtain ⟨u, hu⟩ : ∃ u : Ainfˣ, k.E.val * tau * u = mu := k.associated_E_mul_tau_mu
  let w : Ainf :=
    tau * u * (∑ j ∈ Finset.range (p ^ a), WittVector.teichmuller p epsTilt ^ j) * k.z.val
  have h_diff : toGp g.val • k.z.val - k.z.val = k.E.val * w := by
    rw [hz, ← sub_one_mul, ← mul_geom_sum, ← mu, ← hu]
    ring
  have h_theta_w : theta w = theta tau * theta u * p ^ a * theta k.z := by simp [w]
  have h_aeval : aeval (toGp g.val • k.z.val) F = toGp g.val • aeval k.z.val F :=
    aeval_algHom_apply (AlgHom.mk (toRingHom (Gp p) Ainf (toGp g.val)) (fixes g).1) k.z.val F
  obtain ⟨r, h_taylor⟩ : ∃ r : Ainf, aeval (k.z.val + k.E.val * w) F =
      aeval k.z.val F + aeval k.z.val F.derivative * (k.E.val * w) + r * (k.E.val * w) ^ 2 := by
    obtain ⟨r, hr⟩ := (F.map (algebraMap (WittFq k.f) Ainf)).binomExpansion k.z.val (k.E.val * w)
    exact ⟨r, by simpa only [derivative_map, eval_map_algebraMap] using hr⟩
  have h_div : ω * toGp g.val • G.val =
      G.val + (aeval k.z F.derivative).val * w + k.E.val * (r * w ^ 2) := by
    rw [add_eq_of_eq_sub' h_diff.symm, h_aeval] at h_taylor
    have hFz : aeval k.z.val F = k.E.val * G.val := by simp [hG]
    simp only [hFz, aeval_subalgebra_coe, smul_mul', ← hω] at h_taylor ⊢
    apply mul_left_cancel₀ k.E_ne_zero
    linear_combination h_taylor
  -- `θ` kills `E`, and `g` fixes `θ G`
  have h_theta : theta (ω - 1) * theta G = theta (aeval k.z F.derivative).val * theta w := by
    simpa [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes g), sub_mul, sub_eq_iff_eq_add'] using
      congrArg theta h_div
  calc theta (ω - 1) ∣ theta (aeval k.z F.derivative).val * theta w := Dvd.intro _ h_theta
    _ ∣ p ^ k.differentBound * theta w := mul_dvd_mul_right hF' _
    _ = p ^ (k.differentBound + a) * theta k.zTau * theta u := by
      rw [h_theta_w, zTau, map_mul]
      ring
    _ ∣ p ^ (k.differentBound + a) * theta k.zTau := (u.isUnit.map theta).mul_right_dvd.2 dvd_rfl

/-- Let `r` in `A_inf` be divisible by `k.zTau`, the product of the coordinate `z` of the Kummer
chart with the element `τ = [ε^{1/p}] - 1` of `A_inf`. Then `p θ(r) θ(z)` divides `θ(r) ^ p` in
`O_C`, for Fontaine's map `θ : A_inf → O_C`. -/
lemma p_mul_theta_mul_theta_z_dvd_pow {r : Ainf} (hr : k.zTau ∣ r) :
    p * theta r * theta k.z ∣ theta r ^ p := by
  -- For `r = τ z d`: `p θτ ∣ θτ ^ p` as `(θτ + 1) ^ p = 1`, and `θz ^ 2 ∣ θz ^ p`, `θd ∣ θd ^ p`.
  obtain ⟨d, rfl⟩ := hr
  have h_root : (theta tau + 1) ^ p = 1 := by
    simp [tau, ← map_pow, show PreTilt.untilt (epsRoot ^ p) = 1 from untilt_epsTilt]
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq P.out (theta tau) 1
  have h_tau : p * theta tau ∣ theta tau ^ p := ⟨-t, by linear_combination h_root - ht⟩
  calc p * theta (k.zTau * d) * theta k.z
      = p * theta tau * theta k.z ^ 2 * theta d := by
        rw [zTau, map_mul, map_mul]
        ring
    _ ∣ theta tau ^ p * theta k.z ^ p * theta d ^ p :=
        mul_dvd_mul (mul_dvd_mul h_tau (pow_dvd_pow _ P.out.two_le))
          (dvd_pow_self _ P.out.ne_zero)
    _ = theta (k.zTau * d) ^ p := by rw [zTau, map_mul, map_mul, mul_pow, mul_pow]

/-- For the product `k.zTau` of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1` in `A_inf`,
the image under `θ` divides `p ^ (2 a)` times the image under `thetaPhiInv a = θ ∘ φ^{-a}`. -/
lemma theta_zTau_dvd_pow_mul_thetaPhiInv :
    theta k.zTau ∣ p ^ (2 * a) * thetaPhiInv a k.zTau := by
  cases a with
  | zero => simp [thetaPhiInv]
  | succ a =>
    have h_sq : theta k.zTau ∣ p ^ 2 := by
      grw [zTau, map_mul, k.theta_z_dvd_p, tau_dvd_xi_sub_p]
      simp [sq]
    exact (h_sq.trans (pow_dvd_pow _ (by lia))).mul_right _

/-- For an integer n ≠ 0 there are g in the Galois group Γ' of the Kummer chart (`k.galMonoid`), a
unit ω of A_inf and υ, X in A_inf that form a depth step at p_a = φ^a(E): g p_a = ω p_a, g acts
trivially on the ring S = Λ⟦z⟧ of the chart modulo p_a, υX ≡ p^c modulo p_a, and δX = ω^n − 1. Here
δ = `k.zTau` is the product of the coordinate z with the element τ = [ε^{1/p}] − 1 of A_inf. The
exponent c = `cost a n` is v_p(n) + d + 3a, where d = `k.differentBound` is 0 if the ramification
index e of the chart is 1, and v_p(e) + 1 otherwise. -/
lemma exists_isDepthStep (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf), IsDepthStep a n g ω υ X := by
  -- Take `g` with `g z = [ε] ^ p ^ a z` and `g E = E ω`; the unit asked for is `φ ^ a ω`. Taylor's
  -- formula bounds `θ ω - 1`, `lifting_the_exponent` bounds `θ (ω ^ n - 1)`, and cancelling
  -- `θ φ⁻ᵃ zTau ≠ 0` shows that `θ φ⁻ᵃ X` divides `p ^ cost`; `υ` lifts the quotient.
  obtain ⟨g, hz⟩ : ∃ g : k.subgroup,
      toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val :=
    k.exists_smul_z (p ^ a)
  obtain ⟨ω, hω⟩ : ∃ ω : Ainfˣ, k.E.val * ω = toGp g.val • k.E.val :=
    k.associated_smul_E (toGp g.val)
  have h_dvd : k.zTau ∣ ω - 1 := zTau_dvd_sub_one_of_mul_eq_smul_E hω
  have h_assoc := associated_pow_natAbs_sub_one ω n
  obtain ⟨X, hX⟩ : k.zTau ∣ φ ^ a • ((ω ^ n).val - 1) := by
    have h_dvd_zpow : k.zTau ∣ (ω ^ n).val - 1 :=
      (h_dvd.trans (sub_one_dvd_pow_sub_one ω.val n.natAbs)).trans h_assoc.dvd
    exact (k.zTau_dvd_phi_pow_smul a).trans
      (_root_.map_dvd (toRingHom (FrobGroup Γ) Ainf (φ ^ a)) h_dvd_zpow)
  have h_lte : theta (ω ^ n.natAbs - 1) ∣ p ^ padicValNat p n.natAbs * theta (ω - 1) :=
    lifting_the_exponent theta_surjective ω k.z k.not_isUnit_z (dvd_of_mul_left_dvd h_dvd)
      (p_mul_theta_mul_theta_z_dvd_pow h_dvd) (Int.natAbs_ne_zero.2 hn)
  have hX_dvd : thetaPhiInv a X ∣ p ^ cost a n := by
    have h_ne : thetaPhiInv a k.zTau ≠ 0 := mt frobE_dvd_iff.2 (not_frobE_dvd_zTau a)
    rw [← mul_dvd_mul_iff_left h_ne]
    calc thetaPhiInv a k.zTau * thetaPhiInv a X
        = theta ((ω ^ n).val - 1) := by rw [← map_mul, ← hX, thetaPhiInv_phi_pow]
      _ ∣ p ^ padicValNat p n.natAbs *
          (p ^ (k.differentBound + a) * (p ^ (2 * a) * thetaPhiInv a k.zTau)) := by
        grw [h_assoc.dvd', h_lte, theta_sub_one_dvd_pow_mul_theta_zTau a hz hω,
          theta_zTau_dvd_pow_mul_thetaPhiInv a]
      _ = thetaPhiInv a k.zTau * p ^ cost a n := by
        rw [cost, padicValInt]
        ring
  obtain ⟨υ, hυ⟩ : ∃ υ : Ainf, (p : OC) ^ cost a n = thetaPhiInv a X * theta υ :=
    theta_surjective.exists.1 hX_dvd
  let g' : k.galMonoid := ⟨inr g.val, g, rfl⟩
  have hg' (r : Ainf) : g' • r = toGp g.val • r := JumpLattice.inr_smul g.val
  let ω' : Ainfˣ := Units.map (toRingHom (FrobGroup Γ) Ainf (φ ^ a)).toMonoidHom ω
  refine ⟨g', ω', φ ^ a • υ, X, ?_, fun s ↦ ?_, ?_, ?_⟩
  · rw [val_frobE, smul_phi_pow_comm, hg', ← hω]
    simp [ω', mul_comm]
  · -- it is enough that `g z ≡ z`, and `[ε] ^ p ^ a = φ ^ a [ε] ≡ 1` modulo `p_a`
    have hz_dvd : (k.frobE a).val ∣ toGp g.val • k.z.val - k.z.val := by
      simp [hz, frobE_dvd_iff, ← iterate_frobEnd_teichmuller, ← phi_pow_smul]
    rw [hg']
    exact k.dvd_smul_sub_of_fixesLambda hz_dvd (fixes g).1 s
  · simp [frobE_dvd_iff, hυ, mul_comm]
  · simp [ω', ← hX, smul_sub, ← map_zpow]

omit [KummerChart Γ] in
/-- The image under `thetaPhiInv a = θ ∘ φ^{-a}` of the Teichmüller lift `[ε]` of
`epsTilt = (1, ζ_p, ζ_{p²}, …)` is a primitive `p ^ a`-th root of unity. -/
lemma isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt :
    IsPrimitiveRoot (thetaPhiInv a (WittVector.teichmuller p epsTilt)) (p ^ a) := by
  let s : Multiplicative ℚ := .ofAdd ((p : ℚ) ^ a)⁻¹
  have h_image : (epsPow s).untilt = thetaPhiInv a (WittVector.teichmuller p epsTilt) := by
    simp [s, ← theta_teichmuller, ← thetaPhiInv_phi_pow a, phi_pow_smul, ne, ← map_pow,
      ← ofAdd_nsmul]
  have h_den : s.toAdd.den = p ^ a := by simp [s, ne]
  simpa only [h_image, h_den] using isPrimitiveRoot_untilt_epsPow s

/-- If `ζ` is a primitive `q`-th root of unity in a domain, `q ∣ N` and `q ∤ m`, then the sum of
`(ζ ^ m) ^ l` over `l < N` vanishes. -/
lemma sum_pow_eq_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {q N m : ℕ} (hζ : IsPrimitiveRoot ζ q) (hN : q ∣ N) (hm : ¬q ∣ m) :
    ∑ l : Fin N, (ζ ^ m) ^ l.val = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.2 (mt (hζ.pow_eq_one_iff_dvd m).1 hm) : ζ ^ m - 1 ≠ 0)
  rw [← sum_range, mul_geom_sum, pow_right_comm, (hζ.pow_eq_one_iff_dvd N).2 hN]
  simp

/-- The Galois elements for the step n = 0 of the depth lemma. There are p^c elements t_l of the
Galois group Γ' of the chart (`k.galMonoid`) such that for every s in the ring S of the chart and
every g in Γ' one has g(∑_l t_l s) ≡ ∑_l t_l s modulo p_a = φ^a(E) (`k.frobE a`). The exponent
c = `cost a 0` is d + 3a, where d = `k.differentBound` is 0 if the ramification index e of the chart
is 1, and v_p(e) + 1 otherwise. -/
lemma exists_frobE_dvd_smul_sum_sub_sum (a : ℕ) :
    ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
      (k.frobE a).val ∣
        g • ∑ l : Fin (p ^ cost a 0), t l • s.val - ∑ l : Fin (p ^ cost a 0), t l • s.val := by
  -- Modulo `k.frobE a`, that is after `thetaPhiInv a`, write `s` as a polynomial `∑ w m • z ^ m`.
  -- The element `t l` multiplies `z` by `ζ ^ l`, with `ζ` a primitive `p ^ a`-th root of unity,
  -- so the sum over `l` keeps only the `m` divisible by `p ^ a`; `k.galMonoid` fixes these terms.
  obtain ⟨t, ht⟩ : ∃ t : ℕ → k.subgroup, ∀ l : ℕ,
      toGp (t l).val • k.z.val = WittVector.teichmuller p epsTilt ^ l * k.z.val :=
    Classical.skolem.1 k.exists_smul_z
  refine ⟨fun l ↦ ⟨_, t l, rfl⟩, ?_⟩
  rintro ⟨_, g, rfl⟩ s
  obtain ⟨w, hw⟩ : ∃ w : Fin (p ^ a * k.e) → WittFq k.f,
      thetaPhiInv a s = ∑ m : Fin (p ^ a * k.e), thetaPhiInv a (w m • k.z.val ^ m.val) := by
    simpa [frobE_dvd_iff, k.dvd_iff_coe_dvd, sub_eq_zero] using k.exists_dvd_sub_sum_z_pow a rfl s
  let avg (y : OC) : OC := ∑ l : Fin (p ^ cost a 0), toGp (t l).val • y
  let term (m : Fin (p ^ a * k.e)) : OC := thetaPhiInv a (w m • k.z.val ^ m.val)
  suffices h_term : ∀ m : Fin (p ^ a * k.e), toGp g.val • avg (term m) = avg (term m) by
    have h_avg : avg (thetaPhiInv a s) = ∑ m : Fin (p ^ a * k.e), avg (term m) := by
      simpa only [avg, hw, smul_sum] using sum_comm
    have h_fix : toGp g.val • avg (thetaPhiInv a s) = avg (thetaPhiInv a s) := by
      simp only [h_avg, smul_sum, h_term]
    simpa [avg, frobE_dvd_iff, sub_eq_zero] using h_fix
  intro m
  by_cases h_dvd : p ^ a ∣ m
  · -- `z ^ p ^ a = φ ^ a z` has image `θ z`, which all of `k.galMonoid` fixes
    obtain ⟨n, hn⟩ := h_dvd
    simp only [avg, term, hn, pow_mul, ← phi_pow_smul_z]
    simp [smul_def', ← thetaPhiInv_smul, fixes]
  · -- `ζ ^ m ≠ 1` and `a ≤ cost a 0`, so the geometric sum vanishes, and both sides with it
    let ζ : OC := thetaPhiInv a (WittVector.teichmuller p epsTilt)
    have h_geom : ∑ l : Fin (p ^ cost a 0), (ζ ^ m.val) ^ l.val = 0 :=
      sum_pow_eq_zero_of_isPrimitiveRoot (isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt a)
        (pow_dvd_pow p (by simp +arith [cost])) h_dvd
    have h_eigen (l : ℕ) : toGp (t l).val • term m = (ζ ^ m.val) ^ l * term m := by
      simp [ht, ζ, term, pow_right_comm _ _ m.val, ← thetaPhiInv_smul, mul_pow, smul_def', fixes,
        mul_left_comm]
    simp [avg, h_eigen, ← sum_mul, h_geom]

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := rfl

/-- The scalar extension `F.wittMap` to W(C^♭) of a map F: L → L′ of lattice data sends
`L.kisinLoc`, the Kisin module with all φ^a E inverted, into `L'.kisinLoc`. -/
lemma Hom.wittMap_mem_kisinLoc {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLoc) : F.wittMap x ∈ L'.kisinLoc := by
  -- `F.wittMap` respects the Kisin modules, and `φ^a E` can be cancelled in `L'.kisinLoc`.
  refine kisinLoc_induction (C := fun y : L.Ambient ↦ F.wittMap y ∈ L'.kisinLoc) hx
    (fun y hy ↦ kisinModule_le_kisinLoc (F.wittMap_mem_kisinModule hy)) fun a y _ h_smul ↦ ?_
  have h_unit : k.frobEUnit a ^ (1 : ℤ) • F.wittMap y ∈ L'.kisinLoc := by
    simpa [smul_def'] using h_smul
  exact frobEUnit_zpow_smul_mem_kisinLoc_iff.mp h_unit

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- An element with orders `c` also has all smaller orders `c'`; only the values at the
jumps are compared. -/
lemma mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' :=
  mem_withOrders_of_mem_hodgeFil hx fun a u hu h_lt ↦ absurd h_lt (h_le a u hu).not_gt

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-- For x in `L.kisinLocAinf`, a form μ (Γ'-equivariant on 1 ⊗ L) and g in Γ', the map
`L.valueAt a μ` = μ ∘ φ^{−a} sends gx − x to gv − v, where v is its value on x. -/
lemma valueAt_smul_sub {a : ℕ} {μ : L.Functional} {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) :
    L.valueAt a μ (g • x - x) = g • L.valueAt a μ x - L.valueAt a μ x := by
  have h_comm : (φ ^ a)⁻¹ • g • x = g • (φ ^ a)⁻¹ • x := by
    simp [inv_smul_eq_iff, ← smul_phi_pow_comm]
  rw [map_sub, valueAt_def, valueAt_def, h_comm,
    form_gal_smul g hμ (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan hx))]

/-- If x has orders c at the letter i and g lies in the Galois group Γ' of the chart, then gx − x
has orders c at i. -/
lemma smul_sub_mem_withOrders (hx : x ∈ L.withOrders i c) (g : k.galMonoid) :
    g • x - x ∈ L.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
    sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩
  rw [valueAt_smul_sub h_span hμ.1]
  exact sub_mem (galMonoid_smul_mem_hodgeFil g (h_exp a u hu μ hμ)) (h_exp a u hu μ hμ)

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

/-- The element τ^h multiplies the A_inf-span `L.ainfLattice` of 1 ⊗ L into `L.kisinAinf`, the
A_inf-span of the Kisin module. Here τ = `tau` is [ε^{1/p}] − 1, and h = `L.jumpBound` is the least
natural number with all Hodge–Tate jumps of L over Γ' in [−h, h]. This is a part of
`frame_theorem`. -/
lemma tau_pow_smul_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.ainfLattice) :
    tau ^ L.jumpBound • x ∈ L.kisinAinf :=
  L.frame_theorem.tau_pow_smul_mem_kisinAinf x hx

/-- Let L be a Galois lattice over the Kummer chart and a ≥ 0. Let μ be a form, that is, an
A_inf-linear map `L.Ambient` = W(C^♭) ⊗ L → B_dR that is Γ'-equivariant on 1 ⊗ L, and let x lie in
the Kisin module `L.kisinLoc` with all φ^b E inverted. Then the value `valueAt a μ x` = μ(φ^{−a}x)
lies in `valueField a`, the subfield of B_dR generated over the fixed field of Γ' by the images of
the ring `k.bicommutant` and of φ^{−a}S. -/
lemma valueAt_mem_valueField {a : ℕ} {μ : L.Functional} {x : L.Ambient} (hμ : μ ∈ L.forms)
    (hx : x ∈ L.kisinLoc) : valueAt a μ x ∈ valueField a := by
  -- Some `ρ = φ ^ a (τ ^ jumpBound r) ≠ 0` has `ρ x = ∑ (φ ^ a t l) (φ ^ a v l)` with
  -- `v l ∈ L.kisinLoc`. A coordinate `f` with `f ρ ≠ 0` turns this into a relation over `k.S`, to
  -- be solved for `valueAt a μ x` in the field `valueField a`.
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ nonZeroDivisors Ainf, r • (φ ^ a)⁻¹ • x ∈ L.ainfLattice :=
    smul_mem_fracSpan (φ ^ a)⁻¹ (kisinLocAinf_le_fracSpan (mem_kisinLocAinf_of_mem_kisinLoc hx))
  obtain ⟨n, t, v, hv⟩ : ∃ (n : ℕ) (t : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ l : Fin n, t l • (v l).val = tau ^ L.jumpBound • r • (φ ^ a)⁻¹ • x :=
    mem_span_set'.1 (span_kisinLoc.ge (mem_saturateBy_of_mem (tau_pow_smul_mem_kisinAinf hrx)))
  let ρ : Ainf := φ ^ a • (tau ^ L.jumpBound * r)
  have hρx : ρ • x = ∑ l : Fin n, (φ ^ a • t l) • φ ^ a • (v l).val := by
    simpa [ρ, smul_sum, frobGroup_smul_smul, smul_smul] using
      congrArg (fun y : L.Ambient ↦ φ ^ a • y) hv.symm
  obtain ⟨f, hf⟩ : ∃ f : Ainf →ₗ[k.S] k.S, f ρ ≠ 0 := by
    have hρ_ne : ρ ≠ 0 := by simp [ρ, smul_eq_zero_iff_eq, nonZeroDivisors.ne_zero hr]
    exact (not_forall.1 (mt k.adicBasis.eq_zero_of_coord hρ_ne)).elim fun j hj ↦ ⟨_, hj⟩
  have h_rel : f ρ • x = ∑ l : Fin n, f (φ ^ a • t l) • φ ^ a • (v l).val := by
    -- the relation `-ρ x + ∑ (φ ^ a t l) (φ ^ a v l) = 0`, indexed by `Option (Fin n)`
    let w : Option (Fin n) → L.Ambient := fun l ↦ l.elim x fun l ↦ φ ^ a • (v l).val
    let b : Option (Fin n) → Ainf := fun l ↦ l.elim (-ρ) fun l ↦ φ ^ a • t l
    have hw : ∀ l : Option (Fin n), w l ∈ L.kisinLoc :=
      Option.forall.2 ⟨hx, fun l ↦ phi_pow_smul_mem_kisinLoc (v l).prop⟩
    have h_zero : ∑ l, b l • w l = 0 := by simpa [b, w, neg_add_eq_zero] using hρx
    simpa [b, w, neg_add_eq_zero] using sum_map_smul_eq_zero_of_mem_kisinLoc f hw h_zero
  have h_val : valueAt a μ x =
      (phiInvToBdR a (f ρ))⁻¹ * ∑ l : Fin n, phiInvToBdR a (f (φ ^ a • t l)) * μ (v l) := by
    have h_phi (y : L.Ambient) : valueAt a μ (φ ^ a • y) = μ y := by simp [valueAt]
    rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hf)]
    simpa [smul_eq_val_smul, h_phi] using congrArg (valueAt a μ) h_rel
  have h_field (l : Fin n) : μ (v l) ∈ valueField a := by
    obtain ⟨-, h_values⟩ := (v l).prop
    exact valueField_zero_le (h_values μ hμ)
  rw [h_val]
  exact mul_mem (inv_mem (phiInvToBdR_mem_valueField _))
    (sum_mem fun l _ ↦ mul_mem (phiInvToBdR_mem_valueField _) (h_field l))

/-- The retraction `coordRetract` sends a·x to λ₀(a)·x for a in A_inf and x in `L.kisinLoc`, where
λ₀ = `k.coord₀`: A_inf → S is the coordinate that is the identity on S. -/
lemma coordRetract_smul (a : Ainf) {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hax : a • x ∈ L.kisinLocAinf) : (coordRetract ⟨a • x, hax⟩).val = k.coord₀ a • x :=
  L.exists_coordRetract.choose_spec a x hx hax

/-- Let v_i be finitely many elements of `L.kisinLoc` and a_i elements of A_inf, and let
y = ∑ a_i v_i in the A_inf-span `L.kisinLocAinf`. Then the retraction `coordRetract` sends y to
∑ λ₀(a_i) v_i, where λ₀ = `k.coord₀`: A_inf → S is the coordinate that is the identity on S. -/
lemma coordRetract_sum {ι : Type*} [Fintype ι] {a : ι → Ainf} {v : ι → L.Ambient}
    (hv : ∀ i : ι, v i ∈ L.kisinLoc) {y : L.kisinLocAinf} (hy : ∑ i : ι, a i • v i = y.val) :
    (coordRetract y).val = ∑ i : ι, k.coord₀ (a i) • v i := by
  have h_mem (i : ι) : a i • v i ∈ L.kisinLocAinf :=
    smul_mem _ (a i) (mem_kisinLocAinf_of_mem_kisinLoc (hv i))
  obtain rfl : y = ∑ i : ι, ⟨a i • v i, h_mem i⟩ := Subtype.ext (by simp [← hy])
  simp [coordRetract_smul _ (hv _)]

/-- The retraction `coordRetract` from the A_inf-span `L.kisinLocAinf` to `L.kisinLoc` is the
identity on `L.kisinLoc`. -/
lemma coordRetract_of_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hx_span : x ∈ L.kisinLocAinf) : (coordRetract ⟨x, hx_span⟩).val = x := by
  simpa using coordRetract_smul 1 hx (smul_mem _ 1 hx_span)

/-- The retractions `coordRetract` commute with a map F: L → L′ of lattice data: if the scalar
extension `F.wittMap` of F to W(C^♭) sends y to y′, then it sends the retraction of y to the
retraction of y′. -/
lemma Hom.wittMap_coordRetract {L' : JumpLattice O} (F : L.Hom L') (y : L.kisinLocAinf)
    (y' : L'.kisinLocAinf) (hyy' : F.wittMap y = y') :
    F.wittMap (coordRetract y) = coordRetract y' := by
  -- Both sides are computed on an expansion of `y` in elements of `L.kisinLoc` and on its image.
  obtain ⟨n, a, v, hy⟩ : ∃ (n : ℕ) (a : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ i : Fin n, a i • (v i).val = y.val := mem_span_set'.1 (span_kisinLoc.ge y.prop)
  have hy' : ∑ i : Fin n, a i • F.wittMap (v i) = y' := by simp [← hyy', ← hy]
  simp [coordRetract_sum (fun i ↦ (v i).prop) hy,
    coordRetract_sum (fun i ↦ F.wittMap_mem_kisinLoc (v i).prop) hy']

/-! ### The gap rule and depth -/

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.Submodule _root_.DistribSMul _root_.algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

/-- If `y` in `B_dR` is fixed modulo `hodgeFil n` by the Galois group `k.galMonoid` of the chart,
then `y` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_const_sub_mem_hodgeFil_of_smul_sub_mem {y : BdR}
    (h_fix : ∀ g : k.galMonoid, g • y - y ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, y - c ∈ hodgeFil n :=
  BdR.exists_sub_mem_of_smul_sub_mem k.subgroup (hodgeFil n) fun γ ↦
    h_fix ⟨FrobGroup.inr γ.val, γ, rfl⟩

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ` on `g • x - x` lies in `hodgeFil n` for all `g` in `k.galMonoid`, then the value on
`x` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_valueAt_sub_mem_hodgeFil {μ : L.Functional} (hx : x ∈ L.kisinLocAinf)
    (hμ : μ ∈ L.forms) (h_smul_sub : ∀ g : k.galMonoid, valueAt a μ (g • x - x) ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n :=
  exists_const_sub_mem_hodgeFil_of_smul_sub_mem fun g ↦ by
    simpa only [valueAt_smul_sub hx hμ] using h_smul_sub g

/-- The Galois group `k.galMonoid` of the chart fixes the image in `B_dR` of its fixed field
`localFieldOf k.subgroup`. -/
lemma galMonoid_smul_localFieldOf (c : localFieldOf k.subgroup) (g : k.galMonoid) :
    g • (c : BdR) = c := by
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, FrobGroup.inr γ.val = g.val := g.prop
  have h_fix : toGp γ.val (c : PadicAlgCl p) = c := mem_localFieldOf.1 c.prop γ
  change g • ((c : PadicAlgCl p) : BdR) = ((c : PadicAlgCl p) : BdR)
  rw [galMonoid_smul_eq_toGp_smul hγ, BdR.smul_algebraMap_padicAlgCl, h_fix]

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ x` is congruent modulo `hodgeFil n` to a constant `c` in the fixed field of `Γ'`, then
the value on `g • x - x` lies in `hodgeFil n` for every `g` in `k.galMonoid`. -/
lemma valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem {μ : L.Functional}
    {c : localFieldOf k.subgroup}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) (h_close : valueAt a μ x - c ∈ hodgeFil n)
    (g : k.galMonoid) : valueAt a μ (g • x - x) ∈ hodgeFil n := by
  -- `g` fixes `c`, so the value is `g • (v - c) - (v - c)` for `v = valueAt a μ x`.
  simpa only [valueAt_smul_sub hx hμ, smul_sub, galMonoid_smul_localFieldOf,
    sub_sub_sub_cancel_right] using sub_mem (galMonoid_smul_mem_hodgeFil g h_close) h_close

/-- If `t` in `k.galMonoid` (an element of `Γ'`) acts trivially on the ring `S` of the chart modulo
`p_a = k.frobE a`, then it fixes modulo `hodgeFil 1` every `y` of `hodgeFil 0 = B_dR⁺` in the
subfield `valueField a`. -/
lemma smul_sub_mem_hodgeFil_one_of_mem_valueField {t : k.galMonoid} {y : BdR}
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_int : y ∈ hodgeFil 0) : t • y - y ∈ hodgeFil 1 := by
  -- the case of the one-element family `![1]`
  simpa using smul_sub_mem_hodgeFil_of_valueField t ![1] hy_field hy_int (by simpa using ht)

/-- Let `t` in the Galois group `Γ'` multiply `p_a = k.frobE a = φ^a E` by a unit `ω` and act
trivially modulo `p_a` on the ring `k.S = Λ⟦z⟧ ⊆ A_inf` of the Kummer chart. Let `y` lie in the
step `hodgeFil n = Filⁿ B_dR` and in `k.valueField a`, the subfield of `B_dR` generated over the
fixed field of `Γ'` by the images of `k.bicommutant` and of `φ^{-a} S`. Then `t • y` is congruent
modulo `hodgeFil (n + 1)` to `y` times the image `phiInvToBdR a (ω ^ n)` of `φ^{-a} (ω ^ n)`. -/
lemma smul_sub_phiInvToBdR_mul_mem_hodgeFil_succ {a : ℕ} {n : ℤ} {t : k.galMonoid} {ω : Ainfˣ}
    {y : BdR} (hω : t • (k.frobE a).val = ω.val * (k.frobE a).val)
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_fil : y ∈ hodgeFil n) :
    t • y - phiInvToBdR a (ω ^ n).val * y ∈ hodgeFil (n + 1) := by
  -- With `π` the image of `p_a`, the element `w = π ^ (-n) * y` lies in `hodgeFil 0`, so `t` fixes
  -- it modulo `hodgeFil 1`. Multiply by `t π ^ n = ω ^ n π ^ n`.
  let π : BdR := phiInvToBdR a (k.frobE a)
  let w : BdR := π ^ (-n) * y
  have hw : π ^ n * w = y := by simp [w, π, zpow_ne_zero]
  have hw_int : w ∈ hodgeFil 0 := by
    simpa [w, π] using mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil a (-n)) hy_fil
  have h_fix : t • w - w ∈ hodgeFil 1 := smul_sub_mem_hodgeFil_one_of_mem_valueField ht
    (mul_mem (zpow_mem (phiInvToBdR_mem_valueField _) _) hy_field) hw_int
  have h_smul : t • π = phiInvToBdR a ω.val * π := by simp [π, hω]
  have h_unit : phiInvToBdR a (ω ^ n).val = phiInvToBdR a ω.val ^ n :=
    map_zpow ((phiInvToBdR a : Ainf →* BdR).comp (Units.coeHom Ainf)) ω n
  have h_smul_zpow : t • π ^ n = phiInvToBdR a (ω ^ n).val * π ^ n := by
    rw [h_unit, ← mul_zpow, ← h_smul]
    exact map_zpow₀ (MulSemiringAction.toRingHom k.galMonoid BdR t) π n
  have h_scale : t • π ^ n * (t • w - w) = t • y - phiInvToBdR a (ω ^ n).val * y := by
    rw [mul_sub, ← smul_mul', h_smul_zpow, mul_assoc, hw]
  rw [← h_scale]
  exact mul_mem_hodgeFil (galMonoid_smul_mem_hodgeFil t (phiInvToBdR_frobE_zpow_mem_hodgeFil a n))
    h_fix

lemma depthStepOperator_apply (e : ℕ) (υ : Ainf) {m : ℕ} (t : Fin m → k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ t x = p ^ e • x + ∑ l : Fin m, υ • k.zTauUnit⁻¹ • (t l • x - x) :=
  rfl

lemma depthStepOperator_singleton (e : ℕ) (υ : Ainf) (t : k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ ![t] x = p ^ e • x + υ • k.zTauUnit⁻¹ • (t • x - x) := by
  simp [depthStepOperator_apply]

/-- One step of depth at `p_a = φ^a E` for `n ≠ 0`. There are `t` in the Galois group `Γ'` of the
Kummer chart and `υ` in `A_inf` such that the operator
`L.depthStepOperator e υ ![t] = p ^ e + υ (t - 1) / δ` on `W(C^♭) ⊗ L` has the property below. Here
`δ = k.zTau` is the product of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1`, and
`e = cost a n = v_p(n) + d + 3a`, where `d = k.differentBound` is `0` or `v_p(e_k) + 1` as the
ramification index `e_k` of the chart is `1` or not. Let `x` lie in the Kisin module `L.kisinLoc`
with all `φ^b E` inverted, and let `μ` in `L.forms` be an `A_inf`-linear map from `W(C^♭) ⊗ L` to
`B_dR` that is `Γ'`-equivariant on `1 ⊗ L`. If its value `valueAt a μ x = μ (φ^{-a} x)` is congruent
modulo `hodgeFil n = Filⁿ B_dR` to a constant `c` in the fixed field `localFieldOf k.subgroup`,
then its value on the image of `x` is congruent to `p ^ e • c` modulo `hodgeFil (n + 1)`. -/
lemma exists_valueAt_depthStepOperator_sub_smul_mem {n : ℤ} (a : ℕ) (hn : n ≠ 0) :
    ∃ (t : k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms, ∀ c : localFieldOf k.subgroup,
      valueAt a μ x - c ∈ hodgeFil n →
      valueAt a μ (L.depthStepOperator (cost a n) υ ![t] x) - p ^ cost a n • (c : BdR) ∈
        hodgeFil (n + 1) := by
  -- Put `y = valueAt a μ x - c` and `w = (t x - x) / zTau`. Then `t` acts on `y` by `ω ^ n` to
  -- first order, so `valueAt a μ w ≡ X y`, and `υ X ≡ p ^ cost` cancels `p ^ cost * y`.
  obtain ⟨t, ω, υ, X, hω, ht, h_cost, hX⟩ := exists_isDepthStep (k := k) a hn
  refine ⟨t, -υ, fun x hx μ hμ c h_close ↦ ?_⟩
  set y : BdR := valueAt a μ x - c with hy
  set w : L.Ambient := k.zTauUnit⁻¹ • (t • x - x) with hw
  have hy_field : y ∈ valueField a := sub_mem (valueAt_mem_valueField hμ hx) (by simp)
  have h_eigen : t • y - phiInvToBdR a (ω ^ n).val * y ∈ hodgeFil (n + 1) :=
    smul_sub_phiInvToBdR_mul_mem_hodgeFil_succ hω ht hy_field h_close
  -- Since `zTau w = t x - x`, `t` fixes `c` and `zTau X = ω ^ n - 1`, cancelling `zTau` gives
  -- `valueAt a μ w ≡ X y`.
  have h_cancel : valueAt a μ w - phiInvToBdR a X * y ∈ hodgeFil (n + 1) := by
    have h_zTau_w : phiInvToBdR a k.zTau * valueAt a μ w = t • y - y :=
      calc _ = valueAt a μ (k.zTau • w) := by simp
        _ = valueAt a μ (t • x - x) := by rw [hw, ← zTauUnit_smul, smul_inv_smul]
        _ = t • y - y := by
          rw [valueAt_smul_sub (mem_kisinLocAinf_of_mem_kisinLoc hx) hμ, hy, smul_sub,
            galMonoid_smul_localFieldOf, sub_sub_sub_cancel_right]
    have h_zTau_X : phiInvToBdR a k.zTau * phiInvToBdR a X = phiInvToBdR a (ω ^ n).val - 1 := by
      rw [← map_mul, hX, map_sub, map_one]
    have h_mul : phiInvToBdR a k.zTau * (valueAt a μ w - phiInvToBdR a X * y) =
        t • y - phiInvToBdR a (ω ^ n).val * y := by linear_combination h_zTau_w - y * h_zTau_X
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_zTau a) 1, zpow_one, h_mul]
  -- The claim is about `p ^ cost * y - υ * valueAt a μ w`, and `υ X ≡ p ^ cost` modulo `p_a`.
  have h_value : valueAt a μ (p ^ cost a n • x + -υ • w) - p ^ cost a n • (c : BdR) =
      -(phiInvToBdR a υ * (valueAt a μ w - phiInvToBdR a X * y) +
        y * phiInvToBdR a (υ * X - p ^ cost a n)) := by
    simp [hy]
    ring
  have hυ : phiInvToBdR a υ ∈ hodgeFil 0 := algebraMap_mem_hodgeFil_zero
  rw [depthStepOperator_singleton, ← hw, h_value, neg_mem_iff]
  exact add_mem (by simpa only [zero_add] using mul_mem_hodgeFil hυ h_cancel)
    (mul_mem_hodgeFil h_close (phiInvToBdR_mem_hodgeFil_one_iff.2 h_cost))

/-- Raising depth by one step at `p_a = φ^a E`. There are finitely many elements `t l` of the Galois
group `Γ'` of the Kummer chart and `υ` in `A_inf` such that the operator `L.depthStepOperator e υ
t = p ^ e + υ ∑ l, (t l - 1) / δ` on `W(C^♭) ⊗ L` has the property below. Here `δ = k.zTau` is the
product of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1`, and
`e = cost a n = v_p(n) + d + 3a`, where `d = k.differentBound` is `0` or `v_p(e_k) + 1` as the
ramification index `e_k` of the chart is `1` or not. Let `x` lie in the Kisin module `L.kisinLoc`
with all `φ^b E` inverted, and let `μ` in `L.forms` be an `A_inf`-linear map from `W(C^♭) ⊗ L` to
`B_dR` that is `Γ'`-equivariant on `1 ⊗ L`. Suppose `valueAt a μ x = μ (φ^{-a} x)` is a constant (in
the fixed field of `Γ'`) modulo `hodgeFil n = Filⁿ B_dR`. Then
`valueAt a μ (L.depthStepOperator e υ t x)` is a constant modulo `hodgeFil (n + 1)`. -/
lemma exists_valueAt_sub_mem_hodgeFil_succ (a : ℕ) (n : ℤ) :
    ∃ (m : ℕ) (t : Fin m → k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms,
      (∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n) →
      ∃ c : localFieldOf k.subgroup,
        valueAt a μ (L.depthStepOperator (cost a n) υ t x) - c ∈ hodgeFil (n + 1) := by
  obtain hn | rfl := ne_or_eq n 0
  · -- For `n ≠ 0` one element `t` is enough, and the new constant is `p ^ cost a n • c`.
    obtain ⟨t, υ, h_raise⟩ := exists_valueAt_depthStepOperator_sub_smul_mem (L := L) a hn
    exact ⟨1, ![t], υ, fun x hx μ hμ ⟨c, h_close⟩ ↦
      ⟨p ^ cost a n • c, by simpa using h_raise x hx μ hμ c h_close⟩⟩
  · -- For `n = 0` take `υ = zTau`. The image of `x` is `∑ l, t l • x`, for `p ^ cost a 0` elements
    -- `t l` whose sum is invariant on `S` modulo `k.frobE a`. So its value is invariant modulo
    -- `hodgeFil 1`.
    obtain ⟨t, ht⟩ : ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
        (k.frobE a).val ∣ g • ∑ l, t l • s.val - ∑ l, t l • s.val :=
          exists_frobE_dvd_smul_sum_sub_sum a
    refine ⟨p ^ cost a 0, t, k.zTau, fun x hx μ hμ ⟨c, h_close⟩ ↦ ?_⟩
    have h_int : valueAt a μ x ∈ hodgeFil 0 :=
      (sub_mem_iff_left _ algebraMap_mem_hodgeFil_zero).1 h_close
    have h_value : valueAt a μ (L.depthStepOperator (cost a 0) k.zTau t x) =
        ∑ l, t l • valueAt a μ x := by
      have h_gal (g : k.galMonoid) : valueAt a μ (g • x) = g • valueAt a μ x := by
        simpa using valueAt_smul_sub (g := g) (mem_kisinLocAinf_of_mem_kisinLoc hx) hμ
      simp [depthStepOperator_apply, ← zTauUnit_smul, h_gal]
    have h_fix (g : k.galMonoid) :
        g • ∑ l, t l • valueAt a μ x - ∑ l, t l • valueAt a μ x ∈ hodgeFil 1 :=
      smul_sub_mem_hodgeFil_of_valueField g t (valueAt_mem_valueField hμ hx) h_int (ht g)
    rw [h_value, zero_add]
    exact exists_const_sub_mem_hodgeFil_of_smul_sub_mem h_fix

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

/-- Let `μ` be a form, that is, a functional equivariant on `1 ⊗ L` for the subgroup
`Γ' = k.subgroup`. Let `y` lie in `L.kisinLocAinf`: some product of the `φ^j(E)` multiplies it into
`L.kisinAinf`. Let `v` lie in `valueField a`, the subfield of `B_dR` generated over the fixed field
of `Γ'` by the products of constants in `k.bicommutant` and images of `φ^(-a) S`, for `S = k.S`. If
the value `valueAt a μ y = μ (φ^(-a) y)` is congruent to `v` modulo `hodgeFil n = tⁿ B_dR⁺`, then so
is the value at `coordRetract y`. -/
lemma valueAt_coordRetract_sub_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf) {v : BdR}
    (hv : v ∈ valueField a) (hy : valueAt a μ y - v ∈ hodgeFil n) :
    valueAt a μ (coordRetract y) - v ∈ hodgeFil n := by
  -- Write `y = ∑ rᵢ wᵢ` with `wᵢ` in `L.kisinLoc`; then `coordRetract y = ∑ k.coord₀ rᵢ • wᵢ`. Both
  -- differences are sums over `Option` with the values `-v`, `valueAt a μ wᵢ` in `valueField a`:
  -- the first has the coefficients `1`, `rᵢ`, the second their images under `k.coord₀`. So
  -- `sum_phiInvToBdR_map_mul_mem_of_mem_valueField` applies.
  obtain ⟨m, r, w, hw⟩ : ∃ (m : ℕ) (r : Fin m → Ainf) (w : Fin m → L.kisinLoc),
      ∑ s, r s • (w s : L.Ambient) = y := mem_span_set'.1 (span_kisinLoc.ge y.property)
  let coeff : Option (Fin m) → Ainf := fun s ↦ s.elim 1 r
  let value : Option (Fin m) → BdR := fun s ↦ s.elim (-v) fun s ↦ valueAt a μ (w s)
  have h_value : ∀ s, value s ∈ valueField a :=
    Option.forall.2 ⟨neg_mem hv, fun s ↦ valueAt_mem_valueField hμ (w s).property⟩
  have h_sum : ∑ s, phiInvToBdR a (coeff s) * value s ∈ hodgeFil n := by
    simpa [coeff, value, ← hw, sub_eq_neg_add] using hy
  have h_sum_coord : ∑ s, phiInvToBdR a (k.coord₀ (coeff s)) * value s ∈ hodgeFil n :=
    sum_phiInvToBdR_map_mul_mem_of_mem_valueField k.coord₀ value coeff h_value h_sum
  rw [coordRetract_sum (fun s ↦ (w s).property) hw]
  simpa [coeff, value, smul_eq_val_smul, sub_eq_neg_add] using h_sum_coord

/-- If `μ` is a form and the value `valueAt a μ y = μ (φ^(-a) y)` at an element `y` of
`L.kisinLocAinf` lies in `hodgeFil n = tⁿ B_dR⁺`, so does the value at `coordRetract y`. -/
lemma valueAt_coordRetract_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf)
    (hy : valueAt a μ y ∈ hodgeFil n) : valueAt a μ (coordRetract y) ∈ hodgeFil n := by
  simpa using valueAt_coordRetract_sub_mem_hodgeFil (v := 0) hμ y (zero_mem _) (by simpa using hy)

/-- If `y` in `L.kisinLocAinf` has exponents `c` at the letter `i`, so does its image under the
coordinate retraction `coordRetract`, which sends `r • w` to `k.coord₀ r • w` for `r` in `A_inf` and
`w` in `L.kisinLoc`. -/
lemma coordRetract_mem_withOrders (y : L.kisinLocAinf) (hy : y.val ∈ L.withOrders i c) :
    (coordRetract y).val ∈ L.withOrders i c := by
  obtain ⟨⟨-, hy_letter⟩, hy_value⟩ := hy
  refine ⟨⟨(coordRetract y).property.1, mem_letterPart_iff_mulZeta.2 ?_⟩, fun a u hu μ hμ ↦ ?_⟩
  · -- `coordRetract` commutes with ζ, which acts on `y` as the scalar `k.letterTeich i`.
    simpa using mulZeta.wittMap_coordRetract y (k.letterTeich i • y)
      (mem_letterPart_iff_mulZeta.1 hy_letter)
  · exact valueAt_coordRetract_mem_hodgeFil hμ.1 y (hy_value a u hu μ hμ)

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-- Let `x` lie over a constant at the letter `i` and be deep for `o`. An operator of cost `e` sends
`x` into every submodule `M` that holds `x` and the points over `0` with orders `o`. -/
lemma IsOperatorOfCost.apply_mem_of_kerWithOrders_le
    {A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    {M : Submodule ℤ_[p] S.extensionLattice.kisinLoc} {x : S.extensionLattice.kisinLoc}
    (hA : S.IsOperatorOfCost e A) (h_ker_le : locKisinPart (S.kerWithOrders i o) ≤ M)
    (hx_mem : x ∈ M) (hx_deep : x ∈ S.deepElements i o) : A x ∈ M := by
  exact (sub_mem_iff_left M (nsmul_mem hx_mem (p ^ e))).1 (h_ker_le (hA hx_deep))

/-- The points of the localized Kisin module of the extension that lie over `0` and have orders
`o` at the letter `i` are deep for `o` at `i`. -/
lemma locKisinPart_kerWithOrders_le_deepElements :
    locKisinPart (S.kerWithOrders i o) ≤ S.deepElements i o :=
  fun _ ⟨h_exp, h_over_zero⟩ ↦ ⟨ker_le_comap _ h_over_zero, smul_sub_mem_withOrders h_exp⟩

/-- An operator `A` of cost `e` keeps every depth: if `x` lies over a constant at the letter `i` and
is deep for `o`, then the same holds for `A x`. -/
lemma IsOperatorOfCost.mem_deepElements
    {A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    {x : S.extensionLattice.kisinLoc} (hA : S.IsOperatorOfCost e A)
    (hx_deep : x ∈ S.deepElements i o) :
    A x ∈ S.deepElements i o :=
  hA.apply_mem_of_kerWithOrders_le locKisinPart_kerWithOrders_le_deepElements hx_deep hx_deep

/-- Costs add under composition: if `B` has cost `e'` and `A` has cost `e`, then `B ∘ A` has cost
`e' + e`. -/
lemma IsOperatorOfCost.comp {A B : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    (hB : S.IsOperatorOfCost e' B) (hA : S.IsOperatorOfCost e A) :
      S.IsOperatorOfCost (e' + e) (B.comp A) := by
  intro i o x hx_deep
  have h_split : B.comp A x - p ^ (e' + e) • x =
      (B (A x) - p ^ e' • A x) + p ^ e' • (A x - p ^ e • x) := by
    simp [smul_sub, pow_add, mul_smul]
  rw [h_split]
  exact add_mem (hB (hA.mem_deepElements hx_deep)) (nsmul_mem (hA hx_deep) (p ^ e'))

/-! ### Strictness of the inclusion, and points of one side -/

lemma depthOperator_apply (g : k.galMonoid) (υ : Ainf) (x : S.extensionLattice.kisinLoc) :
    S.depthOperator g υ x = S.extensionLattice.coordRetract
      (υ • ⟨k.zTauUnit⁻¹ • (g • x.1 - x.1), zTauUnit_inv_smul_sub_mem_kisinLocAinf g x.2⟩) :=
  rfl

/-- An operator turns depth into orders: if `g • x - x` has orders `o` at the letter `i`, then so
does `S.depthOperator g υ x`, the retraction of `υ (g x - x) / (z τ)` to the Kisin module of the
extension. -/
lemma depthOperator_mem_withOrders (g : k.galMonoid) (υ : Ainf) {x : S.extensionLattice.kisinLoc}
    (hx_deep : g • x.1 - x.1 ∈ S.extensionLattice.withOrders i o) :
    (S.depthOperator g υ x).1 ∈ S.extensionLattice.withOrders i o := by
  have h_quot : k.zTauUnit⁻¹ • (g • x.1 - x.1) ∈ S.extensionLattice.withOrders i o :=
    zTauUnit_inv_smul_sub_mem_withOrders x.2 hx_deep
  exact coordRetract_mem_withOrders _ (smul_mem _ υ h_quot)

/-- The operator `S.depthOperator g υ`, the retraction of `x ↦ υ (g x - x) / (z τ)`, sends a point
over a constant at the letter `i` to a vector over `0`. -/
lemma projTrivial_depthOperator_eq_zero (g : k.galMonoid) (υ : Ainf)
    {x : S.extensionLattice.kisinLoc} (hx_over : S.projTrivial.wittMap x.1 = S.constantAt i c) :
    S.projTrivial.wittMap (S.depthOperator g υ x).1 = 0 := by
  -- `g` fixes the constant below `x`, and the projection commutes with the retraction
  have h_quot : S.projTrivial.wittMap (υ • k.zTauUnit⁻¹ • (g • x.1 - x.1)) = 0 := by
    simp [hx_over, constantAt, gal_smul_letterProj, k.galMonoid.smul_def]
  rw [depthOperator_apply, S.projTrivial.wittMap_coordRetract _ 0 h_quot]
  simp

/-- The operator `S.depthOperator g υ` sends an element of `S.deepElements i o` into
`S.kerWithOrders i o`, the vectors over `0` with orders `o` at `i`. -/
lemma depthOperator_mem_kerWithOrders (g : k.galMonoid) (υ : Ainf) {x : S.extensionLattice.kisinLoc}
    (hx : x ∈ S.deepElements i o) :
    S.depthOperator g υ x ∈ locKisinPart (S.kerWithOrders i o) := by
  obtain ⟨⟨c, hx_over⟩, hx_deep⟩ := hx
  exact ⟨depthOperator_mem_withOrders g υ (hx_deep g),
    projTrivial_depthOperator_eq_zero g υ hx_over.symm⟩

/-- One step of depth at the level `a` (the place `φ ^ a E`) for a side `S` of the chart `k`. Some
additive map `B` of cost `cost a n = v_p(n) + k.differentBound + 3 a` has the property below. Cost
`e'` means: if a point `x` lies over a constant at a letter `i` and is fixed by `Γ' = k.galMonoid`
modulo the vectors with orders `o` there, then `B x - p ^ e' • x` lies over `0` and has orders `o`
at `i`. The property: for every invariant form `μ` on the extension, if
`valueAt a μ (g • x - x) = μ (φ^{-a} (g • x - x))` lies in `hodgeFil n = tⁿ B_dR⁺` for all `g` in
`Γ'`, then the same expression for `B x` lies in `hodgeFil (n + 1)`. -/
lemma exists_isOperatorOfCost_mem_hodgeFil_succ (S : PairingSide O) (a : ℕ) (n : ℤ) :
    ∃ B : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (cost a n) B ∧
      ∀ x : S.extensionLattice.kisinLoc, ∀ μ ∈ S.extensionLattice.forms,
        (∀ g : k.galMonoid, valueAt a μ (g • x.val - x.val) ∈ hodgeFil n) →
        ∀ g : k.galMonoid, valueAt a μ (g • (B x).val - (B x).val) ∈ hodgeFil (n + 1) := by
  -- Take `p ^ cost a n + υ ∑ (γ l - 1) / zTau` from `exists_valueAt_sub_mem_hodgeFil_succ` and
  -- bring its second term back into `kisinLoc` by the retraction `coordRetract`.
  obtain ⟨m, γ, υ, step⟩ := S.extensionLattice.exists_valueAt_sub_mem_hodgeFil_succ a n
  let B : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc :=
    p ^ cost a n • .id _ + ∑ l : Fin m, S.depthOperator (γ l) υ
  refine ⟨B, fun i o x hx_deep ↦ ?_, fun x μ hμ h_inv g ↦ ?_⟩
  · have h_sum : B x - p ^ cost a n • x = ∑ l, S.depthOperator (γ l) υ x := by simp [B]
    rw [h_sum]
    exact sum_mem fun l _ ↦ depthOperator_mem_kerWithOrders (γ l) υ hx_deep
  -- the value of `x` is invariant modulo `hodgeFil n`, hence a constant modulo `hodgeFil n`; so
  -- `step` gives a constant modulo `hodgeFil (n + 1)`, and the retraction keeps it
  have x_mem : x.val ∈ S.extensionLattice.kisinLocAinf := x.property.1
  obtain ⟨const, h_const⟩ : ∃ const : localFieldOf k.subgroup,
      valueAt a μ (S.extensionLattice.depthStepOperator (cost a n) υ γ x.val) -
        Algebra.cast const ∈ hodgeFil (n + 1) :=
    step x.val x.property μ hμ (exists_valueAt_sub_mem_hodgeFil x_mem hμ h_inv)
  let y : S.extensionLattice.kisinLocAinf := p ^ cost a n • ⟨x.val, x_mem⟩ +
    ∑ l : Fin m, υ • ⟨_, zTauUnit_inv_smul_sub_mem_kisinLocAinf (γ l) x.property⟩
  have hy : valueAt a μ y.val - Algebra.cast const ∈ hodgeFil (n + 1) := by
    simpa [y, depthStepOperator_apply] using h_const
  have hB : (B x).val = (S.extensionLattice.coordRetract y).val := by
    simp [B, y, depthOperator_apply, coordRetract_of_mem_kisinLoc, nsmul_mem]
  have hB_const : valueAt a μ (B x).val - Algebra.cast const ∈ hodgeFil (n + 1) := by
    rw [hB]
    exact valueAt_coordRetract_sub_mem_hodgeFil hμ y ((valueField a).algebraMap_mem const) hy
  have Bx_mem : (B x).val ∈ S.extensionLattice.kisinLocAinf := (B x).property.1
  exact valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem Bx_mem hμ hB_const g

/-- Let `S` be a side of the chart `k` and `I` a finite set of steps `(a, n)`, of cost
`cost a n = v_p(n) + k.differentBound + 3 a` each. Call `x` deep for orders `o` at the letter `i`
(`deepElements`) if it lies over a constant at `i` and is fixed by `Γ'` modulo the vectors with
orders `o`. There is an additive map `A` of cost `e = ∑ cost a n` over `I`. It sends `x` deep for
`o` to an element deep for `o'` whenever `I` contains every step `(a, n)` with `o a u ≤ n < o' a u`
for a jump `u` at `i.stepBack a`, the letter `a` steps before `i`. -/
lemma exists_isOperatorOfCost_and_mem_deepElements_oai (I : Finset ((_ : ℕ) × ℤ)) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (∑ q ∈ I, cost q.1 q.2) A ∧
      ∀ ⦃i : k.Letter⦄ ⦃o : ℕ → ℤ → ℤ⦄ ⦃x : S.extensionLattice.kisinLoc⦄, x ∈ S.deepElements i o →
        ∀ o' : ℕ → ℤ → ℤ,
          (∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ n : ℤ, o a u ≤ n → n < o' a u → ⟨a, n⟩ ∈ I) →
          A x ∈ S.deepElements i o' := by
  -- Induction on `I`, removing a pair `(a, n)` with `n` largest: compose the operator for the
  -- rest with the operator `B` that clears the step `n` at level `a`.
  induction I using Finset.induction_on_max_value (fun q : Σ _ : ℕ, ℤ ↦ q.2) with
  | empty =>
    refine ⟨.id _, by simp [IsOperatorOfCost], fun i o x ⟨hx_const, hx_deep⟩ o' cover ↦
      ⟨hx_const, fun g ↦ mem_withOrders_of_le (hx_deep g) fun a u hu ↦ ?_⟩⟩
    by_contra! h_lt
    exact notMem_empty _ (cover a u hu (o a u) le_rfl h_lt)
  | insert q I q_new q_max ih =>
    obtain ⟨a, n⟩ := q
    obtain ⟨A, A_cost, A_deep⟩ := ih
    obtain ⟨B, B_cost, B_step⟩ := S.exists_isOperatorOfCost_mem_hodgeFil_succ a n
    refine ⟨B.comp A, by simpa [q_new] using B_cost.comp A_cost, fun i o x hx o' cover ↦ ?_⟩
    -- Lower `o' a u` from `n + 1` to `n`. Then `I` covers the rest.
    let low (b : ℕ) (u : ℤ) : ℤ := if b = a ∧ o' b u = n + 1 then n else o' b u
    have cover_low (b : ℕ) (u : ℤ) (hu : u ∈ S.jumpSet (i.stepBack b)) (m : ℤ) (h_le : o b u ≤ m)
        (h_lt : m < low b u) : (⟨b, m⟩ : Σ _ : ℕ, ℤ) ∈ I := by
      refine mem_of_mem_insert_of_ne (cover b u hu m h_le (by grind)) fun h_eq ↦ ?_
      obtain ⟨rfl, rfl⟩ : b = a ∧ m = n := by simpa using h_eq
      -- here `m + 1 < o' b u`, so the pair `(b, m + 1)` contradicts the choice of `m`
      have succ_mem : (⟨b, m + 1⟩ : Σ _ : ℕ, ℤ) ∈ I :=
        mem_of_mem_insert_of_ne (cover b u hu (m + 1) (by lia) (by grind)) (by simp)
      exact (lt_add_one m).not_ge (q_max _ succ_mem)
    have deep_low : A x ∈ S.deepElements i low := A_deep hx low cover_low
    -- `B` keeps the depth `low`; it remains to raise the lowered orders
    obtain ⟨B_const, B_deep⟩ : B (A x) ∈ S.deepElements i low := B_cost.mem_deepElements deep_low
    refine ⟨B_const, fun g ↦ mem_withOrders_of_mem_hodgeFil (B_deep g) fun b u hu h_lt μ hμ ↦ ?_⟩
    obtain ⟨rfl, eq_succ⟩ : b = a ∧ o' b u = n + 1 := by grind
    rw [eq_succ]
    refine B_step (A x) μ hμ.1 (fun γ ↦ ?_) g
    obtain ⟨-, low_values⟩ := deep_low.2 γ
    simpa [low, eq_succ] using low_values b u hu μ hμ

end Points

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_and_mem_deepElements_oai
