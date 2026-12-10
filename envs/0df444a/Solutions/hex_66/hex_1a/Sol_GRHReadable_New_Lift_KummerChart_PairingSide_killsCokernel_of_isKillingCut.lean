-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:49:49.58125+00:00
-- url     : https://prove2.me/submissions/40e9e99b-5cfc-43a6-b791-912c9533b2c3

import Mathlib
import Definitions.hex_f3.hex_80.Def_GRHReadableT143
import Theorems.hex_79.hex_b0.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_z_pow_mem_liftIdeal
import Theorems.hex_ce.hex_47.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_mem_liftIdeal_of_mul_eq_mul_smul_sub
import Theorems.hex_bf.hex_7e.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob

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

/-! ### The projectors to the letters -/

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

/-- `valueAt a μ`, which is μ ∘ φ^{-a}, turns the action of the n-th power of the unit φ^b E into
multiplication by the n-th power (n ∈ ℤ) of its image `phiInvToBdR a (frobE b)` in B_dR under
φ^{-a}. -/
lemma valueAt_frobEUnit_zpow_smul :
    ∀ x : L.Ambient,
      valueAt a μ (k.frobEUnit b ^ n • x) = phiInvToBdR a (k.frobE b) ^ n * valueAt a μ x := by
  -- Replace `x` by `frobEUnit b ^ (-n).toNat • x`, so that only natural powers of `frobEUnit b`
  -- remain.
  refine (MulAction.surjective (k.frobEUnit b ^ (-n).toNat)).forall.2 ?_
  cases n with
  | ofNat n => simp [frobEUnit_pow_smul]
  | negSucc n =>
    -- `↓`: `smul_smul` must join the unit and its inverse before `frobEUnit_pow_smul` applies.
    simp [↓smul_smul, frobEUnit_pow_smul]

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The statement of `exists_isDepthStep` with the four fields of `IsDepthStep` written out: for
n ≠ 0 there are g in Γ' (`k.galMonoid`), a unit ω and υ, X in A_inf such that g p_a = ω p_a, g acts
trivially on the ring S of the chart modulo p_a = φ^a(E) (`k.frobE a`), υX ≡ p^c modulo p_a, and
zτX = ω^n − 1, where τ = [ε^{1/p}] − 1. The exponent c = `cost a n` is v_p(n) + d + 3a, where
d = `k.differentBound` is 0 if the ramification index e of the chart is 1, and v_p(e) + 1
otherwise. -/
lemma exists_smul_frobE_eq_mul_and_zTau_mul_eq (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf),
      g • (k.frobE a).val = ω.val * (k.frobE a).val ∧
      (∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val) ∧
      (k.frobE a).val ∣ υ * X - p ^ cost a n ∧
      k.zTau * X = (ω ^ n).val - 1 :=
  let ⟨g, ω, υ, X, h⟩ := exists_isDepthStep a hn
  ⟨g, ω, υ, X, h.smul_frobE, h.frobE_dvd_smul_sub, h.frobE_dvd_mul_sub_pow,
    h.zTau_mul_eq_pow_sub_one⟩

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := rfl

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

/-- Let i be a letter and let x in `L.Ambient` = W(C^♭) ⊗ L have orders c at i: x lies in the
A_inf-span `L.kisinLocAinf` of the Kisin module `L.kisinLoc` with all φ^a E inverted, and in the
part at i, and its values μ(φ^{−a}x) lie in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
`i.stepBack a` and all forms μ of type u there. Let p_b = φ^b E, as the unit `k.frobEUnit b` of
W(C^♭). Then p_b^m x has at i the orders c raised by m at p_b, that is, for a = b, and unchanged for
a ≠ b. -/
lemma frobEUnit_zpow_smul_mem_withOrders_add {i : Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c) :
    k.frobEUnit b ^ m • x ∈
      L.withOrders i fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0 := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨?_, ?_, fun a u hu μ hμ ↦ ?_⟩
  · have h_stab : ∀ y : L.Ambient, k.frobEUnit b • y ∈ L.kisinLocAinf ↔ y ∈ L.kisinLocAinf :=
      fun _ ↦ frobE_smul_mem_kisinLocAinf_iff (a := b)
    exact (mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 h_stab) m) x).2 h_span
  · rw [mem_letterPart_iff_letterProj] at h_letter ⊢
    simp [h_letter]
  · rw [valueAt_frobEUnit_zpow_smul]
    obtain rfl | hba := eq_or_ne b a
    · simpa [add_comm] using mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil b m)
        (h_exp b u hu μ hμ)
    · -- Otherwise `p_b` is prime to `p_a`, so its powers do not change the order.
      simpa [hba, mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne hba.symm)]
        using h_exp a u hu μ hμ

/-- Let `x` have orders `c` at the letter `i`, and let `p_b = φ^b E` be the unit `k.frobEUnit b`.
Then `p_b ^ m • x` has orders `c'` if, at the jumps `u`, `c' b u ≤ c b u + m` and
`c' a u ≤ c a u` for `a ≠ b`. -/
lemma frobEUnit_zpow_smul_mem_withOrders (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0) :
    k.frobEUnit b ^ m • x ∈ L.withOrders i c' :=
  mem_withOrders_of_le (frobEUnit_zpow_smul_mem_withOrders_add b m hx) h_le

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sides of a pairing, cokernel killers and the pairing lemma for cup products

A side `New.Lift.KummerChart.PairingSide` consists of a lattice Y, a lattice C (`paramLattice`) and
an O-linear map α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y)
(`New.Period.crysCocycles`). These cocycles define an extension of the trivial lattice on
`S.paramLattice` by Y. All lattices are tensored with W(C^♭), on which ℤ × Γ acts with φ the
Frobenius, and `P` is a pairing of the lattices of two sides modulo p^m. The pairing lemma shows
that, for cocycles that pair safely, safe moves from (φx, φx') to (x, x') make a multiple `p ^ e` of
their cup product, read in ℚ̄_p^×, a coboundary.

On a Kummer chart let z be the coordinate, E a generator of ker θ and N the Kisin module. The ideal
J_l(i) is generated by a modulus r and by the multipliers s ∈ A_inf for which s times each constant
(the letter-i part of 1 ⊗ c, c ∈ C) lifts to the extension inside A_inf·φ^{l*}N. Elements of the
form p^κ E^s and z^a are shown to lie in it.

## Main definitions and results

* `New.Lift.Pairing.IsSafe`: a pair is safe if `p ^ e` times its pairing is small, that is, lies in
  the image `New.Lift.smallPart` of W(𝔪^♭).
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup product of the cocycles `S.cocycleMap c` and
  `p ^ e • S'.cocycleMap c'` is a coboundary.
* `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath`: the pairing lemma, which derives this from
  a path of safe moves.
* `New.Lift.KummerChart.PairingSide.liftIdeal`, `New.Lift.KummerChart.PairingSide.KillsCokernel`:
  the ideal J_l(i); p^κ E^s lies in J_0(i) with r = 0.
* `New.Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal`: z^a ∈ J_0(i) with r = p^{κ+1} and
  (p − 1)a ≤ e(ω + κ), where the jumps are ≤ ω and e is the ramification index.
* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified`: on an unramified chart with p ≥
  5, p^s E^t ∈ J_0(i), r = 0, when the jumps are ≤ (p − 3)(s + t).

Notions from other files:
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.JumpLattice`: a finite free O-module with an action of Γ, crystalline over
  the subgroup Γ' of the chart, with a finite set `jumpSet i` of integers holding its jumps at each
  letter i. Its `Ambient` is its tensor product with W(C^♭).
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart: the multiplicative group of the
  field with p^f elements inside C^♭, where f is the number `k.f` of the chart.
* `New.Lift.KummerChart.stdOrders`: the exponents (a, u) ↦ 0 for a < l and −u for a ≥ l, prescribed
  at φ^a E for the jump u.
* `New.Lift.KummerChart.JumpLattice.stdOrdersPart`: the elements of 𝒩, the Kisin module with all φ^a
  E inverted, that lie at the letter i and have the standard exponents of level l.
-/

noncomputable section

/-! ## The pairing lemma for scaled cup products -/

/-!
## Elements p^κ E^s killing the cokernel on Kisin modules

The tool is that the operators α (g − 1)/zτ, with g ∈ Γ' and τ the element `tau` of A_inf, preserve
the ideals J_l(i) (`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_zTau_mul_smul_sub`), and
that at level one they may also be divided by E
(`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_mul_smul_sub`). One works modulo p^{κ+1} and
drops the modulus by Nakayama's lemma
(`New.Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem`). Here `k.letterFrob` is i ↦ i^p, and
`L.withOrders i (stdOrders l)` is the letter-i part of A_inf·φ^{l*}N
(`New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`).
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice

/-- The count of factors `p` in the cokernel bound with weights, for a prime `p`. Let
`c ≤ J (d ω' + v_p(ω'!))`, `n ≤ a / p ^ J + ω' / (p - 1)`, `(p - 1) a ≤ e (ω + κ)` and
`8 e ≤ p ^ (J + 1)`. If `κ ≥ 2 J d ω' + (2 J + 4) ω' / (p - 1) + 8 e ω / p ^ (J + 1)`, then
`c + n + v_p(n!) ≤ κ`. -/
lemma PairingSide.add_add_padicValNat_factorial_le {p : ℕ} [Fact p.Prime]
    {J d e ω ω' κ a c n : ℕ} (hc_le : c ≤ J * (d * ω' + padicValNat p ω'.factorial))
    (hn_le : (n : ℝ) ≤ a / p ^ J + ω' / (p - 1)) (ha_le : (p - 1) * a ≤ e * (ω + κ))
    (h_ram : 8 * e ≤ p ^ (J + 1))
    (hκ : (2 * J * d * ω' : ℝ) + (2 * J + 4) * ω' / (p - 1) + 8 * e * ω / p ^ (J + 1) ≤ κ) :
    c + n + padicValNat p n.factorial ≤ κ := by
  -- The sum is at most `J (d ω' + ω' / (p - 1)) + 2 n`, and
  -- `a / p ^ J ≤ 2 e ω / p ^ (J + 1) + κ / 4`.
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h_legendre : (padicValNat p ω'.factorial : ℝ) ≤ ω' / (p - 1) := by
    rw [le_div_iff₀' (sub_pos.2 (mod_cast hp_two)), ← Nat.cast_pred (by omega)]
    exact_mod_cast (sub_one_mul_padicValNat_factorial ω').trans_le (Nat.sub_le _ _)
  have h_steps : (c : ℝ) ≤ J * (d * ω' + ω' / (p - 1)) := by
    grw [← h_legendre]
    exact_mod_cast hc_le
  have h_removal : (padicValNat p n.factorial : ℝ) ≤ n := mod_cast padicValNat_factorial_le p n
  have h_double : p * a ≤ 2 * e * (ω + κ) :=
    calc p * a ≤ 2 * (p - 1) * a := Nat.mul_le_mul_right a (by omega)
      _ ≤ 2 * e * (ω + κ) := by linarith
  have h_start : (a : ℝ) / p ^ J ≤ 2 * e * ω / p ^ (J + 1) + κ / 4 :=
    calc (a : ℝ) / p ^ J = p * a / p ^ (J + 1) := by field
      _ ≤ 2 * e * (ω + κ) / p ^ (J + 1) := by
        gcongr ?_ / _
        exact_mod_cast h_double
      _ = 2 * e * ω / p ^ (J + 1) + 8 * e / p ^ (J + 1) * (κ / 4) := by ring
      _ ≤ 2 * e * ω / p ^ (J + 1) + κ / 4 := by
        grw [div_le_one_of_le₀ (a := (8 * e : ℝ)) (mod_cast h_ram) (by positivity), one_mul]
  exact_mod_cast calc (c : ℝ) + n + padicValNat p n.factorial
      ≤ J * (d * ω' + ω' / (p - 1)) +
          2 * (2 * e * ω / p ^ (J + 1) + κ / 4 + ω' / (p - 1)) := by linarith
    _ = (2 * J * d * ω' + (2 * J + 4) * ω' / (p - 1) + 8 * e * ω / p ^ (J + 1)) / 2 +
          κ / 2 := by ring
    _ ≤ κ := by linarith

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

namespace PairingSide

/-- s lies in `New.Lift.KummerChart.PairingSide.liftIdeal` iff for some t in A_inf and every c in C,
(s − rt) times the letter-i part of 1⊗c lifts to an element with the standard exponents of level l
at i of the extension `S.extensionLattice` of C by Y, along the projection `S.projTrivial.wittMap`
from W(C^♭) ⊗ (Y × C) to W(C^♭) ⊗ C. -/
lemma mem_liftIdeal_iff {S : PairingSide O} {r l : ℕ} {i : Letter} {s : Ainf} :
    s ∈ S.liftIdeal r l i ↔
    ∃ t : Ainf, ∀ c : S.paramLattice.Carrier, ∃ x ∈ S.extensionLattice.withOrders i (stdOrders l),
      S.projTrivial.wittMap x = (s - r • t) • S.constantAt i c := by
  simp [liftIdeal, ainfLattice, Submodule.map_span, mem_span_singleton_sup, mem_colon,
    ← eq_sub_iff_add_eq', mul_comm, constantAt]

/-- Going up a level: suppose `s` lies in `S.liftIdeal r 0 i` and all elements of `S.jumpSet i` are
at most `n`. Then `s * E ^ n` lies in `S.liftIdeal r 1 i`. -/
lemma mul_E_pow_mem_liftIdeal_one {S : PairingSide O} {r : ℕ} {i : Letter} {n : ℕ} {s : Ainf}
    (h_mem : s ∈ S.liftIdeal r 0 i) (hn : ∀ u ∈ S.jumpSet i, u ≤ n) :
    s * k.E ^ n ∈ S.liftIdeal r 1 i := by
  obtain ⟨t, ht⟩ : ∃ t : Ainf, ∀ c : S.paramLattice.Carrier,
      ∃ x ∈ S.extensionLattice.withOrders i (stdOrders 0),
        S.projTrivial.wittMap x = (s - r • t) • S.constantAt i c :=
    mem_liftIdeal_iff.1 h_mem
  choose x hx hx_pr using ht
  -- Multiply the lifts by `E ^ n`: at `a = 0` the exponent `-u` rises to `n - u ≥ 0`.
  refine mem_liftIdeal_iff.2 ⟨t * k.E ^ n, fun c ↦
    ⟨k.frobEUnit 0 ^ (n : ℤ) • x c, frobEUnit_zpow_smul_mem_withOrders 0 n (hx c) ?_, ?_⟩⟩
  · rintro (_ | a) <;> simp +contextual [hn, stdOrders]
  · simp [frobEUnit_pow_smul, hx_pr, Chart.frobE]
    module

/-- Nakayama step: if p^c lies in the ideal J_l(i) with modulus p^{c+1}
(`New.Lift.KummerChart.PairingSide.liftIdeal`), then this ideal is contained in J_l(i) with modulus
0, the ideal of multipliers that lift constants exactly. -/
lemma liftIdeal_le_of_p_pow_mem {S : PairingSide O} {l : ℕ} {i : Letter} {c : ℕ}
    (h_mem : (p : Ainf) ^ c ∈ S.liftIdeal (p ^ (c + 1)) l i) :
    S.liftIdeal (p ^ (c + 1)) l i ≤ S.liftIdeal 0 l i := by
  -- `h_mem` puts the ideal `(p ^ c)` in `S.liftIdeal 0 l i ⊔ (p) * (p ^ c)`. As `p` lies in the
  -- Jacobson radical, Nakayama's lemma puts `(p) * (p ^ c) = (p ^ (c + 1))` in `S.liftIdeal 0 l i`.
  have h_split : S.liftIdeal (p ^ (c + 1)) l i =
      S.liftIdeal 0 l i ⊔ span {(p : Ainf)} • span {(p : Ainf) ^ c} := by
    simp [liftIdeal, sup_comm, span_singleton_mul_span_singleton, pow_succ']
  rw [h_split] at h_mem ⊢
  exact sup_le le_rfl (smul_le_of_le_smul_of_le_jacobson_bot (fg_span_singleton _)
    (IsAdicComplete.le_jacobson_bot _) (by simpa using h_mem))

/-- Nakayama at one letter: if `p ^ κ` lies in `S.liftIdeal (p ^ (κ + 1)) 0 i`, then `p ^ κ` kills
the cokernel at `i`. -/
lemma killsCokernel_of_p_pow_mem_liftIdeal {S : PairingSide O} {κ : ℕ} {i : Letter}
    (h_mem : (p : Ainf) ^ κ ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) : S.KillsCokernel i κ 0 := by
  simpa [KillsCokernel] using liftIdeal_le_of_p_pow_mem h_mem h_mem

/-! ### Frobenius and the ideals -/

/-- Let `x` lie in the Kisin module of the extension with all `φ^a E` inverted and have the standard
orders of level one at the letter `i`, that is at least `0` at `a = 0` and `-u` at `a ≥ 1`. Then for
`g` in `Γ'` the difference `g x - x` has exponent at least `1` at `a = 0` and at least `-u` at
`a ≥ 1`. An order is prescribed at `φ^a E` for each jump `u` in the jump set
`S.jumpSet (i.stepBack a)` at the letter whose `p ^ a`-th power is `i`. -/
lemma smul_sub_mem_withOrders_of_stdOrders_one {S : PairingSide O} {i : Letter}
    {x : S.extensionLattice.Ambient} (hx_loc : x ∈ S.extensionLattice.kisinLoc)
    (hx_exp : x ∈ S.extensionLattice.withOrders i (stdOrders 1)) (g : k.galMonoid) :
    g • x - x ∈ S.extensionLattice.withOrders i fun (a : ℕ) (u : ℤ) ↦ if a < 1 then 1 else -u := by
  obtain ⟨hx_span, -, hx_val : ∀ a : ℕ, ∀ u ∈ S.extensionLattice.jumpSet (i.stepBack a),
      ∀ μ ∈ S.extensionLattice.formsOfType (i.stepBack a) u,
        valueAt a μ x ∈ hodgeFil (stdOrders 1 a u)⟩ := mem_withOrders_iff.1 hx_exp
  refine mem_withOrders_of_mem_hodgeFil (smul_sub_mem_withOrders hx_exp g) ?_
  rintro (_ | a) u hu h_lt μ hμ
  · -- The value of `x` lies in `valueField 0` and in `hodgeFil 0`, on which `g` is trivial modulo
    -- `hodgeFil 1` because `g` is trivial on `k.S` modulo `E`.
    have h_field : valueAt 0 μ x ∈ valueField 0 := valueAt_mem_valueField hμ.1 hx_loc
    have h_dvd (s : k.S) : (k.E : Ainf) ∣ g • s - s :=
      dvd_of_mul_left_dvd (zTau_mul_E_dvd_smul_sub g s)
    have h_gain : g • valueAt 0 μ x - valueAt 0 μ x ∈ hodgeFil 1 := by
      simpa using smul_sub_mem_hodgeFil_of_valueField g ![1] h_field (hx_val 0 u hu μ hμ)
        (by simpa [Chart.frobE] using h_dvd)
    rwa [valueAt_smul_sub hx_span hμ.1]
  · -- At `a ≥ 1` the exponent is not raised.
    simp [stdOrders] at h_lt

/-- At level one the standard exponents allow one division by `E`: `stdOrders 1 a u` is at most
`(if a < 1 then 1 else -u)` lowered by `1` at `a = 0`. That is, the exponents raised by one at
`a = 0` and then lowered by one there are at least the standard exponents. -/
lemma stdOrders_one_le_add (a : ℕ) (u : ℤ) :
    stdOrders 1 a u ≤ (if a < 1 then 1 else -u) + if 0 = a then -1 else 0 := by
  cases a <;> simp [stdOrders]

/-- Operators preserve the ideals at every level. Let `f` in `k.S` lie in `S.liftIdeal r l i`, the
ideal generated by `r` and by the elements that multiply the constants at the letter `i` into the
image of the extension of C by Y at level `l`. If `zτ (s + β f) = α (g f - f)` with `g` in `Γ'` and
`s`, `α`, `β` in `Ainf`, then `s` lies in the same ideal. Here `zτ = k.zTau` is the product of the
coordinate `z = k.z` and `τ = [ε^{1/p}] − 1`, ε a system of p-power roots of 1. -/
lemma mem_liftIdeal_of_eq_zTau_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    {s : Ainf} (α β : Ainf) (g : k.galMonoid) (hf : (f : Ainf) ∈ S.liftIdeal r l i)
    (h_eq : k.zTau * (s + β * f) = α * (g • f - f)) :
    s ∈ S.liftIdeal r l i := by
  have h_regular : IsSMulRegular S.trivialLattice.Ambient k.zTau := fun y y' h ↦
    smul_left_cancel k.zTauUnit (by simpa [zTauUnit_smul] using h)
  -- Division of `g x - x` by `zTau` keeps the exponents.
  have h_div (x : S.extensionLattice.Ambient) (hx : x ∈ S.extensionLattice.stdOrdersPart l i) :
      ∃ y ∈ S.extensionLattice.withOrders i (stdOrders l), k.zTau • y = g • x - x :=
    ⟨k.zTauUnit⁻¹ • (g • x - x),
      zTauUnit_inv_smul_sub_mem_withOrders hx.1 (smul_sub_mem_withOrders hx.2 g),
      by rw [← zTauUnit_smul, smul_inv_smul]⟩
  have h_sum : s + β * f ∈ S.liftIdeal r l i :=
    mem_liftIdeal_of_mul_eq_mul_smul_sub α g h_regular
      (fun t ↦ dvd_of_mul_right_dvd (zTau_mul_E_dvd_smul_sub g t)) h_div hf h_eq
  exact (add_mem_cancel_right (mul_mem_left _ β hf)).1 h_sum

/-- The derivation step. Let `f` in `k.S` lie in `S.liftIdeal r 1 i`, the ideal generated by `r` and
by the elements that multiply the constants at the letter `i` into the image of the extension of C
by Y at level one. If `zτE (s + β f) = α (g f - f)` with `g` in `Γ'` and `s`, `α`, `β` in `Ainf`,
then `s` lies in the same ideal. Here `zτ = k.zTau` is the product of the coordinate `z = k.z` and
`τ = [ε^{1/p}] − 1`, ε a compatible system of p-power roots of unity, and `E = k.E` is the generator
of ker θ given by the chart. -/
lemma mem_liftIdeal_of_eq_mul_smul_sub {S : PairingSide O} {r : ℕ} {i : Letter} {f : k.S} {s : Ainf}
    (α β : Ainf) (g : k.galMonoid) (hf : (f : Ainf) ∈ S.liftIdeal r 1 i)
    (h_eq : k.zTau * k.E * (s + β * f) = α * (g • f - f)) :
    s ∈ S.liftIdeal r 1 i := by
  have h_unit {L : JumpLattice O} (y : L.Ambient) :
      (k.zTauUnit * k.frobEUnit 0) • y = (k.zTau * k.E) • y := by
    simp [frobEUnit, Chart.frobE, mul_smul, zTauUnit_smul, zTau]
  have h_regular : IsSMulRegular S.trivialLattice.Ambient (k.zTau * k.E) := fun y y' h ↦
    smul_left_cancel (k.zTauUnit * k.frobEUnit 0) (by simpa only [h_unit] using h)
  have h_div (x : S.extensionLattice.Ambient) (hx : x ∈ S.extensionLattice.stdOrdersPart 1 i) :
      ∃ y ∈ S.extensionLattice.withOrders i (stdOrders 1), (k.zTau * k.E) • y = g • x - x := by
    obtain ⟨hx_loc, hx_exp⟩ := hx
    -- The difference `g x - x` gains one exponent at `a = 0`.
    have h_gain : g • x - x ∈
        S.extensionLattice.withOrders i fun (a : ℕ) (u : ℤ) ↦ if a < 1 then 1 else -u :=
      smul_sub_mem_withOrders_of_stdOrders_one hx_loc hx_exp g
    -- Division by `zTau` keeps the exponents, and division by `E` uses up the gain.
    have h_quot : k.frobEUnit 0 ^ (-1 : ℤ) • k.zTauUnit⁻¹ • (g • x - x) ∈
        S.extensionLattice.withOrders i (stdOrders 1) :=
      frobEUnit_zpow_smul_mem_withOrders 0 (-1)
        (zTauUnit_inv_smul_sub_mem_withOrders hx_loc h_gain)
        fun a u _ ↦ stdOrders_one_le_add a u
    exact ⟨_, h_quot, by simp [← h_unit, mul_smul]⟩
  have h_sum : s + β * f ∈ S.liftIdeal r 1 i :=
    mem_liftIdeal_of_mul_eq_mul_smul_sub α g h_regular (zTau_mul_E_dvd_smul_sub g) h_div hf h_eq
  exact (add_mem_cancel_right (mul_mem_left _ β hf)).1 h_sum

/-! ### Monomials in p, z and E that lie in the ideals -/

/-- Trading `E` for `z` at level one, on a Kummer chart `k` with ring `k.S ⊂ A_inf`, coordinate
`z = k.z` and generator `E = k.E` of ker θ: if `p^c z^a E^n` lies in `S.liftIdeal r 1 i`, if
`c + d n + v_p(n!) ≤ b` with `d = k.differentBound` and `a + n ≤ κ`, then `p^b z^κ` lies in the same
ideal. `d` is `0` if the ramification index `e` of the chart is `1`, else `v_p(e) + 1`. -/
lemma mem_liftIdeal_of_mul_E_pow {S : PairingSide O} {r : ℕ} {i : Letter} {a c n κ b : ℕ}
    (h_mem : ((p ^ c * k.z ^ a * k.E ^ n : k.S) : Ainf) ∈ S.liftIdeal r 1 i)
    (h_cost : c + k.differentBound * n + padicValNat p n.factorial ≤ b) (h_exponent : a + n ≤ κ) :
    (p : Ainf) ^ b * (k.z : Ainf) ^ κ ∈ S.liftIdeal r 1 i := by
  -- One step trades a factor `E` for a factor `z` at the cost of `p ^ cost 0 (n + 1)`.
  induction n generalizing a c with
  | zero =>
    have h_base : (p : Ainf) ^ c * (k.z : Ainf) ^ a ∈ S.liftIdeal r 1 i := by simpa using h_mem
    exact mem_of_dvd _ (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))) h_base
  | succ n ih =>
    -- Choose `g` with `g E = ω E` and `zτ q = ω ^ (n + 1) - 1`, where `υ q = p ^ cost + E b₁`.
    obtain ⟨g, ω, υ, q, hE, -, h_div, hq⟩ :
        ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ q : Ainf),
          g • (k.frobE 0).val = ω.val * (k.frobE 0).val ∧
          (∀ s : k.S, (k.frobE 0).val ∣ g • s.val - s.val) ∧
          (k.frobE 0).val ∣ υ * q - p ^ cost 0 (n + 1) ∧
          k.zTau * q = (ω : Ainf) ^ (n + 1) - 1 :=
      exists_smul_frobE_eq_mul_and_zTau_mul_eq 0 n.cast_add_one_ne_zero
    obtain ⟨b₁, hb₁⟩ := h_div
    have hE' : g • k.E.1 = ω * k.E := by simpa [Chart.frobE] using hE
    have hb₁' : υ * q - p ^ cost 0 (n + 1) = k.E * b₁ := by simpa [Chart.frobE] using hb₁
    -- `g` multiplies `z` by `1 + τ E v`, hence `z ^ a` by `1 + τ E v b₂`.
    obtain ⟨v, hv⟩ : k.zTau * k.E ∣ g • k.z - k.z := zTau_mul_E_dvd_smul_sub g k.z
    have hz : g • (k.z : Ainf) = k.z * (1 + tau * k.E * v) := by
      rw [zTau] at hv
      linear_combination hv
    obtain ⟨b₂, hb₂⟩ : (1 + tau * k.E * v) - 1 ∣ (1 + tau * k.E * v) ^ a - 1 :=
      sub_one_dvd_pow_sub_one _ a
    have h_smul : g • (↑(p ^ c * k.z ^ a * k.E ^ (n + 1) : k.S) : Ainf) =
        p ^ c * (k.z.1 ^ a * (1 + tau * k.E * v * b₂)) * (ω ^ (n + 1) * k.E.1 ^ (n + 1)) := by
      simp [hE', hz, mul_pow, eq_add_of_sub_eq hb₂, add_comm]
    have hq' : k.z.1 * tau * q = (ω : Ainf) ^ (n + 1) - 1 := by
      simpa [zTau, mul_comm tau] using hq
    -- The derivation by `g`, with multiplier `z υ`, trades one `E` for `p ^ cost z`.
    let β : Ainf := k.z * b₁ + υ * v * b₂ * ω ^ (n + 1)
    have h_der : k.zTau * k.E *
        (↑(p ^ (c + cost 0 (n + 1)) * k.z ^ (a + 1) * k.E ^ n : k.S) +
          β * ↑(p ^ c * k.z ^ a * k.E ^ (n + 1) : k.S)) =
        k.z * υ * (g • (↑(p ^ c * k.z ^ a * k.E ^ (n + 1) : k.S) : Ainf) -
          ↑(p ^ c * k.z ^ a * k.E ^ (n + 1) : k.S)) := by
      simp only [h_smul, zTau, β]
      push_cast
      -- The `b₂` terms cancel; what is left is `υ * hq'` rewritten by `hb₁'`.
      linear_combination ↑p ^ c * k.z.1 ^ (a + 1) * k.E.1 ^ (n + 1) *
        (υ * hq' - tau * k.z.1 * hb₁')
    have h_step :
        ↑(p ^ (c + cost 0 (n + 1)) * k.z ^ (a + 1) * k.E ^ n : k.S) ∈ S.liftIdeal r 1 i :=
      mem_liftIdeal_of_eq_mul_smul_sub _ β g h_mem h_der
    -- The cost of the step is `v(n + 1) + d`, and `v((n + 1)!) = v(n + 1) + v(n!)`.
    have h_step_cost : cost 0 (n + 1) = padicValNat p (n + 1) + k.differentBound := by norm_cast
    rw [mul_add, mul_one, Nat.factorial_succ,
      padicValNat.mul n.add_one_ne_zero n.factorial_ne_zero] at h_cost
    exact ih h_step (by omega) (by omega)

/-- Lowering by one the power of the coordinate `z = k.z` of the Kummer chart `k`: for a side `S`
and a letter `i`, if `p ^ c * z ^ n` lies in `S.liftIdeal r 0 i` and `1 ≤ n`, then so does
`p ^ (c + v_p(n) + 1) * z ^ (n - 1)`. -/
lemma p_pow_mul_z_pow_pred_mem_liftIdeal {S : PairingSide O} {r c n : ℕ} {i : Letter}
    (hn_pos : 1 ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i) :
    (p : Ainf) ^ (c + padicValNat p n + 1) * k.z.val ^ (n - 1) ∈ S.liftIdeal r 0 i := by
  -- Take `t` in `Γ'` with `t z = [ε] z` and put `v = v_p(n)`. As `E ≡ p` modulo `z`, there is an
  -- identity `τ (p ^ (v + 1) + z β') = α ([ε] ^ n - 1)`; multiplied by `p ^ c z ^ n` it reads
  -- `zτ (p ^ (c + v + 1) z ^ (n - 1) + β' p ^ c z ^ n) = α (t - 1) (p ^ c z ^ n)`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_add_of_le' hn_pos
  obtain ⟨t, ht : toGp t.1 • k.z.1 = WittVector.teichmuller p epsTilt ^ 1 * k.z.1⟩ :=
    k.exists_smul_z 1
  obtain ⟨α, β, h_lift : tau * k.E * (p ^ padicValNat p (m + 1) + β * k.z) =
      α * (WittVector.teichmuller p epsTilt ^ (m + 1) - 1)⟩ :=
    k.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one m.add_one_ne_zero
  obtain ⟨e, he⟩ : k.z ∣ k.E - p := k.z_dvd_E_sub_p
  have hE : (k.E : Ainf) - p = k.z * e := by exact_mod_cast congrArg Subtype.val he
  have h_lower : tau * ((p : Ainf) ^ (padicValNat p (m + 1) + 1) +
        k.z * (p ^ padicValNat p (m + 1) * e + β * k.E)) =
      α * (WittVector.teichmuller p epsTilt ^ (m + 1) - 1) := by
    linear_combination h_lift - tau * (p : Ainf) ^ padicValNat p (m + 1) * hE
  let f : k.S := p ^ c * k.z ^ (m + 1)
  have h_smul : toGp t.1 • f.1 =
      p ^ c * (WittVector.teichmuller p epsTilt ^ (m + 1) * k.z.1 ^ (m + 1)) := by
    simp [f, ht, mul_pow]
  have h_der : k.zTau * ((p : Ainf) ^ (c + padicValNat p (m + 1) + 1) * k.z.val ^ m +
      (p ^ padicValNat p (m + 1) * e + β * k.E) * f) = α * (toGp t.1 • f.1 - f) := by
    simp only [h_smul, f, zTau]
    push_cast
    linear_combination ↑p ^ c * k.z.1 ^ (m + 1) * h_lower
  rw [Nat.add_sub_cancel]
  exact mem_liftIdeal_of_eq_zTau_mul_smul_sub α _ ⟨_, t, rfl⟩ (by simpa [f] using h_mem) h_der

/-- Let `S : PairingSide O` be a pairing side and `i` a letter. This lemma repeatedly lowers the
power of the coordinate `z = k.z` of the Kummer chart `k`. If `p ^ c * z ^ n` lies in
`S.liftIdeal r 0 i`, `m ≤ n` and `c + n + v_p(n!) ≤ κ + m + v_p(m!)`, then `p ^ κ * z ^ m` lies in
the same ideal. -/
lemma p_pow_mul_z_pow_mem_liftIdeal_of_le {S : PairingSide O} {r c κ m n : ℕ} {i : Letter}
    (h_exponent : m ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i)
    (h_cost : c + n + padicValNat p n.factorial ≤ κ + m + padicValNat p m.factorial) :
    (p : Ainf) ^ κ * k.z.val ^ m ∈ S.liftIdeal r 0 i := by
  induction h_exponent generalizing c with
  | refl => exact mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) h_mem
  | @step n _ ih =>
    -- The step costs `v_p(n + 1) + 1`, and `v_p((n + 1)!) = v_p(n + 1) + v_p(n!)`.
    have h_pred : (p : Ainf) ^ (c + padicValNat p (n + 1) + 1) * k.z.val ^ n ∈
        S.liftIdeal r 0 i :=
      p_pow_mul_z_pow_pred_mem_liftIdeal n.succ_pos h_mem
    rw [Nat.factorial_succ, padicValNat.mul n.add_one_ne_zero n.factorial_ne_zero] at h_cost
    exact ih h_pred (by omega)

/-- Passing to the letter before, on a Kummer chart `k` with coordinate `z = k.z` in `Ainf`, the
ring A_inf: for a pairing side `S`, let every element of `S.jumpSet (k.letterFrob j)` be at most
`ω`. If `p ^ c * z ^ n` lies in `S.liftIdeal r 0 (k.letterFrob j)`, then
`p ^ (c + d * ω + v_p(ω!)) * z ^ ((n + ω) / p)` lies in `S.liftIdeal r 0 j`. Here `d` is
`k.differentBound`: `0` if the ramification index `e` is `1`, else `v_p(e) + 1`. -/
lemma p_pow_mul_z_pow_div_mem_liftIdeal {S : PairingSide O} {r c n ω : ℕ} {j : Letter}
    (h_wt : ∀ u ∈ S.jumpSet (k.letterFrob j), u ≤ ω)
    (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 (k.letterFrob j)) :
    (p : Ainf) ^ (c + k.differentBound * ω + padicValNat p ω.factorial) * k.z.val ^ ((n + ω) / p)
      ∈ S.liftIdeal r 0 j := by
  -- Multiply by `E ^ ω` to reach level one, trade each factor `E` for a factor `z`, and come
  -- down by Frobenius, which costs nothing more.
  have h_one : (↑((p : k.S) ^ c * k.z ^ n * k.E ^ ω) : Ainf) ∈
      S.liftIdeal r 1 (k.letterFrob j) := by
    simpa using mul_E_pow_mem_liftIdeal_one h_mem h_wt
  have h_traded : (p : Ainf) ^ (c + k.differentBound * ω + padicValNat p ω.factorial) *
      k.z.val ^ (n + ω) ∈ S.liftIdeal r 1 (k.letterFrob j) :=
    mem_liftIdeal_of_mul_E_pow h_one le_rfl le_rfl
  exact mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob _ _ (Nat.mul_div_le (n + ω) p)
    (by simpa using h_traded)
    (by rw [padicValNat_mul_div_factorial])

/-- Let the Kummer chart `k` be unramified (`k.E = k.z + p` and `k.e = 1`) and `p ≥ 5`. If at every
letter `j` all elements of `S.jumpSet j`, the jump set of the lattice Y of `S`, are at most
`(p - 3) (s + t)`, then `p ^ s * k.E ^ t` kills the cokernel at the letter `i`: it multiplies the
constants at `i` into the image of the elements of the extension with the standard exponents of
level `0`. -/
lemma killsCokernel_of_isUnramified {S : PairingSide O} {i : Letter} (s t : ℕ)
    (h_jumps : ∀ j : Letter, ∀ u ∈ S.jumpSet j, u ≤ ↑((p - 3) * (s + t))) (h_unram : k.IsUnramified)
    (hp : 5 ≤ p) : S.KillsCokernel i s t := by
  -- All `p ^ (s + t - m) * z ^ m` lie in the ideal modulo `p ^ (s + t + 1)`. By Nakayama the
  -- modulus can be dropped, and `p ^ s * (z + p) ^ t` is a combination of these monomials.
  obtain ⟨b, hb_mem, hb_le⟩ : ∃ b : ℕ,
      (∀ i : Letter, k.z.1 ^ b ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i) ∧
        (p - 1) * b ≤ k.e * ((p - 3) * (s + t) + (s + t)) :=
    exists_z_pow_mem_liftIdeal h_jumps (s + t)
  obtain ⟨hE : k.E = k.z + p, he : k.e = 1, -⟩ := h_unram
  -- Legendre's formula gives `(p - 1) v_p(b!) ≤ b`.
  have legendre : (p - 1) * padicValNat p b.factorial ≤ b :=
    (sub_one_mul_padicValNat_factorial b).trans_le (Nat.sub_le _ _)
  have val_le : b + padicValNat p b.factorial ≤ s + t := by
    refine Nat.le_of_mul_le_mul_left (c := p - 2) ?_ (by omega)
    calc (p - 2) * (b + padicValNat p b.factorial)
        ≤ (p - 2) * b + (p - 1) * padicValNat p b.factorial := by
          rw [mul_add]
          gcongr
          omega
      _ ≤ (p - 2) * b + b := by gcongr
      _ = (p - 1) * b := by rw [← Nat.succ_mul, show (p - 2).succ = p - 1 by omega]
      _ ≤ (p - 3) * (s + t) + (s + t) := by simpa [he] using hb_le
      _ = (p - 2) * (s + t) := by rw [← Nat.succ_mul, show (p - 3).succ = p - 2 by omega]
  -- Lowering `z ^ max b m` to `z ^ m` costs `b + v_p(b!) - (m + v_p(m!)) ≤ s + t - m` if `m < b`.
  have monomial_mem (m : ℕ) :
      p ^ (s + t - m) * k.z.1 ^ m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i := by
    have h_max : p ^ 0 * k.z.1 ^ max b m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i :=
      mem_of_dvd _ (by simp [pow_dvd_pow]) (hb_mem i)
    have h_cost : 0 + max b m + padicValNat p (max b m).factorial ≤
        s + t - m + m + padicValNat p m.factorial := by
      rcases max_cases b m with ⟨h_max_eq, -⟩ | ⟨h_max_eq, -⟩ <;> rw [h_max_eq] <;> omega
    exact p_pow_mul_z_pow_mem_liftIdeal_of_le (le_max_right b m) h_max h_cost
  apply liftIdeal_le_of_p_pow_mem (c := s + t) (by simpa using monomial_mem 0)
  suffices h_sum : ∑ m ∈ Finset.range (t + 1), p ^ s * (k.z.1 ^ m * p ^ (t - m) * t.choose m) ∈
      S.liftIdeal (p ^ (s + t + 1)) 0 i by
    simpa [hE, add_pow, Finset.mul_sum] using h_sum
  refine sum_mem fun m _ ↦ mem_of_dvd _ ?_ (monomial_mem m)
  grw [add_tsub_le_assoc]
  exact ⟨t.choose m, by ring⟩

/-- Coming back through `J` letters, for a side `S` on a Kummer chart `k` of a group `Γ` over G_p,
with coordinate `z = k.z`. Let `z ^ a` lie in `S.liftIdeal r 0 j` for every letter `j`. Let the jump
sets `S.jumpSet j` be bounded by `ω` at the letters `j = (k.letterFrob ^ t) i = i ^ p ^ t` with
`1 ≤ t ≤ J`. Then some `p ^ c * z ^ n` with `c ≤ J (d ω + v_p(ω!))` and
`n ≤ a / p ^ J + ω / (p - 1)` lies in `S.liftIdeal r 0 i`, where `d = k.differentBound`. -/
lemma exists_p_pow_mul_z_pow_mem_liftIdeal_and_le {S : PairingSide O} {r a ω J : ℕ}
    (ha_mem : ∀ j : Letter, k.z.val ^ a ∈ S.liftIdeal r 0 j) {i : Letter}
    (h_next : ∀ t ∈ Finset.Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ ω) :
    ∃ c n : ℕ, (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i ∧
      c ≤ J * (k.differentBound * ω + padicValNat p ω.factorial) ∧
      (n : ℝ) ≤ a / p ^ J + ω / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hp_sub : (0 : ℝ) < p - 1 := sub_pos.2 hp
  induction J generalizing i with
  | zero => exact ⟨0, a, by simpa using ha_mem i, by simp, by simp [div_nonneg, hp_sub.le]⟩
  | succ J ih =>
    -- Come back to `k.letterFrob i` from the `J` letters after it, then to `i` by one more step.
    have h_later : ∀ t ∈ Finset.Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) (k.letterFrob i)),
      u ≤ ω :=
      fun t ht ↦ h_next (t + 1) (by grind)
    have h_first : ∀ u ∈ S.jumpSet (k.letterFrob i), u ≤ ω := h_next 1 (by simp)
    obtain ⟨c, n, h_mem, hc_le, hn_le⟩ := ih h_later
    refine ⟨c + k.differentBound * ω + padicValNat p ω.factorial, (n + ω) / p,
      p_pow_mul_z_pow_div_mem_liftIdeal h_first h_mem, by linarith, ?_⟩
    calc (((n + ω) / p : ℕ) : ℝ) ≤ (n + ω) / p := mod_cast Nat.cast_div_le
      _ ≤ (a / p ^ J + ω / (p - 1) + ω) / p := by gcongr
      _ = a / p ^ (J + 1) + ω / (p - 1) := by field

/-- Let the jump sets `S.jumpSet j` be bounded by `ω` at every letter `j` and by `ω'` at the `J`
letters `(k.letterFrob ^ t) i = i ^ p ^ t` with `1 ≤ t ≤ J`, and let `8 e ≤ p ^ (J + 1)` for the
ramification index `e = k.e`. If `κ ≥ 2 J d ω' + (2 J + 4) ω' / (p - 1) + 8 e ω / p ^ (J + 1)` with
`d = k.differentBound`, then `p ^ κ` kills the cokernel at `i`: it multiplies the constants at `i`
into the image of the elements of the extension of C by Y with the standard exponents of level
`0`. -/
lemma killsCokernel_zero_of_jumps_le {S : PairingSide O} {ω ω' J κ : ℕ} {i : Letter}
    (h_jumps : ∀ j : Letter, ∀ u ∈ S.jumpSet j, u ≤ ω)
    (h_next : ∀ t ∈ Finset.Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ ω')
    (h_ram : 8 * k.e ≤ p ^ (J + 1))
    (hκ : (2 * J * k.differentBound * ω' : ℝ) + (2 * J + 4) * ω' / (p - 1) +
      8 * k.e * ω / p ^ (J + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by
  -- Start from a power `z ^ a` in the ideals modulo `p ^ (κ + 1)`, come back through the `J`
  -- letters, remove the power of `z` that is left, and use Nakayama's lemma.
  obtain ⟨a, ha_mem, ha_le⟩ : ∃ a : ℕ,
      (∀ j : Letter, k.z.val ^ a ∈ S.liftIdeal (p ^ (κ + 1)) 0 j) ∧
        (p - 1) * a ≤ k.e * (ω + κ) :=
    exists_z_pow_mem_liftIdeal h_jumps κ
  obtain ⟨c, n, h_mem, hc_le, hn_le⟩ : ∃ c n : ℕ,
      (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal (p ^ (κ + 1)) 0 i ∧
      c ≤ J * (k.differentBound * ω' + padicValNat p ω'.factorial) ∧
      (n : ℝ) ≤ a / p ^ J + ω' / (p - 1) :=
    exists_p_pow_mul_z_pow_mem_liftIdeal_and_le ha_mem h_next
  have h_cost : c + n + padicValNat p n.factorial ≤ κ :=
    add_add_padicValNat_factorial_le hc_le hn_le ha_le h_ram hκ
  have h_removed : (p : Ainf) ^ κ * k.z.val ^ 0 ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
    p_pow_mul_z_pow_mem_liftIdeal_of_le n.zero_le h_mem (by omega)
  exact killsCokernel_of_p_pow_mem_liftIdeal (by simpa using h_removed)

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CutExponentBounds
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes

This file concerns two paired sides `S`, `S'` over a Kummer chart, whose distinguished element is
written `E`. Letters `i : k.Letter` are permuted by Frobenius `k.letterFrob`. The jumps
`S.jumpSet i`, `S'.jumpSet i` lie in `[-η, η] ∪ ∓ε i • [β i, β i + V]` (`New.Lift.FitsWindows`),
with opposite far windows, and `V + 4η ≤ W`. A cut a bounded number of letters back from each
letter then gives the bound for the exponent in `New.Lift.Pairing.IsScaledCupCoboundary`; two
choices of cuts treat the cases of two sizes of far windows: one where the thick letters, those
with the larger size, are sparse, and one where they form any pattern.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut`: at a cut `i`, `p ^ κ * E ^ s i`
  kills the cokernel.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_hasSignBefore`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap`: the stop of the walk at a
  plain cut and at a cut with a long gap.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows`: the scheme.
  It derives the bound from a cut 1 to `2J + 1` letters back from each letter.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern`: two choices of
  cuts and constants.

Notions from other files:
* `New.Lift.KummerChart`: a ring `k.S` = Λ⟦z⟧ in A_inf, where Λ = `WittFq k.f` = W(𝔽_{p^f}), and a
  subgroup Γ' of Γ of index prime to p that fixes Λ. It is unramified (`IsUnramified`) if E = z + p
  and the ramification index `k.e` is 1. The number `k.differentBound` is 0 if `k.e = 1` and
  v_p(e) + 1 otherwise.
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in the tilt of the ring of integers of C_p; `i.stepBack a` is the
  letter `a` Frobenius steps back.
* `New.Lift.KummerChart.PairingSide`, `New.Lift.KummerChart.PairingSide.KillsCokernel`: one side
  of a pairing: lattices Y and C (`paramLattice`), an O-linear map `cocycleMap` from C to the
  crystalline cocycles Z_f(Y), and for each letter a finite set of integers that contains 0, the
  jumps. The extension `extensionLattice` of C by Y maps by `projTrivial` to `trivialLattice`, the
  lattice C with trivial action. `KillsCokernel`: `p ^ κ * E ^ s` multiplies the part of A_inf ⊗ C
  at a letter into the image of the standard module of level 0 of the extension.
* `New.Lift.KummerChart.PairingSide.pointsOver`: `S.pointsOver c i e o d` is the set of the vectors
  `x` of the Kisin module of the extension, with all φ^a E inverted, that lie over `p ^ e c` at `i`,
  have the orders `o` and have the depth `d`: every `g • x - x` with `g` in Γ' has exponents `d`.
* `New.Lift.raisedOrdersAtZero`: the orders `raisedOrdersAtZero t` are `-u` on the jump `u`, raised
  by `t` at E. The vectors with orders `raisedOrdersAtZero (-s)` have a pole of order at most `s` at
  E.
* `New.Lift.Pairing.IsSafeMoveFst`, `New.Lift.Pairing.IsSafeMoveSnd`: one side moves by a vector
  while the other rests at a point `x`. The move is safe for `κ` if, for all `g` in Γ', `p ^ κ`
  times the pairing of `g • x - x` with the move (for the second side, with `g` times the move) lies
  in the image of W(𝔪^♭).

## Relation to the literature

Take crystalline lattices with weights in short windows near 0 and near large weights, in the cases
of no small negative weight, two sizes, or sparse large weights. For these, an explicit power of p,
independent of the rank, makes crystalline classes cup to zero with those of congruent dual
lattices. This bounds the loss at the places above p in the Selmer bound. The case of small weights
and a rank-free factorial torsion bound by Sen operators are known in the literature. Related work:
Gao–Liu, Integral filtered Sen theory and applications, 2024; Iovita–Marmora, Continuity of the
finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first syntomic cohomology groups, 2026.
-/

namespace New.Lift.KummerChart

section SparseThickLetters

open _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

namespace PairingSide

variable {O : k.Coeffs} {S S' : PairingSide O}

/-- Let `S` be a side whose jumps at each letter `i` are at most `β i + W`. Let the size conditions
`CutSizes` hold: `β + s + W ≤ 2 b` for the shifts `s`, the cost `X` is large against `n`, `W` and
`G`, with `G ≤ (p - 1) n`, the depth `2 b` costs `δ` over `J + 1` letters, and
`κ > 12 ((J + 1) X + δ)` (`s₀` plays no part). If `β + W ≤ G` at the `J` letters after `i`, then
`p ^ κ` kills the cokernel at `i`: it multiplies `A_inf ⊗ C`, for the lattice
`C = S.paramLattice`, into the image of the extension of level `0`. -/
lemma killsCokernel_zero_of_next_le {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_next : ∀ t ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) : S.KillsCokernel i κ 0 := by
  -- All jumps are at most `2 b` and those at the `J` letters after `i` are at most `G`. The size
  -- conditions bound the three terms of the cokernel bound with weights by multiples of `X`, `δ`.
  have h_jump_all (i' : k.Letter) (u : ℤ) (hu : u ∈ S.jumpSet i') : u ≤ (2 * b : ℕ) := by
    have h_far : β i' + s i' + W ≤ 2 * b := h_sizes.far_le i'
    have h_le : u ≤ β i' + W := h_jump i' u hu
    omega
  have h_jump_next : ∀ t ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ G :=
    fun t ht u hu ↦ (h_jump _ u hu).trans (mod_cast h_next t ht)
  refine killsCokernel_zero_of_jumps_le h_jump_all h_jump_next h_sizes.ramification_le ?_
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h_step : k.differentBound * G + n ≤ X := by
    linarith [h_sizes.le_cost, Nat.zero_le ((J + 1 + k.differentBound) * W)]
  have h_different : (k.differentBound * G : ℝ) ≤ X := mod_cast le_of_add_le_left h_step
  have h_thin : (G : ℝ) / (p - 1) ≤ X := by
    have h_nat : G ≤ (p - 1) * X :=
      h_sizes.thin_le.trans (Nat.mul_le_mul_left _ (le_of_add_le_right h_step))
    rw [div_le_iff₀' (sub_pos.2 (mod_cast hp)), ← Nat.cast_pred (by omega)]
    exact_mod_cast h_nat
  have h_depth : (k.e * (2 * b : ℕ) : ℝ) / p ^ (J + 1) ≤ δ :=
    (div_le_iff₀' (by positivity)).2 (mod_cast h_sizes.ramification_mul_le)
  have h_total : 2 * J * X + (2 * J + 4) * X + 8 * δ ≤ κ := by
    linarith [h_sizes.cost_lt, Nat.zero_le (J * X)]
  calc _ = (2 * J * (k.differentBound * G) : ℝ) + (2 * J + 4) * (G / (p - 1)) +
          8 * (k.e * (2 * b : ℕ) / p ^ (J + 1)) := by ring
    _ ≤ 2 * J * X + (2 * J + 4) * X + 8 * δ := by gcongr
    _ ≤ κ := mod_cast h_total

/-- The cokernel at a cut of the side `S`. Let its jumps at each letter `i` be at most `β i + W`,
for shifts `s i`, and let the size conditions `CutSizes` hold. Then `p ^ κ * E ^ s i`, with `E` the
distinguished element, kills the cokernel of the extension over `S.paramLattice` at every letter `i`
with `IsKillingCut`: `s i = 0` and the next `J` letters have `β + W ≤ G`, or the chart is
unramified, `p ≥ 5` and `s₀ - κ ≤ s i < β i`. -/
lemma killsCokernel_of_isKillingCut_oai {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : S.KillsCokernel i κ (s i) := by
  cases h_cut with
  | of_thin hs_zero h_next =>
    simpa only [hs_zero] using killsCokernel_zero_of_next_le h_sizes h_jump h_next
  | of_isUnramified _ hk hp hs₀ =>
    have h_bound (i' : k.Letter) : β i' + W ≤ (p - 3) * (κ + s i) :=
      (h_sizes.far_le_of_five_le hp i').trans (Nat.mul_le_mul_left (p - 3) hs₀)
    exact killsCokernel_of_isUnramified κ (s i)
      (fun i' u hu ↦ (h_jump i' u hu).trans (mod_cast h_bound i')) hk hp

end PairingSide

end SparseThickLetters

end New.Lift.KummerChart
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut_oai
