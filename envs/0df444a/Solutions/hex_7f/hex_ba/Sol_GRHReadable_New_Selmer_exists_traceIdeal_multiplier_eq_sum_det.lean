-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_traceIdeal_multiplier_eq_sum_det
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:33.633832+00:00
-- url     : https://prove2.me/submissions/028b3c52-298a-4b0c-9fa2-42e14ef4d0bb

import Mathlib
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.Eigenvalues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenvalues: traces of powers, common eigenvectors, Amitsur's theorem, Sylvester's law

This file collects linear algebra on eigenvalues and characteristic polynomials. It expresses traces
of powers and determinants such as `det (1 - c N)` through the roots of the characteristic
polynomial.

## Main definitions and results

* `New.exists_eigenvector_of_commute`: common eigenvectors of endomorphisms that preserve a
  finite-dimensional subspace `S` and commute on it, over an algebraically closed field.
* `New.exists_eigenvector_of_trace_mul_eq`: if twisted traces of a commuting family `A'` are
  proportional to traces of a commuting family `A`, a generalised eigensystem of `A` on which one
  operator has non-zero trace extends to an eigensystem of `A'` that is invariant under the twist.
* `New.amitsur_charpoly_mem_of_span` (Amitsur): for an algebra map to matrices, it suffices to check
  on a spanning set that the coefficients of the characteristic polynomials lie in the base ring.
  The proof works with det (1 - t ρ(w)) modulo a power of t and factors 1 - t ρ(w) step by step.
* `New.isConj_diagonal_of_isRoot_charpoly`: a complex square matrix whose characteristic polynomial
  vanishes at pairwise distinct numbers x_i, one for each index i, is conjugate to the diagonal
  matrix with entries x_i.
* `New.sylvester_law_of_inertia`: Sylvester's law of inertia for sign matrices.

## Relation to the literature

Known result: Amitsur's theorem that integral characteristic polynomials on a spanning set give them
on the whole algebra. It is a consequence of Amitsur's formula for the characteristic polynomial of
a sum of matrices. Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices,
Linear and Multilinear Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of
pseudocharacters of a profinite group and pseudorepresentations over arbitrary rings, LMS Lecture
Note Ser. 414 (2014), (1.5).
-/

/-! ## Traces of powers as power sums of eigenvalues -/

/-! ## The trace of an idempotent matrix -/

/-! ## Sorting by adjacent swaps and common eigenvectors -/

/-! ## Eigensystems from a twisted trace identity -/

/-!
## Amitsur's theorem on integral characteristic polynomials

Let ρ be a B-algebra map from a ring Λ to n × n matrices over a commutative B-algebra A. The
question is when the characteristic polynomials of the ρ(w) have coefficients in the image of B, the
range of `algebraMap B A`.
-/

namespace New

variable {B A n Λ : Type*} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A]
  [Ring Λ] [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A)

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Submodule _root_.AdjoinRoot _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Algebra _root_.GRHReadable.Function _root_.Function

/-- Let ρ be a B-algebra map from Λ to square matrices over a commutative B-algebra A. If all
characteristic polynomials of the ρ(w) have coefficients in the image of B, then for each w there
are F in B with det ρ(w) = F and v in Λ with ρ(v) ρ(w) = ρ(w) ρ(v) = F • 1.

This is a consequence of the Cayley–Hamilton theorem for ρ(w): when the characteristic polynomial
has coefficients from B, the determinant of ρ(w) is ρ(v) ρ(w) with v in Λ. -/
lemma exists_adjugate_of_charpoly_mem
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) (w : Λ) :
    ∃ (v : Λ) (F : B), (ρ w).det = algebraMap B A F ∧ ρ v * ρ w = F • 1 ∧ ρ w * ρ v = F • 1 := by
  -- Let `Q` over `B` lift the characteristic polynomial of `ρ (-w)`, and write
  -- `Q = divX Q * X + C (Q.coeff 0)`. Then `Q.coeff 0` maps to `det (ρ w)`, and by Cayley–Hamilton
  -- `divX Q` at `-w` is the required adjugate.
  obtain ⟨Q, hQ⟩ : ∃ Q : B[X], Q.map (algebraMap B A) = (ρ (-w)).charpoly :=
    (lifts_iff_coeff_lifts _).2 (h_coeff (-w))
  let v : Λ := Q.divX.aeval (-w)
  have det_eq : (ρ w).det = algebraMap B A (Q.coeff 0) := by
    simpa [eval_charpoly, eval_map] using congrArg (Polynomial.eval 0) hQ.symm
  have cayley_hamilton : ρ v * ρ w = Q.coeff 0 • 1 := by
    have vanish : aeval (ρ (-w)) ((Q.divX * X + C (Q.coeff 0)).map (algebraMap B A)) = 0 := by
      rw [Q.divX_mul_X_add, hQ, aeval_self_charpoly]
    simpa [v, ← aeval_algHom_apply, neg_add_eq_zero, algebraMap_eq_smul_one] using vanish
  have comm : ρ w * ρ v = ρ v * ρ w := by
    simpa [v, ← aeval_algHom_apply] using congrArg (aeval (-ρ w)) (X_mul (p := Q.divX))
  exact ⟨v, Q.coeff 0, det_eq, cayley_hamilton, comm.trans cayley_hamilton⟩

/-- Amitsur's theorem. Let ρ be a B-algebra map from Λ to square matrices over a commutative
B-algebra A. If Λ is spanned over B by the elements s for which the characteristic polynomial of
ρ(s) has all coefficients in the image of B in A, then every w in Λ has this property. -/
lemma amitsur_charpoly_mem_of_span
    (hρ : span B {s : Λ | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range} = ⊤) (w : Λ)
    (k : ℕ) : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by
  -- Work modulo `t ^ e = 0` over `R = B[t]`, the image of `B[X]` in `A[X] / X ^ e`. By descending
  -- induction on `j`, adding `t ^ j • γ` to `β` keeps `det (1 - t • f β)` in `R`. So
  -- `det (1 - t • ρ w)`, the reversed characteristic polynomial at `t`, lies in `R`.
  -- The `k`-th coefficient sits in degree `e - 1` of the reversed polynomial.
  let e : ℕ := revAt (ρ w).charpoly.natDegree k + 1
  let R : Subalgebra B (AdjoinRoot (X ^ e : A[X])) := (aeval (root (X ^ e : A[X]))).range
  let t : R := ⟨aeval (root (X ^ e : A[X])) (X : B[X]), X, rfl⟩
  -- `f` is the extension of `ρ` to `R ⊗ Λ`.
  let f : TensorProduct B R Λ →ₐ[R] Matrix n n (AdjoinRoot (X ^ e : A[X])) :=
    ((ofAlgHom B (X ^ e : A[X])).mapMatrix.comp ρ).liftEquiv B R _ _
  have det_eq (s : Λ) (c : R) :
      det (1 - c • f (1 ⊗ₜ s)) = (ρ s).charpoly.reverse.aeval (c : AdjoinRoot (X ^ e : A[X])) := by
    simp [f, reverse_charpoly, charpolyRev, AlgHom.map_det, R.smul_def, map_sub, Matrix.map_smul',
      comp_def]
  let S : Set Λ := {s | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range}
  have det_mem (s : Λ) (hs : s ∈ S) (c : R) : det (1 - c • f (1 ⊗ₜ s)) ∈ R := by
    obtain ⟨y, hy⟩ : ∃ y : B[X], y.map (algebraMap B A) = (ρ s).charpoly :=
      (lifts_iff_coeff_lifts _).2 hs
    simp [det_eq, reverse, ← hy, reflect_map]
  -- The tensors `1 ⊗ₜ s`, `s ∈ S`, span `R ⊗ Λ` over `R`.
  have mem_span (γ : TensorProduct B R Λ) : γ ∈ span R (TensorProduct.mk B R Λ 1 '' S) := by
    simp [← baseChange_span, show span B S = ⊤ from hρ]
  have stable (j : ℕ) (hj : j ≤ e) (γ β : TensorProduct B R Λ) :
      det (1 - t • f β) ∈ R → det (1 - t • f (β + t ^ j • γ)) ∈ R := by
    induction hj using Nat.decreasingInduction generalizing γ β with
    | self =>
      have t_pow : t ^ e = 0 := Subtype.ext (by simp [t, ← mk_X, ← map_pow])
      simp [t_pow]
    | of_succ j _ ih =>
      induction mem_span γ using closure_induction generalizing β with
      | zero => simp
      | add γ γ' _ _ ih_γ ih_γ' =>
        intro hβ
        simpa [smul_add, ← add_assoc] using ih_γ' _ (ih_γ β hβ)
      | smul_mem c x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        intro hβ
        -- Multiplying by `1 - t ^ (j + 1) • c • s` adds `t ^ j • c • s` to `β`, up to the error
        -- `t ^ (j + 1) • δ`, which the induction hypothesis removes.
        let δ : TensorProduct B R Λ := c • β * 1 ⊗ₜ s
        let β' : TensorProduct B R Λ := β + t ^ j • c • (1 : R) ⊗ₜ[B] s - t ^ (j + 1) • δ
        have factor : 1 - t • f β' = (1 - t • f β) * (1 - (t ^ (j + 1) * c) • f (1 ⊗ₜ s)) := by
          simp only [β', δ, map_sub, map_add, map_smul, map_mul, sub_mul, mul_sub, mul_one, one_mul,
            smul_mul_assoc, mul_smul_comm]
          module
        have h_mem : det (1 - t • f β') ∈ R := by
          rw [factor, det_mul]
          exact mul_mem hβ (det_mem s hs _)
        simpa [β'] using ih δ β' h_mem
  -- The case `j = 0`, `β = 0`: `det (1 - t • ρ w)` is the value at `t` of some `q : B[X]`.
  obtain ⟨q, hq⟩ : det (1 - t • f (0 + t ^ 0 • (1 : R) ⊗ₜ[B] w)) ∈ R :=
    stable 0 e.zero_le (1 ⊗ₜ w) 0 (by simp)
  -- `q` agrees with the reversed characteristic polynomial in all degrees below `e`.
  have h_agree : ∀ d < e,
      algebraMap B A (q.coeff d) = (ρ w).charpoly.coeff (revAt (ρ w).charpoly.natDegree d) := by
    simpa [aeval_eq_of_algebra, det_eq, t, X_pow_dvd_iff, sub_eq_zero, coeff_reverse] using hq
  exact ⟨q.coeff (e - 1), by simpa [e] using h_agree (e - 1) (Nat.lt_succ_self _)⟩

end New

/-!
## Diagonalisation and Sylvester's law of inertia

Linear algebra over ℂ for square matrices indexed by a finite type n.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.FittingBlock
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Modules of functions, Fitting ideals and trace ideals for Ribet's method

This file bounds Fitting ideals of modules `R^s / N` over `R = O[X j]`, `O` a discrete valuation
ring, through modules of functions, and states the conditions on traces and on common Ribet
elements. Each index `j : J` carries two pairs `τ j`, `τ' j` and `φ j`, `φ' j` of elements of `G`.
In the application `τ' j` is the inverse of the conjugate of `τ j`, so that `c (τ j) - c (τ' j)`
is the value at `τ j` of the sum of a cocycle `c` and its conjugate, an even class; likewise for
`φ`. The file also gives the linear algebra for several characters and for the main summand.

## Main definitions and results

* `New.Selmer.HasTriangleCost`, `New.Selmer.exists_mul_prod_X_mem_fittingIdeal`: if the module of
  functions `New.Selmer.formsMod` attached to `N ⊆ R^s`, `R = O[X j]`, satisfies a triangular
  condition along a finite set `I` of indices and a bound on lengths, then the Fitting ideal of
  `R^s / N` contains `∏ j ∈ I, X j` times a polynomial whose constant coefficient has bounded
  valuation.
* `New.Selmer.IsTraceIdeal`: an algebra `S` of families of polynomials in variables `X j` holds the
  characteristic polynomials, and an `S`-submodule `𝒥` holds the traces of given relations.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.formsMod Φ z N p`: the functions `g ↦ Ψ (z g)` on `G`, where `Ψ : O^n → O / p` runs
  over the `O`-linear maps that vanish on `Φ⁻¹ N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice
open _root_.Finsupp (linearCombination)
open _root_.MvPolynomial hiding X C aeval eval funext comap ext

-- The coefficientwise map makes `MvPolynomial J L` an algebra over `MvPolynomial J O`.
attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Let `χ x` (`x : Y`) be representations of the group algebra `Λ[G]` by `σ × σ` matrices and `η₀`
the augmentation, and let every `g - 1` be, up to elements that every `χ x` kills, in the left ideal
spanned by the `y i`. Further let `S` be an algebra of families `Y → L[X j]`, where `L[X j]` is
`MvPolynomial J L`, and `𝒥` an `S`-module of such families, and let `b` lie in the left ideal
spanned by the `w` with `x ↦ tr (χ x (w g))` in `𝒥` for every `g`. If `η₀ m = 0`, then
`b + m ρ₀ = b' + m' ρ₀` with `b'` in that left ideal and `m'` in the left ideal spanned by the
`y i`. -/
lemma exists_mem_span_add_mul_eq_add_mul {S : Subalgebra O (Y → MvPolynomial J L)}
    (𝒥 : Submodule S (Y → MvPolynomial J L)) {Λ ι : Type} [CommRing Λ]
    [Algebra Λ (MvPolynomial J L)] (χ : Y → Λ[G] →ₐ[Λ] Matrix σ σ Λ) (η₀ : Λ[G] →ₐ[Λ] Λ)
    (hη₀ : ∀ g : G, η₀ (.single g 1) = 1) (y : ι → Λ[G])
    (hy : ∀ g : G, ∃ m ∈ span Λ[G] (Set.range y), ∀ x : Y, χ x (.single g 1) = χ x m + 1)
    (ρ₀ : Λ[G]) {b m : Λ[G]}
    (hb : b ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥})
    (hm : η₀ m = 0) :
    ∃ b' ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥},
      ∃ m' ∈ span Λ[G] (Set.range y), b + m * ρ₀ = b' + m' * ρ₀ := by
  -- Under every `χ x`, an element `l` is some `l'` in the span plus the scalar `η₀ l`.
  have h_aug (l : Λ[G]) : ∃ l' ∈ span Λ[G] (Set.range y),
      ∀ x : Y, χ x l = χ x l' + algebraMap Λ (Matrix σ σ Λ) (η₀ l) := by
    induction l using MonoidAlgebra.induction_on with
    | of g => simpa [hη₀] using hy g
    | add l₁ l₂ ih₁ ih₂ =>
      obtain ⟨l₁', hl₁', hl₁'_eq⟩ := ih₁
      obtain ⟨l₂', hl₂', hl₂'_eq⟩ := ih₂
      refine ⟨l₁' + l₂', add_mem hl₁' hl₂', fun x ↦ ?_⟩
      simp only [map_add, hl₁'_eq, hl₂'_eq]
      abel
    | smul c l ih =>
      obtain ⟨l', hl', hl'_eq⟩ := ih
      refine ⟨c • l', smul_of_tower_mem _ c hl', fun x ↦ ?_⟩
      simp only [hl'_eq, map_mul, Algebra.smul_def, mul_add, AlgHom.commutes,
        Algebra.algebraMap_self_apply]
  -- As `η₀ m = 0`, the difference `(m - m') ρ₀` is killed by every `χ x`.
  obtain ⟨m', hm', hm'_eq⟩ : ∃ m' ∈ span Λ[G] (Set.range y), ∀ x : Y, χ x m = χ x m' := by
    simpa [hm] using h_aug m
  have h_kill : (m - m') * ρ₀ ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥} :=
    subset_span fun g ↦ by simp [hm'_eq, ← Pi.zero_def]
  refine ⟨b + (m - m') * ρ₀, add_mem hb h_kill, m', hm', ?_⟩
  rw [sub_mul, add_assoc, sub_add_cancel]

end SmallLemmas

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMatrices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied rows and the matrices of Ribet's method to first order

This file sets up Ribet's method to first order: the action of `O[X j][G]` through representations
and characters, the tie ideal and the tied rows. It then finds matrices of tied rows with bounded
determinant on the main summand, and matrices of tied rows that serve all characters at once
through Fitting ideals.

## Main definitions and results

* `New.Selmer.tieIdeal`, `New.Selmer.tiedRows`: the left ideal of `O[X j][G]` spanned by what every
  `u x` kills, `p I`, the relations that tie `τ k` to `φ k`, and `I ρ₀`, with `I` the augmentation
  ideal; and the rows whose element lies in it. The actions are `polyAction` and `polyChar`; the
  relations are `coordRows_cocycle_mem_tiedRows` and the lemmas after it.
* `New.Selmer.exists_tiedRows_addVal_det_le`: the main summand, for the tied rows: matrices of
  tied rows whose determinant on the block is bounded by the length of a module of cocycles.
* `New.Selmer.nonempty_characterRows`: matrices of tied rows that serve all characters at once.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.IsCharacterCocycle` (`FittingBlock`): a cocycle `c : G → O / p` for the character
  `χ` that obeys the linear relations among the `(u x g - 1)_x` and vanishes at the `δ v`; if
  `c γ = 0`, then every `χ g - 1` kills `c a`.
* `New.Selmer.IsDetectedBy` (`FittingBlock`): an element of the module that vanishes on `s` is zero.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

/-! ### The set-up of Ribet's method to first order

The group algebra `Λ[G]`, `Λ = O[X j]`, acts through every representation and character over `O`
(`polyAction`, `polyChar`). -/

section SetUp

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The element `c g` of `O[X j][G]` acts by `c` times the matrix `ρ g`. -/
lemma polyAction_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (c : MvPolynomial J O) :
    polyAction J ρ (MonoidAlgebra.single g c) =
      c • (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
  simp [polyAction]

/-- The action of a polynomial in a group element `g` is that polynomial in the matrix `ρ g`. -/
lemma polyAction_aeval {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (P : O[X]) :
    polyAction J ρ (aeval (MonoidAlgebra.single g (1 : MvPolynomial J O)) P) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (ρ g) P) := by
  have h_single : (polyAction J ρ).restrictScalars O (MonoidAlgebra.single g 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
    simp [polyAction_single]
  rw [← aeval_algHom_apply (Algebra.ofId O (MvPolynomial J O)).mapMatrix, ← h_single,
    aeval_algHom_apply, AlgHom.restrictScalars_apply]

/-- The element `c g` of `O[X j][G]` acts by `c * ξ g`. -/
lemma polyChar_single (ξ : G →* O) (g : G) (c : MvPolynomial J O) :
    polyChar J ξ (MonoidAlgebra.single g c) = c * .C (ξ g) := by
  simp [polyChar]

/-- The entry `i` of the row of `m` is `m i` times the unit of `O[X j][G]`. -/
lemma coordRows_apply {ι : Type} (m : ι → O) (i : ι) :
    coordRows J ι m i = m i • (1 : (MvPolynomial J O)[G]) :=
  rfl

lemma rowValue_apply {ι : Type} [Fintype ι] (gen : ι → G) (r : ι → (MvPolynomial J O)[G]) :
    rowValue J gen r = ∑ i : ι, r i * (MonoidAlgebra.single (gen i) 1 - 1) :=
  rfl

/-- An element `r` lies in `traceLeftIdeal` if for every `g` the family of the traces of `r g` under
the `u x` lies in `𝒥`. -/
lemma mem_traceLeftIdeal_of_forall {r : (MvPolynomial J O)[G]}
    (h_trace : ∀ g : G, (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      (polyAction J (u x) r * polyAction J (u x) (MonoidAlgebra.single g 1)).trace) ∈ 𝒥) :
    r ∈ traceLeftIdeal u 𝒥 :=
  subset_span h_trace

/-- The trace of a matrix over `O`, read in `MvPolynomial J L`, is the trace of its image over
`O[X j]`. -/
lemma C_algebraMap_trace (A : Matrix σ σ O) :
    MvPolynomial.C (algebraMap O L A.trace) = algebraMap (MvPolynomial J O) (MvPolynomial J L)
      ((Algebra.ofId O (MvPolynomial J O)).mapMatrix A).trace := by
  simp [trace]

end SetUp

section TiedRows

variable {O Y G J σ : Type} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G]
  (u : Y → G →* Matrix σ σ O)

variable {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} {p : O} {τ φ : J × Bool → G}
  {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- Under `u x`, the element `∑ m i (gen i - 1)` of the row of a vector `m` over `O` acts as the
combination of the matrices `u x (gen i) - 1` with coefficients `m i`. -/
lemma polyAction_rowValue_coordRows (x : Y) (m : ι → O) :
    polyAction J (u x) (rowValue J gen (coordRows J ι m)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix
        (Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1) m x) := by
  rw [rowValue_apply, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coordRows_apply, smul_one_mul, AlgHom.map_smul_of_tower, Pi.smul_apply, map_smul,
    map_sub, map_one, polyAction_single, one_smul]

end TiedRows

section TiedRelations

variable {O L Y G J σ : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- If `𝒥` holds `p` times the traces of all `u · g` (part of `IsTraceIdeal`), then `p` lies in the
left ideal spanned by the elements with traces in `𝒥`. -/
lemma smul_one_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    p • (1 : (MvPolynomial J O)[G]) ∈ traceLeftIdeal u 𝒥 := by
  refine mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
  have h_act (x : Y) :
      polyAction J (u x) (p • 1) * polyAction J (u x) (MonoidAlgebra.single g 1) =
        (Algebra.ofId O (MvPolynomial J O)).mapMatrix (p • u x g) := by
    rw [AlgHom.map_smul_of_tower, map_one, smul_one_mul, polyAction_single, one_smul, map_smul]
  simpa only [h_act, ← C_algebraMap_trace, trace_smul] using h𝒥.smul_trace_mem g

/-- If `𝒥` holds the traces of the ties against all `g` (part of `IsTraceIdeal`), then the tie
`τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` of index `k = (j, b)` lies in the left ideal spanned by
the elements with traces in `𝒥`. -/
lemma tie_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    (k : J × Bool) :
    MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
      (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) ∈ traceLeftIdeal u 𝒥 := by
  refine mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
  have h_τ (x : Y) : polyAction J (u x) (MonoidAlgebra.single (τ k) 1 - 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (u x (τ k) - 1) := by
    rw [map_sub, map_sub, map_one, map_one, polyAction_single, one_smul]
  have h_φ (x : Y) :
      polyAction J (u x) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (u x (φ k)) ((X - 1) * ε k.1)) := by
    rw [← polyAction_aeval, mul_comm (X - 1 : O[X])]
    simp
  have h_act (x : Y) : polyAction J (u x) (MonoidAlgebra.single (τ k) 1 - 1 -
      (MvPolynomial.X k.1 : MvPolynomial J O) •
        (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
          (MonoidAlgebra.single (φ k) 1 - 1))) * polyAction J (u x) (MonoidAlgebra.single g 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix ((u x (τ k) - 1) * u x g) -
        (MvPolynomial.X k.1 : MvPolynomial J O) • (Algebra.ofId O (MvPolynomial J O)).mapMatrix
          (aeval (u x (φ k)) ((X - 1) * ε k.1) * u x g) := by
    rw [map_sub, map_smul, h_τ, h_φ, polyAction_single, one_smul, sub_mul, smul_mul_assoc,
      ← map_mul, ← map_mul]
  have h_X : algebraMap (MvPolynomial J O) (MvPolynomial J L) (MvPolynomial.X k.1) =
      MvPolynomial.X k.1 := by simp
  simp only [h_act]
  simpa only [trace_sub, trace_smul, map_sub, smul_eq_mul, map_mul, h_X,
    C_algebraMap_trace] using h𝒥.trace_relation_mem g k

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`. If the `S`-module `𝒥`
of families `Y → L[X j]` contains the traces under the `u x` of the `p g` and of the ties times `g`,
for `g : G`, then the tie ideal lies in the sum of `I ρ₀` and the left ideal spanned by the `r` with
the traces of all `r g` in `𝒥` (`traceLeftIdeal`). -/
lemma tieIdeal_le (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    tieIdeal u p τ φ ε ρ₀ ≤ traceLeftIdeal u 𝒥 ⊔
      (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] ρ₀) := by
  rw [tieIdeal]
  refine sup_le_sup_right (sup_le (sup_le ?_ ?_) ?_) _
  -- The three inclusions: what every `u x` kills, `p` times `I`, and the ties.
  · refine fun r hr ↦ mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
    have h_zero (x : Y) : polyAction J (u x) r = 0 :=
      RingHom.mem_ker.1 ((Submodule.mem_iInf _).1 hr x)
    simp [h_zero, ← Pi.zero_def]
  · rintro _ ⟨r, -, rfl⟩
    exact Ideal.mul_mem_left _ r (smul_one_mem_traceLeftIdeal u 𝒥 h𝒥)
  · exact span_le.2 (Set.range_subset_iff.2 (tie_mem_traceLeftIdeal u 𝒥 h𝒥))

end TiedRelations

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMethod
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

This file proves Amitsur's formula for block matrices and derives Ribet's method from the
Cayley–Hamilton theorem. Here `u x` (`x : Y`) is a family of matrix representations of `G`. The
coefficients of their characteristic polynomials, as functions of `x`, lie in an algebra `S` of
functions `Y → L`. 'In the image of `R`' is written `∈ (algebraMap R L).range`. The file ends with
Ribet's element for a square matrix of tied rows, a matrix whose rows give relations modulo a left
ideal whose traces are controlled.

## Main definitions and results

* `New.Selmer.exists_ribet_polynomial`: Ribet's method. Let `ρ` represent an `R`-algebra `Λ` with
  characteristic polynomials over `R`, let `𝔞` be a two-sided ideal containing its kernel, and let
  `I` be the left ideal spanned by a vector `y`. If `B y` has entries in `𝔞 + I ρ₀`, then some
  polynomial `P` has constant term `det B`, read through `ρ`, and `I P(ρ₀) ⊆ 𝔞`.
* `New.amitsur_charpoly_comp_coeff_mem_range`: Amitsur's formula for block matrices. If all
  characteristic polynomials of the `ρ w` have their coefficients in the image of `R`, the same
  holds for every square matrix `P` over `Λ`, read as the block matrix with blocks `ρ (P i j)`.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows, for
  representations `u x` (`x : Y`) of `O[G]` and an algebra `S` of functions `Y → L` that contains
  the constants from `O` and, as functions of `x`, the coefficients of the characteristic
  polynomials of the group elements.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

/-- Amitsur's formula for block matrices. Let `ρ` be an `R`-algebra map from `Λ` to square matrices
over `L` such that all characteristic polynomials of the `ρ w` have their coefficients in the image
of `R`. The same then holds for every square matrix `P` over `Λ`, read as the block matrix with
blocks `ρ (P i j)`.

Known result: the integrality consequence of Amitsur's formula for the characteristic polynomial of
a sum of matrices. -/
lemma amitsur_charpoly_comp_coeff_mem_range (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range) (P : Matrix N N Λ)
    (k : ℕ) :
    (Matrix.comp N N σ σ L (P.map ρ)).charpoly.coeff k ∈ (algebraMap R L).range := by
  -- The matrices with a single nonzero row span. Under `φ`, the one with row `q` of `Q` is (block
  -- column `q` of `1`) times (block row `q` of `Q`); the product in the other order is `ρ (Q q q)`.
  let φ : Matrix N N Λ →ₐ[R] Matrix (N × σ) (N × σ) L :=
    (blockFlattenAlgEquiv N).toAlgHom.comp ρ.mapMatrix
  suffices h_row : ∀ (Q : Matrix N N Λ) (q : N) (m : ℕ),
      (φ (∑ j, single q j (Q q j))).charpoly.coeff m ∈ (algebraMap R L).range by
    refine amitsur_charpoly_mem_of_span φ (top_unique fun Q _ ↦ ?_) P k
    rw [matrix_eq_sum_single Q]
    exact sum_mem fun q _ ↦ subset_span (h_row Q q)
  intro Q q m
  have hφ (M : Matrix N N Λ) (i j : N) (a b : σ) : φ M (i, a) (j, b) = ρ (M i j) a b := rfl
  let col : Matrix (N × σ) σ L := (1 : Matrix (N × σ) (N × σ) L).submatrix id fun x ↦ (q, x)
  let row : Matrix σ (N × σ) L := (φ Q).submatrix (fun x ↦ (q, x)) id
  have h_factor : φ (∑ j, single q j (Q q j)) = col * row := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [hφ]
    obtain rfl | hi := eq_or_ne q i
    · simp [col, row, hφ, one_apply, Matrix.sum_apply, Matrix.single, Matrix.mul_apply]
    · simp [col, hi, hi.symm, one_apply, Matrix.sum_apply, Matrix.mul_apply]
  have h_swap : row * col = ρ (Q q q) := by
    ext a b
    simp [col, row, hφ, one_apply, Matrix.mul_apply]
  -- The two characteristic polynomials agree up to powers of `X`.
  have h_charpoly : X ^ Fintype.card σ * (col * row).charpoly =
      X ^ Fintype.card (N × σ) * (ρ (Q q q)).charpoly := by
    rw [charpoly_mul_comm', h_swap]
  rw [h_factor, ← coeff_X_pow_mul _ (Fintype.card σ), h_charpoly, coeff_X_pow_mul']
  split_ifs
  exacts [hρ _ _, zero_mem _]

/-- Cramer's rule over `Λ[X]`, from the Cayley–Hamilton theorem, read through `ρ` coefficient by
coefficient. Let `ρ` be an `R`-algebra map from `Λ` to square matrices over `L` whose characteristic
polynomials all have their coefficients in the image of `R`. For a square matrix `B` over `Λ[X]`
there are a polynomial `P` over `R` and a matrix `B'` such that `P(0)` is the determinant of the
block matrix with blocks `ρ (B i j (0))`, and `B' B` is the scalar matrix `P` once `ρ` is applied to
the coefficients of the entries. -/
lemma Selmer.exists_adjugate_polynomial (ρ : Λ →ₐ[R] Matrix σ σ L)
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range)
    (B : Matrix N N Λ[X]) :
    ∃ (P : R[X]) (B' : Matrix N N Λ[X]),
      algebraMap R L (P.eval 0) = (comp N N σ σ L (B.map fun p : Λ[X] ↦ ρ (p.coeff 0))).det ∧
      ∀ (i j : N) (m : ℕ), ρ (((B' * B) i j).coeff m) =
        ρ (((diagonal fun _ : N ↦ P.map (algebraMap R Λ)) i j).coeff m) := by
  -- Extend `ρ` to `ρX` on `Λ[X]`, coefficient by coefficient. As `Λ` spans `Λ[X]` over `R[X]`,
  -- Amitsur's formula puts the characteristic polynomials of `ρX` over `R[X]`.
  let _ : Algebra R[X] Λ[X] := Polynomial.algebra R Λ
  let _ : Algebra R[X] L[X] := Polynomial.algebra R L
  let ρX : Λ[X] →ₐ[R[X]] Matrix σ σ L[X] :=
    { matPolyEquiv.symm.toRingEquiv.toRingHom.comp (mapRingHom ρ.toRingHom) with
      commutes' p := by
        ext i j m
        simp [algebraMap_matrix_apply, apply_ite (Polynomial.coeff · m)] }
  have hρX (p : Λ[X]) (i j : σ) (m : ℕ) : (ρX p i j).coeff m = ρ (p.coeff m) i j := by simp [ρX]
  have hρX_C (w : Λ) : ρX (C w) = (ρ w).map C := by simp [ρX]
  have h_coeffX : ∀ (p : Λ[X]) (k : ℕ), (ρX p).charpoly.coeff k ∈ (algebraMap R[X] L[X]).range := by
    refine amitsur_charpoly_mem_of_span ρX (top_unique fun p _ ↦ ?_)
    rw [p.as_sum_support]
    refine sum_mem fun i _ ↦ ?_
    have h_monomial : monomial i (p.coeff i) = (X ^ i : R[X]) • C (p.coeff i) := by
      simp [Algebra.smul_def, ← C_mul_X_pow_eq_monomial, X_pow_mul]
    rw [h_monomial]
    refine smul_mem _ _ (subset_span fun k ↦ ?_)
    obtain ⟨c, hc⟩ : ∃ c : R, algebraMap R L c = (ρ (p.coeff i)).charpoly.coeff k :=
      h_coeff (p.coeff i) k
    refine ⟨C c, ?_⟩
    rw [hρX_C, charpoly_map, Polynomial.coeff_map, ← hc]
    simp
  -- Cayley–Hamilton for the block matrix `φX B` gives `B'` and the determinant `P`.
  let φX : Matrix N N Λ[X] →ₐ[R[X]] Matrix (N × σ) (N × σ) L[X] :=
    (blockFlattenAlgEquiv N).toAlgHom.comp ρX.mapMatrix
  obtain ⟨B', P, hP, hB', -⟩ : ∃ (B' : Matrix N N Λ[X]) (P : R[X]),
      (φX B).det = algebraMap R[X] L[X] P ∧ φX B' * φX B = P • 1 ∧ φX B * φX B' = P • 1 :=
    exists_adjugate_of_charpoly_mem φX (amitsur_charpoly_comp_coeff_mem_range ρX h_coeffX) B
  have h_mul : φX (B' * B) = φX (P • 1) := by rw [map_mul, hB', map_smul, map_one]
  have hφX (M : Matrix N N Λ[X]) (i j : N) (a b : σ) : φX M (i, a) (j, b) = ρX (M i j) a b := rfl
  have h_entry (i j : N) : ρX ((B' * B) i j) = ρX ((P • (1 : Matrix N N Λ[X])) i j) :=
    Matrix.ext fun a b ↦ by rw [← hφX, ← hφX, h_mul]
  have h_one : P • (1 : Matrix N N Λ[X]) = diagonal fun _ ↦ P.map (algebraMap R Λ) := by
    ext i j
    by_cases h_ij : i = j
    · simp [h_ij, Algebra.smul_def]
    · simp [h_ij, one_apply]
  refine ⟨P, B', ?_, fun i j m ↦ ?_⟩
  · -- The constant terms: `P(0)` and the determinant of `φX B` at `X = 0`.
    have h_map : (φX B).map constantCoeff = comp N N σ σ L (B.map fun p ↦ ρ (p.coeff 0)) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [φX, hρX]
    calc algebraMap R L (P.eval 0) = constantCoeff (algebraMap R[X] L[X] P) := by
          simp [← coeff_zero_eq_eval_zero]
      _ = constantCoeff (φX B).det := by rw [hP]
      _ = (comp N N σ σ L (B.map fun p ↦ ρ (p.coeff 0))).det := by
          rw [RingHom.map_det, RingHom.mapMatrix_apply, h_map]
  · ext a b
    rw [← hρX, ← hρX, h_entry, h_one]

/-- Let `Λ[X]` act on `Q` through a ring homomorphism `π : Λ → Q`, with `Λ` acting by left
multiplication and `X` by right multiplication with `π ρ₀`. Suppose that `B - X B₁` kills the image
of the vector `y`, that is, `B y` and `(B₁ y) ρ₀` have the same image, and that `B' (B - X B₁)` is
the scalar matrix `P`, with `P` a polynomial over `R`, once `π` is applied to the coefficients of
the entries. Then `π (y i P(ρ₀)) = 0`. -/
lemma Selmer.mul_aeval_eq_zero_of_adjugate {Q : Type*} [Ring Q] (π : Λ →+* Q) (y : N → Λ)
    (ρ₀ : Λ) (B B₁ : Matrix N N Λ) (h_kill : ∀ i : N, π ((B *ᵥ y) i) = π ((B₁ *ᵥ y) i * ρ₀))
    (P : R[X]) (B' : Matrix N N Λ[X])
    (h_adj : ∀ (i j : N) (m : ℕ), π (((B' * (B.map C - (X : Λ[X]) • B₁.map C)) i j).coeff m) =
      π (((diagonal fun _ : N ↦ P.map (algebraMap R Λ)) i j).coeff m))
    (i : N) :
    π (y i * aeval ρ₀ P) = 0 := by
  let left : Λ →+* AddMonoid.End Q := (Module.toAddMonoidEnd Q Q).comp π
  let right : AddMonoid.End Q := AddMonoid.End.mulRight (π ρ₀)
  have h_comm (r : Λ) : Commute (left r) right :=
    AddMonoidHom.ext fun q ↦ (mul_assoc (π r) q (π ρ₀)).symm
  let ev : Λ[X] →+* AddMonoid.End Q := eval₂RingHom' left right h_comm
  let _ : Module Λ[X] Q := .compHom Q ev
  have h_smul (c : Λ[X]) (q : Q) : c • q = eval₂ left right c q := rfl
  have hC (r : Λ) (q : Q) : (C r : Λ[X]) • q = π r * q := by
    rw [h_smul, eval₂_C]
    rfl
  have hX (q : Q) : (X : Λ[X]) • q = q * π ρ₀ := by
    rw [h_smul, eval₂_X]
    rfl
  -- The action sees the coefficients only through `π`.
  have h_act (c c' : Λ[X]) (h : ∀ m : ℕ, π (c.coeff m) = π (c'.coeff m)) (q : Q) :
      c • q = c' • q := by
    have h_zero : eval₂ left right (c - c') = 0 := by
      rw [eval₂_eq_sum, Polynomial.sum_def]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [left, h m]
    rw [← sub_eq_zero, ← sub_smul, h_smul, h_zero]
    rfl
  have h_poly (p : R[X]) (r : Λ) : p.map (algebraMap R Λ) • π r = π (r * aeval ρ₀ p) := by
    induction p using Polynomial.induction_on with
    | C a => rw [map_C, hC, aeval_C, ← map_mul, Algebra.commutes]
    | add p q hp hq => simp only [Polynomial.map_add, add_smul, hp, hq, map_add, mul_add]
    | monomial j a ih =>
      calc (C a * X ^ (j + 1)).map (algebraMap R Λ) • π r
        _ = (X : Λ[X]) • (C a * X ^ j).map (algebraMap R Λ) • π r := by
          rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_X, ← X_mul, mul_smul]
        _ = π (r * aeval ρ₀ (C a * X ^ j) * ρ₀) := by rw [ih, hX, ← map_mul]
        _ = π (r * aeval ρ₀ (C a * X ^ (j + 1))) := by simp [pow_succ, mul_assoc]
  have h_row (l : N) : ∑ j, (B.map C - (X : Λ[X]) • B₁.map C) l j • π (y j) = 0 := by
    calc _ = ∑ j, (π (B l j * y j) - π (B₁ l j * y j * ρ₀)) := by
          simp [sub_smul, mul_smul, hC, hX, mul_assoc]
      _ = π ((B *ᵥ y) l) - π ((B₁ *ᵥ y) l * ρ₀) := by
          simp [mulVec, dotProduct, Finset.sum_mul]
      _ = 0 := sub_eq_zero.2 (h_kill l)
  calc π (y i * aeval ρ₀ P) = ∑ j, (diagonal fun _ ↦ P.map (algebraMap R Λ)) i j • π (y j) := by
        simp [diagonal_apply, h_poly]
    _ = ∑ j, (B' * (B.map C - (X : Λ[X]) • B₁.map C)) i j • π (y j) :=
        Finset.sum_congr rfl fun j _ ↦ (h_act _ _ (h_adj i j) _).symm
    _ = 0 := by
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, h_row, smul_zero, Finset.sum_const_zero]

/-- Ribet's method. Let `ρ` represent the `R`-algebra `Λ` by matrices over `L` such that the
characteristic polynomials of a spanning set have coefficients in the image of `R`, and let `𝔞` be
a two-sided ideal of `Λ` that contains the kernel of `ρ`. Let `I` be the left ideal spanned by `y`,
and `B` a square matrix over `Λ` such that the entries of `B y` lie in `𝔞 + I ρ₀`. Then some
polynomial `P` over `R` has constant term `det B`, read through `ρ` as a block matrix, and
`I P(ρ₀) ⊆ 𝔞`. Moreover the traces of the `ρ (ρ₁ P(ρ₀))` lie in the image of `R`, and for `δ : R`
such that some `z ∈ I` has `ρ z = δ` (the scalar matrix), `δ` times such a trace is the trace of
`ρ a` for some `a ∈ 𝔞`. -/
lemma Selmer.exists_ribet_polynomial [Nonempty σ] (ρ : Λ →ₐ[R] Matrix σ σ L)
    (hρ_span : span R {w : Λ | ∀ k : ℕ, (ρ w).charpoly.coeff k ∈ (algebraMap R L).range} = ⊤)
    (𝔞 : TwoSidedIdeal Λ) (hρ_ker : ∀ w : Λ, ρ w = 0 → w ∈ 𝔞) (y : N → Λ) (ρ₀ : Λ)
    (B : Matrix N N Λ)
    (hB : ∀ i : N, ∃ a ∈ 𝔞, ∃ z ∈ span Λ (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ P : R[X],
      algebraMap R L (P.eval 0) = (comp N N σ σ L (B.map ρ)).det ∧
      (∀ z ∈ span Λ (Set.range y), z * aeval ρ₀ P ∈ 𝔞) ∧
      (∀ ρ₁ : Λ, (ρ (ρ₁ * aeval ρ₀ P)).trace ∈ (algebraMap R L).range) ∧
      ∀ (ρ₁ : Λ) (δ : R), (∃ z ∈ span Λ (Set.range y), ρ z = algebraMap R (Matrix σ σ L) δ) →
        ∃ a ∈ 𝔞, algebraMap R L δ * (ρ (ρ₁ * aeval ρ₀ P)).trace = (ρ a).trace := by
  -- Write `B y = B₁ y ρ₀` modulo `𝔞`. Then `B_X = B - X B₁` kills `y` in `Λ / 𝔞`, where `X` acts as
  -- right multiplication with `ρ₀`. As `B' B_X = P` after applying `ρ`, `P` kills `y` too.
  have h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap R L).range :=
    amitsur_charpoly_mem_of_span ρ hρ_span
  have h_rows : ∀ i : N, ∃ a ∈ 𝔞, ∃ c : N → Λ, (B *ᵥ y) i = a + (c ⬝ᵥ y) * ρ₀ := by
    intro i
    obtain ⟨a, ha, z, hz, h_split⟩ := hB i
    obtain ⟨c, rfl⟩ : ∃ c : N → Λ, ∑ j, c j • y j = z := (mem_span_range_iff_exists_fun Λ).1 hz
    exact ⟨a, ha, c, h_split⟩
  choose a ha B₁ h_split using h_rows
  let B_X : Matrix N N Λ[X] := B.map C - (X : Λ[X]) • (of B₁).map C
  obtain ⟨P, B', hP, hB'⟩ : ∃ (P : R[X]) (B' : Matrix N N Λ[X]),
      algebraMap R L (P.eval 0) = (comp N N σ σ L (B_X.map fun p ↦ ρ (p.coeff 0))).det ∧
      ∀ (i j : N) (m : ℕ), ρ (((B' * B_X) i j).coeff m) =
        ρ (((diagonal fun _ ↦ P.map (algebraMap R Λ)) i j).coeff m) :=
    Selmer.exists_adjugate_polynomial ρ h_coeff B_X
  let π : Λ →+* 𝔞.ringCon.Quotient := 𝔞.ringCon.mk'
  have hπ (w w' : Λ) : π w = π w' ↔ w - w' ∈ 𝔞 := (RingCon.eq _).trans (𝔞.rel_iff w w')
  have hπρ (w w' : Λ) (h : ρ w = ρ w') : π w = π w' :=
    (hπ w w').2 (hρ_ker _ (by rw [map_sub, h, sub_self]))
  have h_kill (i : N) : π ((B *ᵥ y) i) = π ((of B₁ *ᵥ y) i * ρ₀) := by
    have h_row : (of B₁ *ᵥ y) i = B₁ i ⬝ᵥ y := rfl
    rw [hπ, h_split, h_row, add_sub_cancel_right]
    exact ha i
  have hy (i : N) : y i * aeval ρ₀ P ∈ 𝔞 := by
    rw [← sub_zero (y i * aeval ρ₀ P), ← hπ, map_zero]
    exact Selmer.mul_aeval_eq_zero_of_adjugate π y ρ₀ B (of B₁) h_kill P B'
      (fun i j m ↦ hπρ _ _ (hB' i j m)) i
  have h_mem (w : Λ) (hw : w ∈ span Λ (Set.range y)) : w * aeval ρ₀ P ∈ 𝔞 := by
    obtain ⟨c, rfl⟩ : ∃ c : N → Λ, ∑ j, c j • y j = w := (mem_span_range_iff_exists_fun Λ).1 hw
    rw [Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [smul_eq_mul, mul_assoc]
    exact 𝔞.mul_mem_left _ _ (hy i)
  refine ⟨P, ?_, h_mem, fun ρ₁ ↦ ?_, fun ρ₁ δ ⟨z₀, hz₀, hz₀_eq⟩ ↦ ?_⟩
  · have h_const : (B_X.map fun p ↦ ρ (p.coeff 0)) = B.map ρ := by
      ext i j : 2
      simp [B_X]
    rw [hP, h_const]
  · rw [trace_eq_neg_charpoly_coeff]
    exact neg_mem (h_coeff _ _)
  · -- With `ρ z₀ = δ` and `z₀ ∈ I`, the element `ρ₁ (z₀ P(ρ₀))` of `𝔞` has trace `δ tr (ρ₁ P(ρ₀))`.
    refine ⟨ρ₁ * (z₀ * aeval ρ₀ P), 𝔞.mul_mem_left _ _ (h_mem _ hz₀), ?_⟩
    have h_prod : ρ (ρ₁ * (z₀ * aeval ρ₀ P)) = δ • ρ (ρ₁ * aeval ρ₀ P) := by
      rw [map_mul ρ ρ₁, map_mul ρ z₀, hz₀_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, mul_smul_comm, ← map_mul ρ ρ₁ (aeval ρ₀ P)]
    rw [h_prod, trace_smul, Algebra.smul_def]

/-- Let `u x` (`x : Y`) be representations of `O[G]` such that the coefficients of the
characteristic polynomials of the group elements, as functions `Y → L` of `x`, lie in the subalgebra
`S`, and let `κ : O → S` send an element of `O` to the constant function. Then the family lifts to
an `S`-algebra map `ρ` from `S[G]` to matrices over `Y → L` which (a) is `u x` at the point `x` on
elements coming from `O[G]`, and (b) has all its characteristic polynomials with coefficients in
`S` (Amitsur's formula passes from the group elements to their span). -/
lemma exists_family_algHom_charpoly_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O)
    (κ : O →+* S) (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S) :
    ∃ ρ : S[G] →ₐ[S] Matrix σ σ (Y → L),
      -- (a)
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧
      -- (b)
      ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range := by
  let uL (x : Y) : G →* Matrix σ σ L :=
    (lift O (Matrix σ σ L) G).symm ((ofId O L).mapMatrix.comp (u x))
  let ρ : S[G] →ₐ[S] Matrix σ σ (Y → L) :=
    lift S (Matrix σ σ (Y → L)) G (piRingEquiv.symm.toMonoidHom.comp (.pi uL))
  have hρ (x : Y) (g : G) (i j : σ) :
      ρ (.single g 1) i j x = algebraMap O L (u x (.single g 1) i j) := by
    simp [ρ, uL]
  have hκ_apply (c : O) (x : Y) : (κ c : Y → L) x = algebraMap O L c :=
    congrFun (RingHom.congr_fun hκ c) x
  refine ⟨ρ, fun x r i j ↦ ?_, amitsur_charpoly_mem_of_span ρ ?_⟩
  · induction r using induction_on with
    | of g => simpa using hρ x g i j
    | add r r' hr hr' => simp [hr, hr']
    | smul c r hr =>
      have h_smul : mapRingHom G κ (c • r) = κ c • mapRingHom G κ r := by
        ext g
        simp
      simp [h_smul, S.smul_def, hκ_apply, hr]
  · -- The group elements span `S[G]`.
    refine eq_top_mono (span_mono ?_) (basis G S).span_eq
    rintro _ ⟨g, rfl⟩ k
    refine ⟨⟨_, h_coeff g k⟩, funext fun x ↦ ?_⟩
    have h_eval : (u x (.single g 1)).map (algebraMap O L) =
        (ρ (.single g 1)).map (Pi.evalRingHom (fun _ ↦ L) x) := by
      ext i j
      exact (hρ x g i j).symm
    change ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k =
      (ρ (.single g 1)).charpoly.coeff k x
    rw [h_eval, charpoly_map, Polynomial.coeff_map, Pi.evalRingHom_apply]

/-- Suppose that every matrix `χ c` is, after reindexing along `blockEquiv`, the block `ψ c` plus
the diagonal matrix of the `η e c`. Then the determinant of a matrix `M` over `A`, read through `χ`
as a block matrix, is the product of its determinants through `ψ` and through the `η e`. -/
lemma Selmer.det_comp_map_eq_mul_prod {R A ι r : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {t : ℕ} (blockEquiv : r ⊕ Fin t ≃ σ) {χ : A → Matrix σ σ R}
    {ψ : A → Matrix r r R} {η : Fin t → A → R}
    (hχ : ∀ c : A, χ c = reindex blockEquiv blockEquiv
      (fromBlocks (ψ c) 0 0 (diagonal fun e : Fin t ↦ η e c)))
    (M : Matrix ι ι A) :
    (Matrix.comp ι ι σ σ R (M.map χ)).det =
      (Matrix.comp ι ι r r R (M.map ψ)).det * ∏ e : Fin t, (M.map (η e)).det := by
  let blockEquiv' : ι × r ⊕ ι × Fin t ≃ ι × σ :=
    (Equiv.prodSumDistrib ι r (Fin t)).symm.trans (.prodCongr (.refl ι) blockEquiv)
  have h_blocks : (Matrix.comp ι ι σ σ R (M.map χ)).submatrix blockEquiv' blockEquiv' =
      fromBlocks (Matrix.comp ι ι r r R (M.map ψ)) 0 0 (blockDiagonal fun e ↦ M.map (η e)) := by
    ext1 (a | a) (b | b) <;> simp [blockEquiv', hχ, blockDiagonal, diagonal]
  rw [← det_submatrix_equiv_self blockEquiv', h_blocks, det_fromBlocks_zero₂₁, det_blockDiagonal]

/-- An element `w` lies in `traceIdeal ρ 𝒥` if and only if the traces of all `ρ (w s)` lie in
`𝒥`. -/
lemma Selmer.mem_traceIdeal {ρ : Λ →ₐ[R] Matrix σ σ L} {𝒥 : Submodule R L} {w : Λ} :
    w ∈ Selmer.traceIdeal ρ 𝒥 ↔ ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥 := by
  rw [Selmer.traceIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `ρ` be a representation of `S[G]` over
`Y → L` that is `u x` at the point `x` on elements coming from `O[G]` along `κ`. If `r` lies in the
left ideal spanned by the `w` such that the trace of `u x (w g)`, as a function of `x`, lies in `𝒥`
for every group element `g`, then the trace of `ρ (b r)` lies in `𝒥` for every `b : S[G]`. -/
lemma Selmer.trace_mul_mem_of_mem_span (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
    (𝒥 : Submodule S (Y → L)) {r : O[G]}
    (hr : r ∈ span O[G] {w : O[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥})
    (b : S[G]) :
    (ρ (b * mapRingHom G κ r)).trace ∈ 𝒥 := by
  induction hr using span_induction generalizing b with
  | mem r hr =>
    induction b using induction_on with
    | of g =>
      have h_trace : (ρ (MonoidAlgebra.of S G g * mapRingHom G κ r)).trace =
          fun x : Y ↦ algebraMap O L (u x r * u x (.single g 1)).trace := by
        ext x
        rw [trace_mul_comm (u x r)]
        simp [← hρ, Matrix.trace, Matrix.mul_apply]
      rw [h_trace]
      exact hr g
    | add b b' hb hb' => simpa [add_mul] using add_mem hb hb'
    | smul c b hb => simpa using 𝒥.smul_mem c hb
  | zero => simp
  | add r r' _ _ hr hr' => simpa [mul_add] using add_mem (hr b) (hr' b)
  | smul s r _ hr => simpa [mul_assoc] using hr (b * mapRingHom G κ s)

/-- Where `ρ₁ ρ₀` acts as `0`, `ρ₁ P(ρ₀)` acts as `P(0) ρ₁`: at a point `x` where every entry of
`ρ (ρ₁ ρ₀)` vanishes, the trace of `ρ (ρ₁ P(ρ₀))` is `P(0)` times the trace of `ρ ρ₁`. -/
lemma Selmer.trace_mul_aeval_apply (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L)) (ρ₀ ρ₁ : S[G]) (P : S[X])
    (x : Y) (h_zero : ∀ i j : σ, ρ (ρ₁ * ρ₀) i j x = 0) :
    (ρ (ρ₁ * aeval ρ₀ P)).trace x = (P.coeff 0 : Y → L) x * (ρ ρ₁).trace x := by
  have h_split : ρ₁ * aeval ρ₀ P = ρ₁ * ρ₀ * aeval ρ₀ P.divX + P.coeff 0 • ρ₁ := by
    conv_lhs => rw [← P.X_mul_divX_add]
    rw [aeval_add, aeval_mul, aeval_X, aeval_C, mul_add, mul_assoc, Algebra.smul_def,
      Algebra.commutes]
  have h_vanish : (ρ (ρ₁ * ρ₀) * ρ (aeval ρ₀ P.divX)).trace x = 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, h_zero,
      zero_mul, sum_const_zero]
  rw [h_split, map_add, map_mul ρ (ρ₁ * ρ₀), map_smul, trace_add, trace_smul, Pi.add_apply,
    h_vanish, zero_add, S.smul_def, smul_eq_mul, Pi.mul_apply]

/-- Cayley–Hamilton for a family. Map `O[G]` to `S[G]` along `κ : O → S`. Let `ρ` be a
representation of `S[G]` over `Y → L` that is `u x` on `O[G]` at each point `x` and has its
characteristic polynomials over `S`. Then for `w : O[G]` the function `x ↦ det (u x w)` is an
element `D` of `S`, and `ρ` sends some left multiple of `w` to the scalar matrix `D`. -/
lemma Selmer.exists_mul_eq_algebraMap_det (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (ρ : S[G] →ₐ[S] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
    (h_charpoly : ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range)
    (w : O[G]) :
    ∃ D : S, ((D : Y → L) = fun x : Y ↦ algebraMap O L (u x w).det) ∧
      ∃ v : S[G], ρ (v * mapRingHom G κ w) = algebraMap S (Matrix σ σ (Y → L)) D := by
  obtain ⟨v, D, hD, hv, -⟩ : ∃ (v : S[G]) (D : S),
      (ρ (mapRingHom G κ w)).det = algebraMap S (Y → L) D ∧
      ρ v * ρ (mapRingHom G κ w) = D • 1 ∧ ρ (mapRingHom G κ w) * ρ v = D • 1 :=
    exists_adjugate_of_charpoly_mem ρ h_charpoly (mapRingHom G κ w)
  refine ⟨D, funext fun x ↦ ?_, v, ?_⟩
  · simpa [hρ, det_apply'] using (congrFun hD x).symm
  · rw [map_mul, hv, Algebra.algebraMap_eq_smul_one]

/-- A ring homomorphism `f` sends the left ideal spanned by the `y i` into the left ideal spanned by
the `f (y i)`. -/
lemma Selmer.map_mem_span_range {A B ι : Type*} [Ring A] [Ring B] [Fintype ι] (f : A →+* B)
    (y : ι → A) {w : A} (hw : w ∈ span A (Set.range y)) :
    f w ∈ span B (Set.range (f ∘ y)) := by
  obtain ⟨c, rfl⟩ : ∃ c : ι → A, ∑ i : ι, c i • y i = w := (mem_span_range_iff_exists_fun A).1 hw
  rw [map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [smul_eq_mul, map_mul]
  exact smul_mem _ (f (c i)) (subset_span ⟨i, rfl⟩)

/-- Let `χ` be, after reindexing by `blockEquiv`, the block sum of `ψ` and the characters `η e`. If
`ρ₁` vanishes under `ψ` and under every character but `η 0`, and `ρ₀` vanishes under `η 0`, then
`χ (ρ₁ ρ₀) = 0`. -/
lemma Selmer.map_mul_eq_zero_of_blocks {A r : Type*} [Ring A] [Algebra O A] [Fintype r]
    [DecidableEq r] {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (χ : A →ₐ[O] Matrix σ σ O)
    (ψ : A →ₐ[O] Matrix r r O) (η : Fin t → A →ₐ[O] O)
    (hχ : ∀ w : A, χ w = reindex blockEquiv blockEquiv
      (fromBlocks (ψ w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    {ρ₀ ρ₁ : A} {μ₀ : O} (hψ₁ : ψ ρ₁ = 0) (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    χ (ρ₁ * ρ₀) = 0 := by
  have h_η (e : Fin t) : η e (ρ₁ * ρ₀) = 0 := by
    rw [map_mul, hη₁]
    split_ifs with he
    · rw [he, hη₀, mul_zero]
    · rw [zero_mul]
  have h_ψ : ψ (ρ₁ * ρ₀) = 0 := by rw [map_mul, hψ₁, zero_mul]
  simp only [hχ, h_ψ, h_η, diagonal_zero, fromBlocks_zero, reindex_apply, submatrix_zero,
    Pi.zero_apply]

/-- Ribet's element for a matrix of tied rows. Let `u x` (`x : Y`) be representations of `O[G]`, and
let `S` be an algebra of functions `Y → L` that contains the constants from `O` and, as functions of
`x`, the coefficients of the characteristic polynomials of the group elements. Let `𝒥` be an
`S`-module of functions `Y → L`, `I` the left ideal spanned by `y`, and `𝔞` the left ideal spanned
by the elements whose traces against every group element lie in `𝒥`. Let `B` be a square matrix,
indexed like `y` by the finite type `N`, of tied rows: the entries of `B y` lie in `𝔞 + I ρ₀`.
Suppose that for `x ∈ 𝓧`, `u x` is, after reindexing along `blockEquiv`, the block `ψ x` plus the
characters `η e`, that `ρ₁` is `μ₀` on `η 0` and zero on the other summands, and that `ρ₀` is zero
on `η 0`. Then one `f : S` multiplies `det (u x w)` into `𝒥` for every `w ∈ I`, and its value at
`x ∈ 𝓧` is `μ₀ det (ψ x B) ∏ det (η e B)`. -/
lemma Selmer.exists_ribet_element_of_tied_rows {r : Type*} [Fintype r] [DecidableEq r] {t : ℕ}
    [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : S,
      (∀ w ∈ span O[G] (Set.range y),
        (f : Y → L) * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → L) x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) := by
  -- Lift `u` to one representation `ρ` of `S[G]` and apply Ribet's method with the two-sided ideal
  -- `𝔞` of the elements whose traces against all of `S[G]` lie in `𝒥`; take `f = tr ρ (ρ₁ P(ρ₀))`.
  have : Nonempty σ := blockEquiv.symm.nonempty
  let ι : O[G] →+* S[G] := mapRingHom G κ
  obtain ⟨ρ, hρι, h_charpoly⟩ : ∃ ρ : S[G] →ₐ[S] Matrix σ σ (Y → L),
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (ι r) i j x = algebraMap O L (u x r i j)) ∧
      ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range :=
    exists_family_algHom_charpoly_mem u κ hκ h_coeff
  let 𝔞 : TwoSidedIdeal S[G] := Selmer.traceIdeal ρ 𝒥
  have mem_𝔞 (w : S[G]) : w ∈ 𝔞 ↔ ∀ s : S[G], (ρ (w * s)).trace ∈ 𝒥 := Selmer.mem_traceIdeal
  have h_span (w : O[G]) (hw : w ∈ span O[G] (Set.range y)) :
      ι w ∈ span S[G] (Set.range (ι ∘ y)) :=
    Selmer.map_mem_span_range ι y hw
  have h_rows (i : N) : ∃ a ∈ 𝔞, ∃ z ∈ span S[G] (Set.range (ι ∘ y)),
      (B.map ι *ᵥ ι ∘ y) i = a + z * ι ρ₀ := by
    obtain ⟨a, ha, z, hz, h_eq⟩ := hB_tied i
    have h_a : ι a ∈ 𝔞 := (mem_𝔞 _).2 fun s ↦ by
      rw [map_mul, trace_mul_comm, ← map_mul]
      exact Selmer.trace_mul_mem_of_mem_span u κ ρ hρι 𝒥 ha s
    refine ⟨ι a, h_a, ι z, h_span z hz, ?_⟩
    rw [← map_mul, ← map_add, ← h_eq]
    simp [mulVec, dotProduct]
  have h_top : span S {w : S[G] | ∀ k : ℕ,
      (ρ w).charpoly.coeff k ∈ (algebraMap S (Y → L)).range} = ⊤ :=
    top_unique fun w _ ↦ subset_span (h_charpoly w)
  have h_ker (w : S[G]) (hw : ρ w = 0) : w ∈ 𝔞 := (mem_𝔞 w).2 fun s ↦ by simp [hw]
  obtain ⟨P, hP, -, h_tr, h_δ⟩ : ∃ P : S[X],
      algebraMap S (Y → L) (P.eval 0) = (comp N N σ σ (Y → L) ((B.map ι).map ρ)).det ∧
      (∀ z ∈ span S[G] (Set.range (ι ∘ y)), z * aeval (ι ρ₀) P ∈ 𝔞) ∧
      (∀ c : S[G], (ρ (c * aeval (ι ρ₀) P)).trace ∈ (algebraMap S (Y → L)).range) ∧
      ∀ (c : S[G]) (δ : S),
        (∃ z ∈ span S[G] (Set.range (ι ∘ y)), ρ z = algebraMap S (Matrix σ σ (Y → L)) δ) →
        ∃ a ∈ 𝔞, algebraMap S (Y → L) δ * (ρ (c * aeval (ι ρ₀) P)).trace = (ρ a).trace :=
    Selmer.exists_ribet_polynomial ρ h_top 𝔞 h_ker (ι ∘ y) (ι ρ₀) (B.map ι) h_rows
  obtain ⟨f, hf⟩ : ∃ f : S, (f : Y → L) = (ρ (ι ρ₁ * aeval (ι ρ₀) P)).trace := h_tr (ι ρ₁)
  refine ⟨f, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · -- `det (u x w)` is an element `D` of `S`, and the scalar matrix `D` is `ρ (v * ι w)` with
    -- `v * ι w` in the left ideal spanned by `ι ∘ y`. So `D f` is the trace of an element of `𝔞`.
    obtain ⟨D, hD, v, hv⟩ := Selmer.exists_mul_eq_algebraMap_det u κ ρ hρι h_charpoly w
    obtain ⟨b, hb, hb_eq⟩ :
        ∃ b ∈ 𝔞, (D : Y → L) * (ρ (ι ρ₁ * aeval (ι ρ₀) P)).trace = (ρ b).trace :=
      h_δ (ι ρ₁) D ⟨v * ι w, smul_mem _ v (h_span w hw), hv⟩
    rw [← hD, mul_comm, hf, hb_eq, ← mul_one b]
    exact (mem_𝔞 b).1 hb 1
  · -- At `x ∈ 𝓧`, `ρ₁ ρ₀` acts as `0`, so `f` is `P(0) tr ρ₁` there.
    have h_zero : u x (ρ₁ * ρ₀) = 0 :=
      Selmer.map_mul_eq_zero_of_blocks blockEquiv (u x) (ψ x) η (hu_block x) (hψ₁ x) hη₁ hη₀
    have h_zero_x (i k : σ) : ρ (ι ρ₁ * ι ρ₀) i k x = 0 := by
      rw [← map_mul, hρι, h_zero, Matrix.zero_apply, map_zero]
    have h_value : (f : Y → L) x = (P.coeff 0 : Y → L) x * algebraMap O L (u x ρ₁).trace := by
      rw [hf, Selmer.trace_mul_aeval_apply ρ (ι ρ₀) (ι ρ₁) P x h_zero_x]
      simp [Matrix.trace, Finset.sum_apply, hρι]
    have h_coeff0 :
        (P.coeff 0 : Y → L) x = algebraMap O L (comp N N σ σ O (B.map (u x))).det := by
      simpa [hρι, coeff_zero_eq_eval_zero, det_apply'] using congrFun hP x
    have h_μ : (u x ρ₁).trace = μ₀ := by
      simp [hu_block, hψ₁, hη₁, Matrix.trace, ← blockEquiv.sum_comp, Fintype.sum_sum_type]
    have h_det : (comp N N σ σ O (B.map (u x))).det =
        (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det :=
      Selmer.det_comp_map_eq_mul_prod blockEquiv (hu_block x) B
    rw [h_value, h_coeff0, h_μ, h_det, ← map_mul, mul_comm, mul_assoc]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetLemma
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ribet's method to first order over a discrete valuation ring

This file proves an algebraic form of Ribet's method to first order that does not involve Galois
groups. Here `u x` (`x : Y`) is a finite family of representations of a group `G` over a discrete
valuation ring `O`; at certain `x`, `u x` is the sum of a main summand (the block) and of
characters. The file glues the matrices of tied rows for the block and for the characters, so that
one element serves the determinants of all combinations `∑ ω g (u x g - 1)`, and passes from
coefficients modulo powers of `p` to coefficients in `K/O`. The result is applied to Galois
representations in `New.Selmer.ribet_columns`.

In that application the data of `New.Selmer.exists_isCommonRibetElement_addVal_le` are as follows.
The elements `τ (j, true)` and `φ (j, true)` are a tame generator and a Frobenius element at the new
place `j`, and `τ (j, false)`, `φ (j, false)` are the inverses of their conjugates. The `δ v` are
tame generators at the old places, `γ x` acts on the summand by a scalar `y x` with `y x - 1` a
unit, `a` generates the cyclotomic quotient, `p` is `ℓ ^ ν`, and `C : O` is the cost of telling the
characters apart. The `X j` are free variables; only the coefficients of the monomials that divide
`∏ X j` are read.

## Main definitions and results

* `New.Selmer.exists_isCommonRibetElement_addVal_le`: the determinants of all combinations
  `∑ ω g (u x g - 1)` have one Ribet element whose coefficient comes from `O` and has bounded
  valuation. The proof finds matrices of tied rows with bounded determinant on the block
  (`exists_tiedRows_addVal_det_le`) and on the characters (`nonempty_characterRows`), and glues them
  (`exists_traceIdeal_multiplier_eq_sum_det`).
* `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det`: the gluing, on the set where `u x` is the
  block `ρ x` plus the characters `ξ e`, with `ξ 0 = 1`.

Notions from other files:
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsCommonRibetElement` (`FittingBlock`): one `f : S` that serves as Ribet element for
  a family `β` of functions `β i : Y → L`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.tiedRows` (`RibetMatrices`): the rows whose element `∑ r i (gen i - 1)` lies in the
  tie ideal.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The gluing -/

/-- If `u x` is, after reindexing by `blockEquiv`, the block `ρ` plus the characters `ξ e`, then so
is its extension to `O[X j][G]` (`polyAction`, and `polyChar` for the characters). -/
lemma polyAction_eq_reindex {r : Type} [Fintype r] [DecidableEq r] {t : ℕ}
    (blockEquiv : r ⊕ Fin t ≃ σ) {x : Y} {ρ : G →* Matrix r r O} {ξ : Fin t → G →* O}
    (hu : ∀ g : G, u x g = reindex blockEquiv blockEquiv
      (fromBlocks (ρ g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (c : (MvPolynomial J O)[G]) :
    polyAction J (u x) c = reindex blockEquiv blockEquiv
      (fromBlocks (polyAction J ρ c) 0 0 (diagonal fun e : Fin t ↦ polyChar J (ξ e) c)) := by
  rw [← Equiv.symm_apply_eq]
  ext1 (i | i) (j | j)
  · simp [polyAction, hu, lift_apply, Finsupp.sum, Matrix.sum_apply]
  · simp [polyAction, hu, lift_apply, Finsupp.sum, Matrix.sum_apply]
  · simp [polyAction, hu, lift_apply, Finsupp.sum, Matrix.sum_apply]
  · simp [polyAction, polyChar, hu, lift_apply, diagonal, apply_ite (Algebra.ofId O _),
      Finsupp.sum, Matrix.sum_apply]

/-- If the `z g` are coordinates of the `u · g - 1` (`AreCoordinates`), then under every `u x` the
value of the row `∑ ω g z g` (`rowValue`, `coordRows`) has the determinant of
`∑ ω g (u x g - 1)`, read in `L[X j]`. -/
lemma det_polyAction_rowValue {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (ω : G →₀ O) :
    (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L) (polyAction J (u x)
      (rowValue J gen (coordRows J ι (linearCombination O z ω)))).det) =
      fun x : Y ↦
        MvPolynomial.C (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det) := by
  funext x
  have h_comb : Fintype.linearCombination O (fun i x ↦ u x (gen i) - 1)
      (linearCombination O z ω) x = linearCombination O (fun g : G ↦ u x g - 1) ω := by
    simp [hz, linearCombination, Finsupp.sum]
  rw [polyAction_rowValue_coordRows, h_comb]
  simp [det_apply']

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). A row `r` over
`O[X j][G]` is tied (`tiedRows`) if `∑ r i (gen i - 1)` lies in `tieIdeal`, the left ideal of
`O[X j][G]` spanned by the elements that every `u x` kills, by `p I`, by the ties
`τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` for `k = (j, b)`, and by `I ρ₀`; here `p : O`, the `τ k`
and `φ k` are elements of `G`, the `ε j` are polynomials over `O`, and `I` is the augmentation
ideal. Let the `S`-module `𝒥` of families `Y → L[X j]` contain the traces under the `u x` of the
`p g` and of the ties times `g`, for `g : G` (part of `IsTraceIdeal`). If the rows of `R` are tied,
the value `∑ R j i (gen i - 1)` of row `j` is `b + m ρ₀`, with `b` in the left ideal spanned by the
`r` with the traces of all `r g` in `𝒥` (`traceLeftIdeal`) and `m` in the left ideal of the
`gen i - 1`. This is the hypothesis on rows of `exists_ribet_element_of_tied_rows`. -/
lemma exists_mulVec_eq_add_mul_of_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    {ρ₀ : (MvPolynomial J O)[G]} {R : Matrix ι ι (MvPolynomial J O)[G]}
    (hR : ∀ j : ι, R j ∈ tiedRows u gen p τ φ ε ρ₀) (j : ι) :
    ∃ b ∈ traceLeftIdeal u 𝒥, ∃ m ∈ span (MvPolynomial J O)[G]
          (Set.range (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)),
        (R *ᵥ (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)) j = b + m * ρ₀ := by
  let V : (ι → (MvPolynomial J O)[G]) →ₗ[(MvPolynomial J O)[G]] (MvPolynomial J O)[G] :=
    rowValue J gen
  have V_mem (w : ι → (MvPolynomial J O)[G]) :
      V w ∈ span (MvPolynomial J O)[G]
        (Set.range (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)) := by
    simp only [V, rowValue, Fintype.linearCombination_apply]
    exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have h_gen (g : G) : ∃ m ∈ span (MvPolynomial J O)[G]
      (Set.range (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)),
      ∀ x : Y, polyAction J (u x) (.single g 1) = polyAction J (u x) m + 1 := by
    refine ⟨V (coordRows J ι (z g)), V_mem _, fun x ↦ ?_⟩
    rw [polyAction_rowValue_coordRows, hz g, polyAction_single, one_smul, map_sub, map_one,
      sub_add_cancel]
  obtain ⟨b, hb, m, hm, h_sum⟩ : ∃ b ∈ traceLeftIdeal u 𝒥,
      ∃ m ∈ augmentationIdeal (O := O) (G := G) J, b + m * ρ₀ = V (R j) := by
    obtain ⟨b, hb, _, ⟨m, hm, rfl⟩, h_sum⟩ := mem_sup.1 (tieIdeal_le u 𝒥 h𝒥 (mem_comap.1 (hR j)))
    exact ⟨b, hb, m, hm, h_sum⟩
  have h_row : (R *ᵥ (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)) j = V (R j) := by
    simp [V, rowValue, mulVec, dotProduct, Fintype.linearCombination_apply]
  have h_aug (g : G) : polyChar J (1 : G →* O) (.single g 1) = 1 := by simp [polyChar_single]
  rw [h_row, ← h_sum]
  exact exists_mem_span_add_mul_eq_add_mul 𝒥 (fun x ↦ polyAction J (u x)) (polyChar J 1) h_aug _
    h_gen ρ₀ hb (RingHom.mem_ker.1 hm)

/-- If `S` holds the variables `X j`, the map from `O[X j]` to the constant families factors through
`S`. -/
lemma exists_ringHom_comp_eq_algebraMap (hS_X : ∀ j : J, (fun _ : Y ↦ MvPolynomial.X j) ∈ S) :
    ∃ κ : MvPolynomial J O →+* S, (algebraMap S (Y → MvPolynomial J L)).comp κ =
      algebraMap (MvPolynomial J O) (Y → MvPolynomial J L) := by
  let X' : J → S := fun j ↦ ⟨fun _ ↦ MvPolynomial.X j, hS_X j⟩
  refine ⟨(MvPolynomial.aeval X').toRingHom, MvPolynomial.ringHom_ext (fun c ↦ ?_) fun j ↦ ?_⟩
  · ext
    simp
  · ext
    simp [X']

/-- The characteristic polynomial of a group element `g` acting through `polyAction J ρ`, read over
`L[X j]`, has the constant coefficients given by the characteristic polynomial of `ρ g`. -/
lemma coeff_charpoly_map_polyAction_single (ρ : G →* Matrix σ σ O) (g : G) (k : ℕ) :
    ((polyAction J ρ (.single g 1)).map
        (algebraMap (MvPolynomial J O) (MvPolynomial J L))).charpoly.coeff k =
      MvPolynomial.C (algebraMap O L ((ρ g).charpoly.coeff k)) := by
  have h_map : (polyAction J ρ (.single g 1)).map
      (algebraMap (MvPolynomial J O) (MvPolynomial J L)) =
        (ρ g).map (MvPolynomial.C.comp (algebraMap O L)) := by
    ext1
    simp [polyAction_single]
  rw [h_map, charpoly_map, Polynomial.coeff_map, RingHom.comp_apply]

/-- The gluing. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). On `𝓧`, `u x` is,
after reindexing along `blockEquiv`, the block `ρ x` plus the characters `ξ e`, with `ξ 0 = 1`.
Further let `S` be an algebra of families `Y → L[X j]`, where `L[X j]` is `MvPolynomial J L`, and
`𝒥` an `S`-module of such families; `S` contains the `X j` and the coefficients of the
characteristic polynomials of the `u x g`, and `𝒥` the traces under the `u x` of the `p g` and of
the ties (see below) times `g` (`IsTraceIdeal`). Representations act on `O[X j][G]` through
`polyAction` and characters through `polyChar`. Let `k` be `1` on the characters and `0` on the
blocks, and let `q₀` be `μ₀` on `ξ 0` and `0` on the other characters. Let `B₀` and the `M i`
(`i : κ`) be matrices of tied rows for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)`
(`tiedNormaliser`), and `wt i` weights. Then one `f : S` multiplies the determinants of all
combinations `∑ ω g (u x g - 1)` into `𝒥`, and its value at `x ∈ 𝓧` is
`∑ wt i μ₀ det (B₀ on the block) ∏ det (M i on ξ e)`. A row `r` over `O[X j][G]` is tied
(`tiedRows`) if `∑ r i (gen i - 1)` lies in `tieIdeal`, the left ideal of `O[X j][G]` spanned by the
elements that every `u x` kills, by `p I`, by the ties `τ l - 1 - X j * (ε j)(φ l) * (φ l - 1)` for
`l = (j, b)`, and by `I ρ₀`; here `p : O`, the `τ l` and `φ l` are elements of `G`, the `ε j` are
polynomials over `O`, and `I` is the augmentation ideal. -/
lemma exists_traceIdeal_multiplier_eq_sum_det_oai [Fintype J] {r : Type} [Fintype r] [DecidableEq r]
    {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) {𝓧 : Set Y} (ρ : 𝓧 → G →* Matrix r r O)
    {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu_block : ∀ (x : 𝓧) (g : G),
      u x g = reindex blockEquiv blockEquiv
        (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z)
    {γ a : G} {c₁ : O} {k q₀ : (MvPolynomial J O)[G]} (hkξ : ∀ e : Fin t, polyChar J (ξ e) k = 1)
    (hkρ : ∀ x : 𝓧, polyAction J (ρ x) k = 0) {μ₀ : MvPolynomial J O}
    (hq₀ : ∀ e : Fin t, polyChar J (ξ e) q₀ = if e = 0 then μ₀ else 0)
    (B₀ : Matrix ι ι (MvPolynomial J O)[G])
    (hB₀ : ∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁))
    {κ : Type} [Fintype κ] (wt : κ → MvPolynomial J O) (M : κ → Matrix ι ι (MvPolynomial J O)[G])
    (hM : ∀ (i : κ) (j : ι), M i j ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) :
    ∃ f : S,
      (∀ ω : G →₀ O, (f : Y → MvPolynomial J L) * (fun x : Y ↦ MvPolynomial.C
        (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → MvPolynomial J L) x =
        algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : κ, wt i * (μ₀ *
          (Matrix.comp ι ι r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det *
            ∏ e : Fin t, ((M i).map (polyChar J (ξ e))).det)) := by
  let Λ : Type := MvPolynomial J O
  let χ (x : Y) : Λ[G] →ₐ[Λ] Matrix σ σ Λ := polyAction J (u x)
  let ψ (x : 𝓧) : Λ[G] →ₐ[Λ] Matrix r r Λ := polyAction J (ρ x)
  let η (e : Fin t) : Λ[G] →ₐ[Λ] Λ := polyChar J (ξ e)
  let N : Submodule Λ[G] (ι → Λ[G]) := tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)
  let gen_sub_one : ι → Λ[G] := MonoidAlgebra.of Λ G ∘ gen - 1
  -- Ribet's element for `(1 - k) • B₀ + k • M i`, with `ρ₁ = k q₀`; `κS` lifts `Λ` to `S`.
  obtain ⟨κS, hκS⟩ : ∃ κS : Λ →+* S, (algebraMap S (Y → MvPolynomial J L)).comp κS =
      algebraMap Λ (Y → MvPolynomial J L) :=
    exists_ringHom_comp_eq_algebraMap h𝒥.X_mem
  have hχ_coeff (g : G) (n : ℕ) :
      (fun x ↦ ((χ x (.single g 1)).map (algebraMap Λ (MvPolynomial J L))).charpoly.coeff n) ∈
        S := by
    simpa only [χ, Λ, coeff_charpoly_map_polyAction_single] using h𝒥.charpoly_coeff_mem g n
  have hη₀ : η 0 (tiedNormaliser J γ a c₁) = 0 := by
    simp [η, Λ, tiedNormaliser, polyChar_single, hξ₀, AlgHom.map_smul_of_tower]
  have hψ₁ (x : 𝓧) : ψ x (k * q₀) = 0 := by simp [ψ, hkρ]
  have hη₁ (e : Fin t) : η e (k * q₀) = if e = 0 then μ₀ else 0 := by simp [η, hkξ, hq₀]
  have h_tied (i : κ) (j : ι) : ((1 - k) • B₀ + k • M i) j ∈ N :=
    add_mem (N.smul_mem _ (hB₀ j)) (N.smul_mem _ (hM i j))
  have exists_f (i : κ) : ∃ f : S,
      (∀ w ∈ span Λ[G] (Set.range gen_sub_one),
        f.1 * (fun x ↦ algebraMap Λ (MvPolynomial J L) (χ x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, f.1 x = algebraMap Λ (MvPolynomial J L) (μ₀ *
        (Matrix.comp ι ι r r Λ (((1 - k) • B₀ + k • M i).map (ψ x))).det *
        ∏ e, (((1 - k) • B₀ + k • M i).map (η e)).det) :=
    Selmer.exists_ribet_element_of_tied_rows blockEquiv χ κS hκS hχ_coeff 𝒥 gen_sub_one
      (tiedNormaliser J γ a c₁) (k * q₀) ((1 - k) • B₀ + k • M i)
      (exists_mulVec_eq_add_mul_of_mem_tiedRows u 𝒥 hz h𝒥 (h_tied i))
      ψ η (fun x ↦ polyAction_eq_reindex u blockEquiv (hu_block x)) hψ₁ hη₁ hη₀
  choose f hf_mem hf_eq using exists_f
  refine ⟨∑ i, κS (wt i) * f i, fun ω ↦ ?_, fun x ↦ ?_⟩
  · -- `det (∑ ω g (u x g - 1))` is the determinant of `w` acting through `u x`.
    let w : Λ[G] := rowValue J gen (coordRows J ι (linearCombination O z ω))
    have hw : w ∈ span Λ[G] (Set.range gen_sub_one) := by
      simp only [w, rowValue, Fintype.linearCombination_apply]
      exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)
    rw [← det_polyAction_rowValue u hz, ← smul_eq_mul, ← Subalgebra.smul_def, Finset.sum_smul]
    refine sum_mem fun i _ ↦ ?_
    rw [mul_smul, Subalgebra.smul_def (f i), smul_eq_mul]
    exact 𝒥.smul_mem _ (hf_mem i w hw)
  · -- On `𝓧`, `(1 - k) • B₀ + k • M i` is `B₀` on the block and `M i` on the characters.
    have hκS_apply (c : Λ) : (κS c).1 x = algebraMap Λ (MvPolynomial J L) c :=
      congrFun (RingHom.congr_fun hκS c) x
    have h_block (i : κ) : ((1 - k) • B₀ + k • M i).map (ψ x) = B₀.map (ψ x) := by
      ext1
      simp [ψ, hkρ]
    have h_chars (i : κ) (e : Fin t) : ((1 - k) • B₀ + k • M i).map (η e) = (M i).map (η e) := by
      ext1
      simp [η, hkξ]
    simp [hf_eq, hκS_apply, h_block, h_chars, map_sum, ψ, η, Λ]

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_traceIdeal_multiplier_eq_sum_det_oai := @GRHReadable.New.Selmer.exists_traceIdeal_multiplier_eq_sum_det_oai
