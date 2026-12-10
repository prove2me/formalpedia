-- Prove2me | solution 1 for GRHReadable.New.GaloisRep.Attached.local_global_of_eigencharacter_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:09.701267+00:00
-- url     : https://prove2.me/submissions/1fa20532-4d77-414e-aedc-a848d36ae0d0

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.ClassSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instIsSmoothRepSubtypeMemSubmoduleComplexSmoothVectorsSmoothVectorRep _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups

For subgroups `Γ`, `K` of a topological group `G`, `New.classSum Γ K f` is the sum of
`f g / #(Γ ∩ g K g⁻¹)` over representatives `g` of `Γ \ G / K`, where
`Γ ∩ g K g⁻¹ = New.classAut Γ K g`. The integral over `Γ \ G` with `vol K = 1` is defined from class
sums as the finite sum `New.classIntegral`, also called the mean (it is an average when `Γ = ⊥` and
`K` is the whole group). No measure theory is used. The mean `New.classIntegral` is used to average
smooth representations over compact subgroups.

## Main definitions and results

* `New.classIntegral`: the class sum at the level `rightStabilizer f ⊓ K`, divided by its index in
  `K`.
* `New.HasFiniteType`: finitely many classes and finite stabilisers, with `K` open and compact.
* `New.classSum_eq_relIndex_smul`: change of level, by double counting.
* `New.classIntegral_eq_classSum_mul`, `New.classIntegral_eq_inv_smul_classSum`: for left
  Γ-invariant f, the mean can be computed at a smaller open level that fixes f, or one whose
  conjugate by some a lies in K and fixes f (then for the right translate of f by a).
* `New.classIntegral_sum`: for smooth left Γ-invariant functions, the mean commutes with finite
  sums, additive maps and right translation.
* `New.compactMean ρ H`: the mean over H. It is invariant under H on both sides
  (`New.apply_compactMean`, `New.compactMean_apply`), projects onto the H-fixed vectors
  (`New.compactMean_mem_levelSpace`, `New.compactMean_eq_self`), and is self-adjoint for an
  invariant scalar product (`New.IsUnitary.compactMean_adjoint`).

Notions from other files:
* `Subgroup.FixesLeft`: `Γ.FixesLeft f` says that `f (γ * g) = f g` for all γ in Γ and g in G.
* `New.levelSpace π K χ`: For a representation π of G, a subgroup K and a character χ of K (by
  default trivial), the submodule of vectors v with π(k)v = χ(k)v for all k in K.

## Relation to the literature

Known result: weighted class sums for a pair (G,K), as in the theory of abstract Hecke operators and
of algebraic modular forms. They make sense for values in any rational vector space, without a Haar
measure. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93; M. Greenberg and
J. Voight, Lattice methods for algebraic modular forms on classical groups, arXiv 1209.2460.
-/

noncomputable section

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

/-!
## Unfolding class sums along an orbit

`New.classSum_card_orbit`: under `New.HasFiniteType`, if `G` acts on a set and `H` is the stabiliser
of a point `e`, the class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for
the preimages of `Γ` and `K` in `H`.
-/

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Topology _root_.ComplexOrder _root_.DoubleCoset _root_.Module

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable {ρ} in
/-- For a `ρ`-invariant scalar product `B`, the adjoint of `ρ g` is `ρ g⁻¹`. -/
lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  rw [← hB.map_map_eq g x, ρ.self_inv_apply]

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

variable {ρ H}

/-! ### Properties of the mean -/

/-- For `ρ` smooth with invariant scalar product `B`, the mean of `ρ` over a compact subgroup `H`
is self-adjoint for `B`. -/
lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by
  -- Both sides equal `B` of the two means: in each variable, `B` against an `H`-fixed vector is
  -- constant on `H`-orbits.
  have h_right : ∀ h ∈ H, B (compactMean ρ H x) (ρ h y) = B (compactMean ρ H x) y := fun h hh ↦ by
    rw [← hB.map_map_eq h _ y, apply_compactMean hh]
  have h_left : ∀ h ∈ H, B (ρ h x) (compactMean ρ H y) = B x (compactMean ρ H y) := fun h hh ↦ by
    rw [← hB.map_map_eq h x, apply_compactMean hh]
  calc B (compactMean ρ H x) y = B (compactMean ρ H x) (compactMean ρ H y) :=
        (map_compactMean_of_const (B (compactMean ρ H x)) h_right).symm
    _ = B x (compactMean ρ H y) := map_compactMean_of_const (B.flip (compactMean ρ H y)) h_left

end New

end CompactMean

/-!
## Sums over coset representatives

`New.sum_mul_out`: for `H` of finite index in `G` and `f` right `H`-invariant, the sum of `f` over
the chosen representatives `q.out` of the cosets `q` equals the sum of `f (a * q.out)`.
-/

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma diagGL_mul_permGL (t : n → Rˣ) (σ : Perm n) :
    diagGL t * permGL σ = permGL σ * diagGL (t ∘ σ) := by
  aesop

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

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

section CyclicSubrep

open _root_.Submodule

namespace New

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable {ρ} {y : V} {K : Subgroup G}

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `ρ` be a smooth representation and `K` a compact subgroup. If `x` lies in the span of the
orbit of `y`, then so does the mean over `K` of `ρ(g) x`, for every `g`. -/
lemma compactMean_mem_cyclicSpan [IsSmoothRep ρ] [CompactSpace K] (g : G) {x : V}
    (hx : x ∈ cyclicSpan ρ y) : compactMean ρ K (ρ g x) ∈ cyclicSpan ρ y := by
  -- The quotient map by the subrepresentation kills every `ρ k (ρ g x)`, hence also their mean.
  have h_zero : (cyclicSpan ρ y).mkQ (compactMean ρ K (ρ g x)) = 0 :=
    map_compactMean_of_const _ fun k _ ↦ by
      simpa using apply_mem_cyclicSpan k _ (apply_mem_cyclicSpan g x hx)
  simpa using h_zero

end New

end CyclicSubrep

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

section IwahoriConjugation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Matrix.GeneralLinearGroup _root_.DoubleCoset _root_.Filter

namespace New

variable {F F' : Type*} {N : ℕ} [Field F] [Valued F ℤᵐ⁰] [Field F']
  [Valued F' ℤᵐ⁰] {g : GL (Fin N) F} {t : Fin N → Fˣ}

/-- If the valuations of `t` increase strictly, then `t i ^ k / t j ^ k * a i j` is integral for all
`i < j` and all large `k`. -/
lemma eventually_v_mul_pow_le_one (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    (a : Fin N → Fin N → F) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : Fin N, i < j → v (t i ^ k / t j ^ k * a i j) ≤ 1 := by
  simp_rw [eventually_all, ← div_pow]
  intro i j hij
  -- The powers of `t i / t j` tend to `0`, and `𝒪[F]` is a neighbourhood of `0`.
  have h_lt : v (t i / t j : F) < 1 := by simp [ht hij, div_lt_one₀, zero_lt_iff]
  exact (tendsto_zero_pow_of_v_lt_one h_lt).mul_const (a i j)
    ((isOpen_integer F).mem_nhds (by simp))

/-- If the valuations of `t` increase strictly, then for every diagonal `s` the product `t ^ k * s`
is dominant (`New.dominantTorus`) for all large `k`. -/
lemma eventually_pow_mul_mem_dominantTorus (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    (s : Fin N → Fˣ) :
    ∀ᶠ k : ℕ in atTop, t ^ k * s ∈ dominantTorus := by
  filter_upwards [eventually_v_mul_pow_le_one ht fun i j ↦ s i / s j] with k hk
  simpa [dominantTorus, monotone_iff_forall_lt, field, zero_lt_iff] using hk

end New

end IwahoriConjugation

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

/-- At a split place w, a form x has Hecke polynomial P if and only if, in the local
representation of GL_n(E_w) on forms, GL_n(O_w) fixes x, the j-th Hecke operator scales x by
t_j, and P = Σ (−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff_localFormRep {P : Polynomial ℂ} :
    HasHeckePolyAt x.val w hw P ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) ∧
      ∃ t : ℕ → ℂ,
        P = heckePoly w.q (card n) t ∧ ∀ j : ℕ, heckeGL (localFormRep V κ hw).ρ j x = t j • x := by
  -- Both sides agree after transport along the isomorphism `r` that renumbers the indices.
  let r : GL n (LocField w) ≃* GL (Fin (card n)) (LocField w) := reindexGL (equivFin n)
  have h_fixed : x ∈ levelSpace ((V.formTranslation κ).comp (ofSplitPlace hw)) (localIntGL n w) ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) := by
    simp [reindex_equiv r, r, reindex_equiv (equivFin n).symm, mem_intGL]
  -- `r` matches the maximal compact subgroups and the double cosets `basicDoubleCoset`, hence the
  -- Hecke operators, which `heckeFun_comp` transports along a surjective homomorphism.
  have h_hecke (hx : x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w)) (j : ℕ) :
      heckeSplit (V.formTranslation κ) hw j x = heckeGL (localFormRep V κ hw).ρ j x := by
    apply heckeFun_comp r.toMonoidHom _ hx (isHeckeFunction_basicDoubleCoset j).1 r.surjective
    · simp [r, reindex_equiv (equivFin n).symm, mem_intGL]
    · simp [r]
    · simp [r, indicator, basicDoubleCoset, reindex_equiv (equivFin n).symm]
    · simp
  rw [hasHeckePolyAt_iff, mem_sphericalAt_iff hw, h_fixed]
  refine and_congr_right fun hx ↦ ?_
  simp only [h_hecke hx]

end LocalTranslates

/-! ## Parahoric types and labels at a split place -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- An exponent `l` (with character `ξ`) is invariant under `New.proIwahori`:
`l (ρ k z) = l z` for `k` in `New.proIwahori`. -/
lemma IsExponent.apply_proIwahori (hl : IsExponent ρ ξ l) (k : GL (Fin N) F) (hk : k ∈ proIwahori)
    (z : ρ) : l (ρ k z) = l z := by simp [← hl.apply_compactMean, hk]

/-- Let `l` be an exponent with character `ξ`, and let `t` be a diagonal element all of whose
entries are units of the ring of integers. Then `l (ρ(diag t) z) = ξ(t) · l z` for every vector `z`,
so the mean over `New.proIwahori` can be dropped. -/
lemma IsExponent.apply_diagGL_unit (hl : IsExponent ρ ξ l) (ht : ∀ a : Fin N, v (t a).val = 1)
    (z : ρ) : l (ρ (diagGL t) z) = ξ t * l z := by
  -- `t` is dominant and normalises `proIwahori`, so the mean in the eigen-equation `hl` can be
  -- dropped.
  rw [← hl (t := t) fun i j _ ↦ by simp [ht]]
  exact (map_compactMean_of_factor hl.apply_proIwahori fun k hk ↦
    ⟨k, diagGL_conj_mem_proIwahori_of_v_eq_one hk ht, by simp⟩).symm

/-- Let `ρ` be a smooth complex representation of `GL_N(F)`, and let `l` be an exponent with
character `ξ`: `l (ρ(t) (mean of z over New.proIwahori)) = ξ(t) l z` for all vectors `z` and all
dominant diagonal `t`. Let `y` be fixed by a subgroup `K` containing every `g` of
`blockParahoric c` (entries `g i j` in the maximal ideal whenever `c j < c i`) whose diagonal
entries are `≡ 1` mod the maximal ideal; let `σ` be a permutation, `s` a diagonal torus element
and `d` dominant, and suppose that for `σ b < σ a` either `v s_{σ b} ≤ v s_{σ a}`, or `c a ≤ c b`
and `v s_{σ b} ≤ v s_{σ a} · exp 1`. Then at `x = ρ(diagGL s · permGL σ) y` the mean over
`New.proIwahori` can be dropped: `l (ρ(diagGL d) x) = ξ(d) l x`. -/
lemma IsExponent.apply_diagGL_apply_diagGL_mul_permGL (hl : IsExponent ρ ξ l)
    (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N)) {d s : Fin N → Fˣ} (hd : d ∈ dominantTorus)
    (hs : ∀ a b : Fin N, σ b < σ a → v (s (σ b)).val ≤ v (s (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (s (σ b)).val ≤ v (s (σ a)).val * exp 1) :
    l (ρ (diagGL d) (ρ (diagGL s * permGL σ) y)) = ξ d * l (ρ (diagGL s * permGL σ) y) := by
  -- Write `g ∈ proIwahori` as `u * (u⁻¹ * g)` with `u` upper unitriangular; `d` conjugates `u`
  -- into `proIwahori`, and the lower triangular `u⁻¹ * g` fixes `ρ (diagGL s * permGL σ) y`.
  rw [← hl hd]
  refine (map_compactMean_of_factor hl.apply_proIwahori fun g hg ↦ ?_).symm
  obtain ⟨u, hu, -, h_iw⟩ := exists_iwasawa_bruhat g
  obtain ⟨hu_iw, h_lower⟩ : u ∈ proIwahori ∧ ∀ i j : Fin N, i < j → (u⁻¹ * g) i j = 0 := h_iw hg
  have h_conj : (diagGL s * permGL σ)⁻¹ * (u⁻¹ * g) * (diagGL s * permGL σ) ∈ K := by
    rw [diagGL_mul_permGL]
    refine hK (conj_monomial_mem_blockParahoric _ σ _
      (mem_proIwahori_iff_blockParahoric.mp (mul_mem (inv_mem hu_iw) hg)) ?_)
    intro i j
    rcases lt_trichotomy (σ i) (σ j) with h_lt | h_eq | h_gt
    · -- above the diagonal the entry of the lower triangular `u⁻¹ * g` vanishes
      exact .inl (h_lower (σ i) (σ j) h_lt)
    · -- on the diagonal both sides of the inequality agree
      simp [σ.injective h_eq]
    · -- below the diagonal take `log` of the valuations in `hs` (they are nonzero)
      right
      rcases hs i j h_gt with h_le | ⟨h_c, h_le⟩
      · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) :=
          (log_le_log (by simp) (by simp)).mpr h_le
        grind [id_eq]
      · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) + 1 := by
          simpa [log_mul] using (log_le_log (by simp) (by simp)).mpr h_le
        grind [id_eq]
  have h_fix : ρ (u⁻¹ * g) (ρ (diagGL s * permGL σ) y) = ρ (diagGL s * permGL σ) y := by
    simpa [Representation.inv_apply_eq_iff] using hy ⟨_, h_conj⟩
  exact ⟨u, conj_unitriangular_mem_proIwahori hd ⟨hu, hu_iw⟩, h_fix⟩

/-- The value of an exponent `l` of character `ξ` on monomial translates. Let `y` be fixed by a
subgroup `K` that contains the elements of the parahoric of level function `c` (integral `g` with
`v (g i j) < 1` whenever `c j < c i`) with diagonal entries `≡ 1`. Suppose that for `σ b < σ a`
either `v t_{σ b} ≤ v t_{σ a}`, or `c a ≤ c b` and `v t_{σ b} ≤ v t_{σ a} · exp 1`. Then
`l (ρ(t) ρ(σ) y) = ξ(t) l (ρ(σ) y)`. Here `ϖ` is a uniformiser (`hϖ`). -/
lemma IsExponent.apply_monomial_translate (hϖ : v ϖ.val = exp (-1)) {y : ρ}
    {ξ : (Fin N → Fˣ) →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {t : Fin N → Fˣ} {K : Subgroup (GL (Fin N) F)}
    {c : ℕ → ℕ} (hl : IsExponent ρ ξ l) (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N))
    (ht : ∀ a b : Fin N, σ b < σ a → v (t (σ b)).val ≤ v (t (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (t (σ b)).val ≤ v (t (σ a)).val * exp 1) :
    l (ρ (diagGL t * permGL σ) y) = ξ t * l (ρ (permGL σ) y) := by
  -- Choose `k` with `t₀ ^ k * t` dominant, `t₀` strictly dominant. Drop the mean at
  -- `(d, s) = (t₀ ^ k, t)` and at `(t₀ ^ k * t, 1)`: the left sides agree; cancel `ξ (t₀ ^ k)`.
  let t₀ : Fin N → Fˣ := fun i ↦ ϖ⁻¹ ^ (i : ℕ)
  have ht₀ : StrictMono fun i : Fin N ↦ v (t₀ i).val := fun i j hij ↦ by simpa [t₀, hϖ] using hij
  obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus ht₀ t).exists
  refine mul_left_cancel₀ (ξ (t₀ ^ k)).ne_zero ?_
  calc ξ (t₀ ^ k) * l (ρ (diagGL t * permGL σ) y)
      = l (ρ (diagGL (t₀ ^ k)) (ρ (diagGL t * permGL σ) y)) :=
        (hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ (pow_mem ht₀.monotone k) ht).symm
    _ = l (ρ (diagGL (t₀ ^ k * t)) (ρ (diagGL 1 * permGL σ) y)) := by simp
    _ = ξ (t₀ ^ k * t) * l (ρ (diagGL 1 * permGL σ) y) :=
        hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ hk fun a b _ ↦ .inl le_rfl
    _ = ξ (t₀ ^ k) * (ξ t * l (ρ (permGL σ) y)) := by simp [mul_assoc]

end New

end IwahoriInjective
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.HeckeDegrees
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

lemma coe_normAbsChar_locField (x : (LocField w)ˣ) : (normAbsChar x).val = ‖x.val‖ := by
  simp [normAbsChar, norm_locField_eq_q_zpow, ← card_ResField,
    show Nat.card 𝓀[LocField w] = Nat.card (ResField w) from rfl]

/-! ### Lattices that contain the first basis vectors -/

lemma hasFiniteCosets_partialCosets :
    HasFiniteCosets (A := ℂ) (localIntGL (Fin N) w) ((partialCosets m j).indicator 1) := by
  have h_sub : partialCosets m j ⊆ basicDoubleCoset (Fin N) w j := Set.sep_subset _ _
  refine (isHeckeFunction_basicDoubleCoset (A := ℂ) j).left.subset ?_
  -- The indicator of the smaller set vanishes wherever that of the larger one does.
  simpa using fun g hg ↦ h_sub hg

/-- For `r = 0` the condition on basis vectors is empty, and `New.partialHecke ρ 0 j` is the `j`-th
Hecke operator `New.heckeGL ρ j`. -/
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j = heckeGL ρ j := by
  simp [partialHecke, partialCosets, heckeGL]

/-- Dividing row `r` by the uniformiser `ϖ` (`hϖ`): the product lies in `partialCosets (r + 1) j`
iff `g` lies in `partialCosets r (j + 1)` and row `r` of `g` vanishes modulo `ϖ`. -/
lemma inv_mul_mem_partialCosets_iff (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    (g : GL (Fin N) (LocField w)) :
    (diagGL (mulSingle r ϖ))⁻¹ * g ∈ partialCosets (r + 1) j ↔
      g ∈ partialCosets r (j + 1) ∧ g.val.map residueOrZero r = 0 := by
  simp [partialCosets, basicDoubleCoset, diagGL, apply_ite, funext_iff, hϖ, field,
    ← @lt_mul_exp_iff_le (exp 1 * _), mulSingle_apply, ite_apply, -coe_units_inv]
  -- Row `r` of the product is row `r` of `g` divided by `ϖ`: it is integral iff row `r` of `g` lies
  -- in the maximal ideal. Column `r` of the inverse gains the factor `ϖ`, the determinant `ϖ⁻¹`.
  have h_exp : (exp 1 : ℤᵐ⁰) ≤ exp 2 := exp_le_exp.mpr (by norm_num)
  grind

/-- Let `g` lie in `basicDoubleCoset (Fin N) w j`. The lattice of `g` contains the first `m` basis
vectors iff the rows that kill `g` modulo the maximal ideal vanish at the indices below `m`. -/
lemma mem_partialCosets_iff_residueKer (hg : g ∈ basicDoubleCoset (Fin N) w j) :
    g ∈ partialCosets m j ↔
      ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < m → u i = 0 := by
  -- For integral `z`, `z * (gᵀ)⁻¹` is integral iff the kernel of `gᵀ` modulo the maximal ideal lies
  -- in that of `z`; take for `z` the projection to the first `m` coordinates.
  let z : Matrix (Fin N) (Fin N) (LocField w) := diagonal fun i ↦ if i.val < m then 1 else 0
  have h_integral_iff : (∀ a b : Fin N, v ((z * (transposeGL g)⁻¹.val) a b) ≤ 1) ↔
      (∀ a b : Fin N, v (z a b) ≤ 1) ∧ residueKer (transposeGL g).val ≤ residueKer z :=
    v_mul_inv_le_one_iff (transposeGL_mem_basicDoubleCoset.mpr hg)
  simpa [z, partialCosets, hg, SetLike.le_def, funext_iff, mulVec_diagonal, apply_ite,
    diagonal_apply, ite_apply, ← transpose_nonsing_inv] using h_integral_iff

/-- The rows of `echelonRows r` are those with entry `1` at `r` and `0` before it. -/
lemma mem_echelonRows {u : Fin N → ResField w} :
    u ∈ echelonRows r ↔ u r = 1 ∧ ∀ i < r, u i = 0 := by
  simp only [echelonRows, Fintype.mem_piFinset]
  refine ⟨fun hu ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨h_one, h_zero⟩ i ↦ ?_⟩
  · simpa using hu r
  · simpa [hi.asymm, hi.ne'] using hu i
  · obtain hi | rfl | hi := lt_trichotomy i r
    · simp [hi.asymm, hi.ne', h_zero i hi]
    · simp [h_one]
    · simp [hi]

/-- There are `q ^ (N - 1 - r)` rows `(0, …, 0, 1, *, …, *)` with the entry `1` at `r`, where `q` is
the order of the residue field. -/
lemma card_echelonRows : #(echelonRows (w := w) r) = w.q ^ r.rev.val := by
  simp [echelonRows, apply_ite card, prod_ite, card_ResField, filter_lt_eq_Ioi,
    tsub_add_eq_tsub_tsub_swap, Fintype.card_eq_nat_card]

open scoped _root_.Classical in
/-- Let `g` lie in `partialCosets r (j + 1)`: it is in the basic double coset of colength `j + 1`
and its lattice `g 𝒪^N` contains the first `r` standard basis vectors. Consider the rows `u` in
`echelonRows r` over the residue field, which are `(0, …, 0, 1, *, …, *)` with the `1` at index `r`.
The number of such `u` in the kernel of the transpose of `g` reduced modulo the maximal ideal is `0`
if `g` also lies in `partialCosets (r + 1) (j + 1)`, and `q ^ j` otherwise, where `q` is the order
of the residue field. -/
lemma card_echelonRows_mem_residueKer (hg : g ∈ partialCosets r (j + 1)) :
    #{u ∈ echelonRows r | u ∈ residueKer (transposeGL g).val} =
      if g ∈ partialCosets (r + 1) (j + 1) then 0 else w.q ^ j := by
  have hg_basic : g ∈ basicDoubleCoset (Fin N) w (j + 1) := hg.left
  have h_low : ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < r → u i = 0 :=
    (mem_partialCosets_iff_residueKer hg_basic).mp hg
  rw [mem_partialCosets_iff_residueKer hg_basic]
  set L : Submodule (ResField w) (Fin N → ResField w) := residueKer (transposeGL g).val
  split_ifs with hL
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro u hu huL
    simpa [hL u huL r (Nat.lt_succ_self r)] using ((mem_echelonRows r).mp hu).left
  -- The coordinate `r` is a nonzero linear form on `L`, which has dimension `j + 1`.
  let p : Dual (ResField w) L := L.dualRestrict (.proj r)
  have hp_ne : p ≠ 0 := by
    refine fun hp ↦ hL fun u hu i hi ↦ ?_
    obtain hi | hi := Nat.lt_succ_iff_lt_or_eq.mp hi
    · exact h_low u hu i hi
    · rw [Fin.ext hi]
      exact LinearMap.congr_fun hp ⟨u, hu⟩
  have h_dim_L : finrank (ResField w) L = j + 1 :=
    finrank_residueKer (transposeGL_mem_basicDoubleCoset.mpr hg_basic)
  have h_dim : finrank (ResField w) p.ker = j :=
    Nat.succ_injective ((p.finrank_ker_add_one_of_ne_zero hp_ne).trans h_dim_L)
  -- The vectors counted form the fibre of `p` over `1`, a translate of the kernel.
  have h_mem (u : L) : u.val ∈ echelonRows r ↔ u.val r = 1 :=
    (mem_echelonRows r).trans (and_iff_left (h_low u u.prop))
  have h_fibre : Nat.card (p.toAddMonoidHom ⁻¹' {1}) = w.q ^ j := by
    rw [Nat.card_congr (p.toAddMonoidHom.fiberEquivKerOfSurjective (p.surjective hp_ne) 1)]
    exact (natCard_eq_pow_finrank (K := ResField w) (V := p.ker)).trans
      (by rw [card_ResField, h_dim])
  -- `erw`: the count of the filter is that of the fibre of `p` over `1` only up to unfolding
  -- `p` and the coercions of `L`.
  erw [← card_subtype, ← Nat.subtype_card _ (p := fun u ↦ u.val r = 1) (by simpa using h_mem),
    h_fibre]

/-- If `x` is fixed by `GL_N(𝒪)` (`hx`), then `partialHecke ρ m j x` is fixed by the parahoric
subgroup whose blocks are given by the level function `i ↦ i + 1 - m` (truncated subtraction). -/
lemma partialHecke_mem_levelSpace {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric fun i : ℕ ↦ i + 1 - m) := by
  classical
  simp_all [partialHecke, heckeFun_mem_levelSpace hasFiniteCosets_partialCosets, Set.indicator]

/-- Every lattice of colength `0` is `𝒪^N` and contains all basis vectors, so
`partialHecke ρ m 0` fixes a vector `x` fixed by `GL_N(𝒪)`. -/
lemma partialHecke_zero_right {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m 0 x = x := by
  -- Every `g ∈ basicDoubleCoset (Fin N) w 0` is integral with unit determinant, so `g⁻¹` is
  -- integral too.
  have h_cosets : partialCosets m 0 = basicDoubleCoset (Fin N) w 0 :=
    Set.sep_eq_self_iff_mem_true.mpr fun g ⟨hg_int, _, hg_det⟩ b a _ ↦
      (mem_intGL_iff_det.mpr ⟨hg_int, hg_det⟩).isIntMatrix_inv a b
  rw [partialHecke, h_cosets]
  exact heckeGL_zero hx

/-- Let `b` be diagonal with `ϖ` at `r` and `1` elsewhere, and for each row
`u = (0, …, 0, 1, *, …, *)` let `n u ∈ proIwahori` have row `r` equal to `u` modulo the maximal
ideal. Then the sum over these `u` of the indicator of `partialCosets (r + 1) j` at
`((n u)⁻¹ * b)⁻¹ * g` is `q ^ j` times the indicator of `partialCosets r (j + 1)` minus that of
`partialCosets (r + 1) (j + 1)`, at `g`. -/
private lemma sum_echelonRows_indicator_partialCosets_eq (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    {n : (Fin N → ResField w) → GL (Fin N) (LocField w)}
    (hn_mem : ∀ u : Fin N → ResField w, n u ∈ proIwahori)
    (hn_row : ∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u)
    (g : GL (Fin N) (LocField w)) :
    ∑ u ∈ echelonRows r,
        (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * diagGL (mulSingle r ϖ))⁻¹ * g) =
      (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
        (partialCosets (r + 1) (j + 1)).indicator 1 g) := by
  classical
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  have h_shift (g' : GL (Fin N) (LocField w)) : b⁻¹ * g' ∈ partialCosets (r + 1) j ↔
      g' ∈ partialCosets r (j + 1) ∧ g'.val.map residueOrZero r = 0 :=
    inv_mul_mem_partialCosets_iff hϖ r g'
  have hn_fix (u : Fin N → ResField w) :
      n u * g ∈ partialCosets r (j + 1) ↔ g ∈ partialCosets r (j + 1) :=
    mul_mem_partialCosets_iff.left (proIwahori_le_blockParahoric (by lia) (hn_mem u))
  by_cases hg : g ∈ partialCosets r (j + 1)
  · -- `g` is integral, as a member of `basicDoubleCoset`.
    obtain ⟨hg_int, -, -⟩ : g ∈ basicDoubleCoset (Fin N) w (j + 1) := Set.sep_subset _ _ hg
    have h_kills (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
        (n u * g).val.map residueOrZero r = 0 ↔ u ∈ residueKer (transposeGL g).val := by
      simp [map_residueOrZero_mul (hn_mem u).1.isIntMatrix hg_int, mul_apply_eq_vecMul,
        transpose_map, hn_row u hu]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, Set.indicator, h_shift, hn_fix, hg,
      true_and, Pi.one_apply, sum_boole, filter_congr h_kills,
      card_echelonRows_mem_residueKer r hg]
    split_ifs <;> simp
  · have hg_succ : g ∉ partialCosets (r + 1) (j + 1) := fun ⟨h_basic, h_cols⟩ ↦
      hg ⟨h_basic, fun c a hc ↦ h_cols c a (hc.trans (Nat.lt_succ_self r))⟩
    simp [mul_assoc, h_shift, hn_fix, hg, hg_succ]

/-- The count of hyperplanes. Let `ϖ` be a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` a vector
fixed by `GL_N(𝒪_w)` (`localIntGL`), and `T r j = partialHecke ρ r j`, the sum of `ρ g` over the
cosets in `partialCosets r j`. Let `b` be diagonal with `ϖ` at the index `r` (counted from `0`) and
`1` elsewhere, and let the linear map `ψ` be invariant under `ρ k` for every `k` in the pro-`p`
Iwahori subgroup `proIwahori` whose off-diagonal entries vanish outside row `r`. Then
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count_of_invariant (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k ∈ proIwahori, (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) → ∀ z : V, ψ (ρ k z) = ψ z) (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  classical
  -- Write `q ^ (N - 1 - r) • ψ ∘ ρ b` as `ψ ∘ ∑ u, ρ ((n u)⁻¹ * b)`, where `n u ∈ proIwahori` has
  -- row `r` congruent to `u = (0, …, 0, 1, *, …, *)` and the other rows of `1`. In this sum a
  -- lattice of `partialCosets r (j + 1)` occurs once for each `u` that kills it modulo `ϖ`: never
  -- if it contains the basis vector `r`, and `q ^ j` times otherwise.
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  -- `M u` is the identity matrix with row `r` replaced by representatives of `u` right of `r`.
  let M (u : Fin N → ResField w) : Matrix (Fin N) (Fin N) (LocField w) :=
    of fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).val
  have hM_tri (u : Fin N → ResField w) :
      (∀ i k : Fin N, k < i → v (M u i k) < 1) ∧ ∀ i : Fin N, v (M u i i - 1) < 1 := by
    simp_all [M, le_of_lt, ne_of_gt]
  have h_lift (u : Fin N → ResField w) : ∃ g ∈ proIwahori, g.val = M u :=
    exists_proIwahori_coe_eq (M u)
      (fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).2) (hM_tri u)
  choose n hn_mem hn_val using h_lift
  have hn_row (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
      (n u).val.map residueOrZero r = u := by
    obtain ⟨h_one, h_zero⟩ := (mem_echelonRows r).mp hu
    ext i
    simp only [hn_val, M, Matrix.map_apply, of_apply, residueOrZero_coe]
    split
    · have hi : u i = if r = i then 1 else 0 := by grind
      simp [hi, apply_ite (IsLocalRing.residue _), diagonal_apply]
    · exact (u i).out_eq
  have hψ_inv (u : Fin N → ResField w) (z : V) : ψ (ρ (n u)⁻¹ z) = ψ z := by
    have h_diag : ∀ i ≠ r, ∀ l ≠ i, (n u).val i l = 0 := by
      simp +contextual [hn_val, M, eq_comm]
    simpa using (hψ (n u) (hn_mem u) h_diag (ρ (n u)⁻¹ z)).symm
  -- The coefficient of the coset of `g` on the two sides.
  have h_coeff (g : GL (Fin N) (LocField w)) :
      ∑ u ∈ echelonRows r, (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * b)⁻¹ * g) =
        (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
          (partialCosets (r + 1) (j + 1)).indicator 1 g) :=
    sum_echelonRows_indicator_partialCosets_eq hϖ r hn_mem hn_row g
  -- `ρ y` turns the operator of a function `f` into that of `g ↦ f (y⁻¹ * g)`.
  have h_translate (y : GL (Fin N) (LocField w)) :
      heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets (r + 1) j).indicator 1 (y⁻¹ * g)) x
        =
        ρ y (heckeFun ρ (localIntGL (Fin N) w) ((partialCosets (r + 1) j).indicator 1) x) :=
    heckeFun_comp_inv_mul hasFiniteCosets_partialCosets (by simp [Set.indicator]) hx y
  have h_finite (y : GL (Fin N) (LocField w)) : HasFiniteCosets (localIntGL (Fin N) w)
      (fun g ↦ (partialCosets (r + 1) j).indicator (1 : GL (Fin N) (LocField w) → ℂ) (y⁻¹ * g)) :=
    hasFiniteCosets_partialCosets.comp_inv_mul (by simp [Set.indicator]) y
  have h_sum : ∑ u ∈ echelonRows r, ρ ((n u)⁻¹ * b) (partialHecke ρ (r + 1) j x) =
      (w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x) := by
    -- Write both sides as sums over cosets and compare coefficients.
    unfold partialHecke
    -- Each `ρ ((n u)⁻¹ * b)` moves into the operator, as a left translate of the function.
    simp only [← h_translate]
    -- Both sides become one sum over cosets, each term a coefficient times `ρ g`.
    simp only [heckeFun, ← LinearMap.sum_apply, ← LinearMap.sub_apply,
      ← LinearMap.smul_apply, ← finsum_sum_comm, smul_finsum, ← finsum_sub_distrib,
      fun_smul_left hasFiniteCosets_partialCosets, fun_smul_left (h_finite _), implies_true,
      ← sum_smul]
    congr with g
    rw [h_coeff, mul_smul, sub_smul]
  -- `ψ` does not see `(n u)⁻¹`, and there are `q ^ (N - 1 - r)` rows `u`.
  rw [← h_sum]
  simp [hψ_inv, card_echelonRows, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

open _root_.Multiset in
/-- Satake's formula, in stages. Let `ρ` be a smooth representation of `GL_N` over the completion at
`w`, `ϖ` a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` fixed by `GL_N(𝒪_w)` (`localIntGL`),
`r ≤ N`, and `l` an exponent (`New.IsExponent`) for the torus character `New.torusChar θ`; put
`y i = θ i ϖ`. Then `l (partialHecke ρ r j x)` (the sum of `ρ g` over the cosets in
`partialCosets r j`) is `e_j (y r, …, y (N - 1)) / q ^ (j (j - 1) / 2)` times `l x`, with `e_j` the
elementary symmetric function. The case `r = 0` is Satake's formula for the `j`-th Hecke operator of
`GL_N`. -/
lemma IsExponent.apply_partialHecke (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) [IsSmoothRep ρ] {θ : Fin N → (LocField w)ˣ →* ℂˣ}
    {l : Rep.of ρ →ₗ[ℂ] ℂ} (hl : IsExponent (Rep.of ρ) (torusChar θ) l) {r : ℕ} (hr_le : r ≤ N) :
    ∀ j : ℕ, l (partialHecke ρ r j x) =
      esymm ((List.ofFn fun i : Fin N ↦ (θ i ϖ).val).drop r) j / w.q ^ j.choose 2 * l x := by
  -- Descend in `r` from `r = N`. The count of hyperplanes for `ψ = l` becomes the
  -- recursion `e_{j+1}(y_r, …) = e_{j+1}(y_{r+1}, …) + y_r e_j(y_{r+1}, …)`.
  intro j
  induction hr_le using Nat.decreasingInduction generalizing j with
  | self => cases j <;> simp [partialHecke_zero_right hx, esymm]
  | of_succ r hr ih =>
    obtain _ | j := j
    · simp [partialHecke_zero_right hx, esymm]
    have hq : (w.q : ℂ) ≠ 0 := by grind [Nat.cast_ne_zero, w.q_bounds]
    set t : Fin N → (LocField w)ˣ := mulSingle ⟨r, hr⟩ ϖ
    -- the valuations of the entries of `t`, against the levels `i + 1 - (r + 1)` of the
    -- parahoric subgroup that fixes `partialHecke ρ (r + 1) j x`
    have h_levels : ∀ a b : Fin N, b < a → v (t b).val ≤ v (t a).val ∨
        a.val + 1 - (r + 1) ≤ b.val + 1 - (r + 1) ∧ v (t b).val ≤ v (t a).val * exp 1 := by
      simp_all +decide [t, apply_ite, mulSingle_apply, ite_apply]
      lia
    -- the eigenvalue of the diagonal matrix with `ϖ` at `r`, on a vector fixed by the parahoric
    have h_eigen : l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
        θ ⟨r, hr⟩ ϖ / w.q ^ (N - (r + 1)) * l (partialHecke ρ (r + 1) j x) := by
      simpa [t, coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, div_eq_mul_inv] using
        hl.apply_monomial_translate hϖ (partialHecke_mem_levelSpace hx (m := r + 1) (j := j))
          And.left 1 h_levels
    -- divide the count of hyperplanes by `q ^ j`; the factors `q ^ (N - (r + 1))` cancel
    have h_rec : l (partialHecke ρ r (j + 1) x) = l (partialHecke ρ (r + 1) (j + 1) x) +
        θ ⟨r, hr⟩ ϖ / w.q ^ j * l (partialHecke ρ (r + 1) j x) := by
      have h_count : (w.q ^ (N - (r + 1)) : ℂ) • l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
          l ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) :=
        partialHecke_hyperplane_count_of_invariant hϖ hx ⟨r, hr⟩
          (fun k hk _ ↦ hl.apply_proIwahori k hk) j
      grind [pow_ne_zero, smul_eq_mul, map_smul]
    rw [h_rec, ih, ih, List.drop_eq_getElem_cons (i := r) (by simpa using hr)]
    -- `e_{j+1}(y_r ::ₘ s) = e_{j+1}(s) + y_r e_j(s)` and `(j + 1).choose 2 = j.choose 2 + j`
    simp [esymm, sum_map_mul_left, Nat.choose, ← cons_coe, pow_add, field]

end New

end HeckeCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SortedExponents
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sorted exponents at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ` with `v ϖ = exp (-1)`. An exponent is sorted when the absolute values `‖θ i ϖ‖` of
its characters do not increase. This file shows that the characters of an exponent that is nonzero
on a suitable pro-p Iwahori fixed vector (see `New.IsExponent.exists_sorted`) can be reordered so
that it is sorted, and that for unitary `ρ` an eigenvector in a span of translates with
finite-dimensional pro-p Iwahori fixed part gives an exponent. Let `ρ` be unitary, and let the
vectors fixed by `New.proIwahori` in the span of the translates of any vector form a
finite-dimensional space. For such `ρ`, this file constructs eigenvectors with sorted characters. It
does so from a vector of parahoric type and from a vector with a nonzero projection along characters
of determinants.

## Main definitions and results

* `New.IsExponent.exists_sorted`: the characters of an exponent nonzero on a pro-p Iwahori fixed
  `τ`-eigenvector `x` of the integral torus, which permutations preserving `τ` scale, can be
  reordered so that the absolute values `‖θ i ϖ‖` do not increase.
* `New.IsIwahoriEigen.exists_isExponent`: in the unitary case an eigenvector in a span of translates
  with finite-dimensional pro-p Iwahori fixed part gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`, `New.exists_sorted_of_detChar`: eigenvectors
  with sorted characters, from a vector of parahoric type and from a vector with a nonzero
  projection along characters of determinants.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.
* `New.IsIwahoriEigen`: x is a nonzero vector fixed by the pro-p Iwahori subgroup I₁ with
  `U_t x = ξ(t) x` for all dominant t, where `U_t` is `ρ(t)` followed by the mean over I₁.
* `New.torusChar`: For characters θ_i of Fˣ, the character t ↦ ∏ θ_i(t_i) |t_i|^(N-1-i) of the
  diagonal torus.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Sorting exponents, and sorted exponents from a parahoric type

The vector `x` is fixed by `New.proIwahori`, and the integral torus acts on it by `τ`. Every
permutation matrix whose permutation preserves the values of `τ` on units at each index acts on `x`
by a scalar. By the roots of an exponent for `torusChar θ` we mean the values `θ i ϖ`.

* `New.IsExponent.exists_sorted`: an exponent that is nonzero at `x` can be moved, along a
  permutation, to one whose roots `θ i ϖ` do not increase in absolute value.
* `New.IsIwahoriEigen.exists_isExponent`: for unitary `ρ`, an eigenvector of the operators
  `iwahoriHeckeHom ρ t` gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`: let `ρ` be unitary, and let the
  `New.proIwahori`-invariants in the span of the translates of `x` have finite dimension. Then a
  nonzero such `x` gives an exponent, and an eigenvector for a reordering of its characters sorted
  by the absolute values `‖θ i ϖ‖`.
-/

section SortedExponents

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.Module _root_.Matrix.Module _root_.Units _root_.Pi _root_.Submodule _root_.ComplexOrder _root_.Submonoid.LocalizationMap _root_.Filter.Germ

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

variable [CompactSpace 𝒪[F]]

attribute [local simp] WithZero.exp_neg

/-- An eigenvector gives an exponent. Let `ρ` be a smooth representation of `GL_N(F)` with a
positive definite invariant form `B` (`hB`), and suppose the I₁-invariants (`New.proIwahori`) in the
span of the translates of `x` are finite-dimensional. If this span contains a non-zero I₁-fixed `y`
with `U_t y = ξ(t) y` for all dominant `t` (`U_t` = mean over I₁ after `ρ (diagGL t)`), then it
contains a `w` with `B w w ≠ 0` such that `B w` is an exponent for `ξ`, i.e.
`B w (ρ(t) (mean of z over I₁)) = ξ(t) B w z` for all `z` and dominant `t`; as `B` is positive
definite, `B w w ≠ 0` says `w ≠ 0`. -/
lemma IsIwahoriEigen.exists_isExponent {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))]
    {ξ : (Fin N → Fˣ) →* ℂˣ} {y : ρ} (h_eig : IsIwahoriEigen ρ ξ y) (hy : y ∈ cyclicSpan ρ.ρ x) :
    ∃ w ∈ cyclicSpan ρ.ρ x, B w w ≠ 0 ∧ IsExponent ρ ξ (B w) := by
  -- The forms `B w`, `w` a fixed vector in `cyclicSpan ρ.ρ x`, make a finite-dimensional space `S`
  -- of forms on the fixed vectors, stable under the duals of the commuting `iwahoriHeckeHom ρ t`.
  -- Evaluation at `y` is a nonzero `ξ`-eigenfunctional on `S`, so `S` contains a `ξ`-eigenform
  -- (`exists_eigenvector_of_functional`).
  obtain ⟨hy₀, hy_fix, hy_eig⟩ := h_eig
  have hB_pos : ∀ z : ρ, z ≠ 0 → 0 < B z z := hB.1
  let W : Submodule ℂ ρ := levelSpace ρ.ρ proIwahori
  let S : Submodule ℂ (Dual ℂ W) := ((cyclicSpan ρ.ρ x).submoduleOf W).map (B.domRestrict₁₂ W W)
  have h_stable (t : dominantTorus) : ∀ φ ∈ S, (iwahoriHeckeHom ρ t).dualMap φ ∈ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨_, compactMean_mem_levelSpace _⟩, compactMean_mem_cyclicSpan (diagGL t)⁻¹ hw, ?_⟩
    ext
    simp [hB.adjoint_eq_inv, hB.compactMean_adjoint, ← hB.compactMean_adjoint w, iwahoriHeckeHom,
      LinearMap.domRestrict₁₂_apply]
  let ev : Dual ℂ W →ₗ[ℂ] ℂ := .applyₗ ⟨y, hy_fix⟩
  have ev_ne : ¬S ≤ ev.ker := fun h ↦ (hB_pos y hy₀).ne' (h ⟨⟨y, hy_fix⟩, hy, rfl⟩)
  have ev_eig (t : dominantTorus) (φ : Dual ℂ W) :
      ev ((iwahoriHeckeHom ρ t).dualMap φ) = ξ t * ev φ := by
    have h_U : iwahoriHeckeHom ρ t ⟨y, hy_fix⟩ = (ξ t : ℂ) • ⟨y, hy_fix⟩ :=
      Subtype.ext (hy_eig _ t.prop)
    show φ (iwahoriHeckeHom ρ t ⟨y, hy_fix⟩) = ξ t * φ ⟨y, hy_fix⟩
    rw [h_U, map_smul, _root_.smul_eq_mul]
  -- the operators `iwahoriHeckeHom ρ t` commute, and so do their duals
  have h_comm (s t : dominantTorus) (φ : Dual ℂ W) (_ : φ ∈ S) :
      (iwahoriHeckeHom ρ s).dualMap ((iwahoriHeckeHom ρ t).dualMap φ) =
        (iwahoriHeckeHom ρ t).dualMap ((iwahoriHeckeHom ρ s).dualMap φ) := by
    ext z
    simp only [LinearMap.dualMap_apply]
    simp only [← End.mul_apply, ← map_mul, mul_comm]
  obtain ⟨_, ⟨w, hw, rfl⟩, hw₀, hw_eig⟩ :=
    exists_eigenvector_of_functional _ h_stable h_comm ev ev_ne ev_eig
  have hw_ne : (w : ρ) ≠ 0 := fun h ↦ by simp_all
  refine ⟨w, hw, (hB_pos w hw_ne).ne', fun t ht z ↦ ?_⟩
  simpa [← hB.compactMean_adjoint, iwahoriHeckeHom, LinearMap.domRestrict₁₂_apply] using
    LinearMap.congr_fun (hw_eig ⟨t, ht⟩) ⟨_, compactMean_mem_levelSpace z⟩

end New

end SortedExponents

/-!
## Sorted exponents from distinct characters of determinants

Let `x` be a vector of a smooth unitary representation of `GL_N(F)` that is fixed by the principal
congruence subgroup, so that `GL_N` of the residue field acts on the span of its translates by
`GL_N` of the valuation ring. If `x` has a nonzero projection along a product, in the sense of
parabolic induction (`New.Hall`), of distinct characters of determinants (`New.detChar`), then the
span of its translates contains a sorted eigenvector for the pro-`p` Iwahori operators, provided
that the pro-`p` Iwahori invariants of every cyclic subrepresentation have finite dimension
(`New.exists_sorted_of_detChar`). The proof passes to a vector on which a parahoric subgroup acts by
a character and applies `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SphericalExponents
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

open scoped _root_.Classical in
/-- Let `q` be the order of `𝓀[F]`, let indices run over `0, …, N−1`, and let `j(c)` be the last
non-zero coordinate of `c`. The sum of `a (j(c))` over the `c ∈ 𝓀[F]^N` that are non-zero on `I`
with `j(c) ≥ m` equals `∑ q^{j+1} (1 − 1/q)^{|I ∪ {j}|} a j` over the `j ≥ m` that bound `I` from
above. -/
lemma sum_by_last_nonzero_coord [CompactSpace 𝒪[F]] (a : Fin N → ℂ) (I : Finset (Fin N)) :
    letI q : ℂ := Nat.card 𝓀[F]
    ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : Fin N with m ≤ j ∧ I ⊆ Iic j,
        q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * a j := by
  -- Sum first over `j`. The vectors `c` with last non-zero coordinate `j` and non-zero on `I` form
  -- the box `∏ r, allowed j r` if `j` bounds `I`, and there are none otherwise.
  set q : ℂ := ↑(Nat.card 𝓀[F])
  let allowed (j r : Fin N) : Finset 𝓀[F] := {a | (r ∈ insert j I → a ≠ 0) ∧ (r ∈ Ioi j → a = 0)}
  refine (sum_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) (by grind)).trans
    (sum_congr rfl fun j hj ↦ ?_)
  -- a coordinate has `q - 1` values on `insert j I`, one value after `j`, and `q` values elsewhere
  have card_allowed (r : Fin N) : (#(allowed j r) : ℂ) =
      q * ((if r ∈ insert j I then 1 - q⁻¹ else 1) / if r ∈ Ioi j then q else 1) := by
    split_ifs with h_insert h_Ioi h_Ioi
    · grind
    · simp_all [q, allowed, mul_sub, ← card_subtype, NeZero.one_le, -mem_Ioi]
    · simp_all [q, allowed, ← card_subtype, -mem_Ioi]
    · simp_all [q, allowed, -mem_Ioi]
  simp only [sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
    card_allowed, prod_mul_distrib, prod_div_distrib, prod_ite_mem_eq, prod_const, card_fin]

/-- For `m ≤ j` the permutation matrix of the swap `(m j)` lies in `blockParahoric (min m)`: it
only moves indices from `m` on, which all have the level `m`. -/
private lemma permGL_swap_mem_blockParahoric_min {j : Fin N} (hj : m ≤ j) :
    permGL (swap m j) ∈ blockParahoric (F := F) (min m) := by
  refine ⟨permGL_mem_intGL _, ?_⟩
  simp
  grind [one_pos]

/-- The group of level `update (min m) m N` lies in `blockParahoric (min m)`. -/
private lemma mem_blockParahoric_min_of_mem_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) : k ∈ blockParahoric (min m) := by
  grind

/-- An element of the group of level `update (min m) m N` has row `m` in `𝔭` off the diagonal. -/
private lemma v_apply_lt_one_of_mem_blockParahoric_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) {r : Fin N} (hr : r ≠ m) : v (k m r) < 1 := by
  grind

/-- Column `m` of a product: the reduction of `k` times column `m` of the reduction of `p` is column
`m` of the reduction of `k * p`. -/
private lemma reduceParahoric_mulVec_residueCol (k p : blockParahoric (F := F) (N := N) (min m)) :
    reduceParahoric m k *ᵥ residueCol m p = residueCol m (k * p) := by
  ext i
  simp [residueCol, map_mul, mulVec, dotProduct, mul_apply]

/-- Let `x` be fixed by the `p ∈ blockParahoric (min m)` with column `m` in `𝔭` off the diagonal.
Then `ρ u x` depends only on column `m` of `u` modulo `𝔭`. -/
private lemma apply_eq_of_residueCol_eq
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    {u t : blockParahoric (F := F) (N := N) (min m)} (h_eq : residueCol m u = residueCol m t) :
    ρ u x = ρ t x := by
  -- `t⁻¹ * u` has column `m` congruent to that of `1`, so it fixes `x`.
  have h_col_eq : residueCol m (t⁻¹ * u) = residueCol m 1 := by
    rw [← reduceParahoric_mulVec_residueCol, h_eq, reduceParahoric_mulVec_residueCol,
      inv_mul_cancel]
  have h_col (r : Fin N) (hr : r ≠ m) : v ((t⁻¹ * u).val r m) < 1 := by
    simpa [residueCol, reduceParahoric, hr, ← ZeroMemClass.zero_def, Subgroup.inclusion] using
      congrFun h_col_eq r
  have h_fix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property h_col
  simpa [Representation.inv_apply_eq_iff] using h_fix

/-- At column `m` of the reduction of `p`, `colVector m x` is `ρ p x`. -/
private lemma colVector_residueCol
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (p : blockParahoric (F := F) (N := N) (min m)) :
    colVector m x (residueCol m p) = ρ p x :=
  Function.FactorsThrough.extend_apply (fun _ _ h_eq ↦ apply_eq_of_residueCol_eq hx h_eq) _ p

private lemma colVector_eq_zero_of_not_exists {c : Fin N → 𝓀[F]}
    (hc : ¬∃ p : blockParahoric (F := F) (N := N) (min m), residueCol m p = c) :
    colVector m x c = 0 :=
  Function.extend_apply' _ _ c hc

/-- Let `c` be a column of integers whose entry `c j` is a unit and whose entries below `j` lie in
`𝔭`. The identity matrix with column `j` replaced by `c` lies in the Iwahori subgroup
`blockParahoric (min N)`. -/
private lemma exists_mem_blockParahoric_updateCol {c : Fin N → 𝒪[F]} {j : Fin N}
    (hc_unit : 1 ≤ v (c j : F)) (hc_below : ∀ r > j, v (c r : F) < 1) :
    ∃ u : GL (Fin N) F, u ∈ blockParahoric (min N) ∧
      u.val = updateCol (1 : Matrix (Fin N) (Fin N) F) j (fun r : Fin N ↦ (c r : F)) := by
  refine ⟨.mk'' (updateCol (1 : Matrix (Fin N) (Fin N) F) j (fun r ↦ (c r : F))) ?_, ?_, rfl⟩
  · -- the determinant is `c j`, which is not `0`
    simpa [← cramer_apply, Matrix.one_apply] using
      show c j ≠ 0 from fun h_zero ↦ by simp [h_zero] at hc_unit
  · -- the entries below the diagonal are `0`, or entries of `c` below `j`
    simp [mem_blockParahoric, mem_intGL_iff_det, -ZeroMemClass.coe_eq_zero, ← cramer_apply,
      updateCol_apply, Matrix.one_apply]
    grind [one_pos, v.mem_integer_iff]

open scoped _root_.Classical in
/-- Suppose `x` is fixed by every `p` in `blockParahoric (min m)` (entries `p i j` with
`j < min i m` in the maximal ideal) whose column `m` off the diagonal lies in the maximal ideal
(`hx`), and `φ` is invariant under the Iwahori subgroup `blockParahoric (min N)` (`hφ`). For a
residue-field column `c`, `colVector m x c` is `ρ p x` when `c = residueCol m p`, and `0` when `c`
has no such form. Then `φ (colVector m x c)` depends only on the last non-zero coordinate `j` of
`c`: it is `φ (ρ (permGL (swap m j)) x)` if `j ≥ m`, and `0` if `c` vanishes from `m` on. -/
private lemma map_colVector_eq_sum
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) (c : Fin N → 𝓀[F]) :
    φ (colVector m x c) =
      ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, φ (ρ (permGL (swap m j)) x) := by
  classical
  by_cases! h_vanish : ∀ r ≥ m, c r = 0
  · -- Column `m` of `p ∈ blockParahoric (min m)` has a unit entry in a row `r ≥ m`: take `r`
    -- with `p⁻¹ m r` and `p r m` units; `r < m` is excluded as `p⁻¹ ∈ blockParahoric (min m)`.
    have not_column : ¬∃ p, residueCol m p = c := fun ⟨p, hp⟩ ↦ by
      simp [← hp, residueCol, reduceParahoric, Subgroup.inclusion] at h_vanish
      grind [exists_v_entry_eq_one_of_mem_intGL (mem_blockParahoric.mp p.property).left m,
        mem_blockParahoric.mp (inv_mem p.property)]
    grind [colVector_eq_zero_of_not_exists, sum_eq_zero]
  obtain ⟨c, rfl⟩ : ∃ c' : Fin N → 𝒪[F], residue _ ∘ c' = c := residue_surjective.comp_left c
  obtain ⟨j, hj, j_max⟩ := exists_maximal_of_wellFoundedGT _ h_vanish
  -- In terms of `v`: `c j` is a unit, and `j` is the last index `≥ m` with this property.
  simp only [Function.comp_apply, ne_eq, residue_eq_zero_iff_valuation_lt_one, not_lt] at hj j_max ⊢
  obtain ⟨hj_ge, hj_unit⟩ := hj
  have h_below : ∀ r > j, v (c r : F) < 1 := by grind
  -- `c` is column `m` of `u * swap m j`, where `u` is the unit matrix with column `j` replaced
  -- by `c`, an element of the Iwahori group.
  obtain ⟨u, hu_mem, hu_val⟩ := exists_mem_blockParahoric_updateCol hj_unit h_below
  have column : residue _ ∘ c = residueCol m
      (⟨u, by grind⟩ * ⟨_, permGL_swap_mem_blockParahoric_min hj_ge⟩) := by
    simp [funext_iff, residueCol, reduceParahoric, hu_val, PEquiv.mul_toMatrix_toPEquiv]
  rw [column, colVector_residueCol hx, sum_eq_single j (by grind) (by grind)]
  simpa using hφ u hu_mem (ρ (permGL (swap m j)) x)

/-- `blockParahoric (min m)` permutes the vectors `colVector m x c` through its action on the
columns `c`. -/
private lemma apply_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (c : Fin N → 𝓀[F]) :
    ρ k (colVector m x c) = colVector m x (reduceParahoric m k *ᵥ c) := by
  obtain ⟨p, rfl⟩ | h_none := _root_.em (∃ p, residueCol m p = c)
  · simp [reduceParahoric_mulVec_residueCol, colVector_residueCol hx]
  · -- no column is `reduceParahoric m k *ᵥ c` either: else the column of `k⁻¹ * p` would be `c`
    have h_not : ¬∃ p, residueCol m p = reduceParahoric m k *ᵥ c := fun ⟨p, hp⟩ ↦
      h_none ⟨k⁻¹ * p, by simp [← reduceParahoric_mulVec_residueCol, hp]⟩
    rw [colVector_eq_zero_of_not_exists h_none, colVector_eq_zero_of_not_exists h_not, map_zero]

variable [CompactSpace 𝒪[F]]

open scoped _root_.Classical in
/-- Let row `i` of the reduction of `k` be supported in column `a`, for every `a ∈ I`. Then `ρ k`
carries the sum of the `colVector m x c` (`ρ p x` if `c` is column `m` mod `𝔭` of
`p ∈ blockParahoric (min m)`, else `0`) over the `c` that are non-zero on `I` to the sum over the
`c` that are non-zero at `i` (over all `c` if `I` is empty). -/
private lemma apply_sum_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (I : Finset (Fin N)) (i : Fin N)
    (h_row : ∀ a ∈ I, ∀ r ≠ a, reduceParahoric m k i r = 0) :
    ρ k (∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, colVector m x c) =
      ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I.image (fun _ ↦ i), c s ≠ 0, colVector m x c := by
  -- Write `κ k` for the reduction of `k`. If row `i` of `κ k` is supported in column `a`, then
  -- `(κ k *ᵥ c) i ≠ 0 ↔ c a ≠ 0`; the entry at `a` is not `0` since `κ k` is invertible.
  have entry (a : Fin N) (ha : a ∈ I) (c : Fin N → 𝓀[F]) :
      (reduceParahoric m k *ᵥ c) i = 0 ↔ c a = 0 := by
    have h_entry_ne : reduceParahoric m k i a ≠ 0 := by
      grind [(reduceParahoric m k).det_ne_zero, det_eq_zero_of_row_eq_zero i]
    rw [mulVec, dotProduct, sum_eq_single a] <;> grind
  simp only [map_sum, apply_colVector hx]
  refine sum_equiv (reduceParahoric m k).toLin.toLinearEquiv ?_ fun _ _ ↦ rfl
  simp
  grind

/-- Let `F` be a field valued in `ℤᵐ⁰` with compact `𝒪[F]`, `ρ` a smooth representation of
`GL_N(F)`, `φ : ρ →ₗ[ℂ] ℂ`, `m : Fin N`, `P = blockParahoric (min m)` (the `p` in `GL_N(𝒪)` with
`p i j ∈ 𝔭` whenever `j < i` and `j < m`), and `x : ρ` fixed by the `p ∈ P` with column `m` in `𝔭`
off the diagonal, and `φ` invariant under the Iwahori group `blockParahoric (min N)`. For `q` the
order of `𝓀[F]` and `a j = (q - 1) q ^ j φ (ρ (permGL (swap m j)) x)` there are `y` and `z`, `z`
fixed by the `p ∈ P` with row `m` in `𝔭` off the diagonal, with (a) `φ` of the mean of `y` over `P`
equal to `∑_{j ≥ m} a j`; (b) `φ (ρ (permGL (swap m i)) z) = a i + (1 - 1 / q) ∑_{j > i} a j` for
`i ≥ m`. -/
lemma exists_compactMean_and_swap_eq_sum [IsSmoothRep ρ.ρ]
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) :
    let q : ℂ := Nat.card 𝓀[F]
    let a (j : Fin N) : ℂ :=
      q ^ N * ((1 - q⁻¹) / q ^ j.rev.val) * φ (ρ (permGL (Equiv.swap m j)) x)
    ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),
      -- (a) the value of the mean of `y`
      φ (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ j ≥ m, a j ∧
      -- (b) the values of the swapped vectors `z`
      ∀ i ≥ m, φ (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ j > i, a j + a i := by
  classical
  -- For `p` in `P` the vector `ρ p x` depends only on column `m` of `p` modulo `𝔭`
  -- (`colVector`). Take for `y` the sum of all `colVector m x c`, and for `z` the sum over the `c`
  -- with `c m ≠ 0`; count them by their last non-zero coordinate.
  let Y (I : Finset (Fin N)) : ρ := ∑ c with ∀ s ∈ I, c s ≠ 0, colVector m x c
  let q : ℂ := Nat.card 𝓀[F]
  have φ_Y (I : Finset (Fin N)) : φ (Y I) = ∑ j with m ≤ j ∧ I ⊆ Iic j,
      q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * φ (ρ (permGL (swap m j)) x) := by
    simpa only [Y, map_sum, map_colVector_eq_sum hx hφ] using sum_by_last_nonzero_coord _ I
  refine ⟨Y ∅, Y {m}, mem_levelSpace.mpr fun k ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · -- the group of level `update (min m) m N` lies in `P` and fixes `Y {m}`
    have hk_mem : k.val ∈ blockParahoric (min m) := mem_blockParahoric_min_of_mem_update k.property
    have h_row (r : Fin N) (hr : r ≠ m) : reduceParahoric m ⟨k.val, hk_mem⟩ m r = 0 := by
      simpa [reduceParahoric] using v_apply_lt_one_of_mem_blockParahoric_update k.property hr
    simpa [Y] using apply_sum_colVector hx ⟨k.val, hk_mem⟩ {m} m (by simpa using h_row)
  · -- `Y ∅` is fixed by `P`, so the mean over `P` does not change it.
    have fixed : Y ∅ ∈ levelSpace ρ.ρ (blockParahoric (min m)) :=
      mem_levelSpace.mpr fun k ↦ by simpa [Y] using apply_sum_colVector hx k ∅ m (by simp)
    simp [compactMean_eq_self _ fixed, φ_Y, q, tsub_tsub, add_comm, filter_le_eq_Ici]
  · -- The swap carries `Y {m}` to `Y {i}`; split off the term `j = i` of the count.
    let s : blockParahoric (F := F) (N := N) (min m) :=
      ⟨permGL (swap m i), permGL_swap_mem_blockParahoric_min hi⟩
    have h_row (r : Fin N) (hr : r ≠ m) : reduceParahoric m s i r = 0 := by
      simp [s, reduceParahoric, hr.symm]
    have swap_Y : ρ (permGL (swap m i)) (Y {m}) = Y {i} := by
      simpa [Y, s] using apply_sum_colVector hx s {m} i (by simpa using h_row)
    have indices : ({j | m ≤ j ∧ {i} ⊆ Iic j} : Finset (Fin N)) = Ici i := by grind
    rw [swap_Y, φ_Y, indices, ← sum_Ioi_add_eq_sum_Ici, mul_sum]
    -- For `j > i` the set `{j, i}` has two elements, which gives one more factor `1 - q⁻¹`.
    congr! 2 with j hj
    · rw [show #(insert j {i}) = 2 from card_pair (mem_Ioi.mp hj).ne']
      simp [q, tsub_tsub, add_comm]
      ring
    · simp [q, tsub_tsub, add_comm]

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

/-!
## Unramified sorted exponents on spherical vectors

The proof descends from `GL_N(𝒪)` to the Iwahori group through the parahoric groups
`New.blockParahoric (min m)`, using the vectors built in `New.exists_compactMean_and_swap_eq_sum`.
-/

section SphericalExponent

open _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Pi _root_.Finset.Pi _root_.GRHReadable.Function _root_.Function _root_.Pi.Function

/-- Let `p` lie in the parahoric subgroup `blockParahoric (min m)`, with column `m` in `𝔭` off the
diagonal, and let `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, for a uniformiser `ϖ`. Then
`b⁻¹ p b` lies in the parahoric subgroup `blockParahoric (update (min m) m N)`, whose row `m` lies
in `𝔭` off the diagonal. -/
lemma New.conj_diagGL_mulSingle_mem_blockParahoric {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {m : Fin N} {ϖ : Fˣ} (hϖ : v ϖ.val = exp (-1))
    {p : GL (Fin N) F} (hp : p ∈ blockParahoric (min (m : ℕ)))
    (hp_col : ∀ r ≠ m, v (p r m) < 1) :
    (diagGL (mulSingle m ϖ⁻¹))⁻¹ * p * diagGL (mulSingle m ϖ⁻¹) ∈
      blockParahoric (update (min (m : ℕ)) m N) := by
  -- `p` lies in the parahoric of the level function that is `min i m + 1` off `m` and `0` at `m`;
  -- conjugation by `b` multiplies row `m` by `ϖ` and divides column `m` by `ϖ`.
  let c : ℕ → ℕ := update (min (m : ℕ)) m N
  let c' : ℕ → ℕ := update (fun i : ℕ ↦ min i m + 1) m 0
  set d : Fin N → Fˣ := mulSingle m ϖ⁻¹ with hd
  have hp_level : p ∈ blockParahoric c' := by grind
  have h_log_le (a b : Fin N) : p a b = 0 ∨
      log (v (d b).val) + (if c b < c a then 1 else 0) ≤
        log (v (d a).val) + if c' b < c' a then 1 else 0 := by
    simp [c, c', hd, apply_ite (α := Fˣ), apply_ite v, apply_ite log, hϖ, mulSingle_apply,
      update_apply]
    lia
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hp_level, fun _ ↦ trivial⟩ h_log_le).left

/-- For an exponent `l` of character `torusChar θ`, a vector `z` fixed by the parahoric subgroup
`blockParahoric (update (min m) m N)` and `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, one has
`l ((m i) b z) = θ_i(ϖ)⁻¹ q ^ (N - 1 - i) l ((m i) z)`. Here `(m i)` is the permutation matrix
`permGL (Equiv.swap m i)` and `q` is the order of the residue field. -/
lemma New.IsExponent.apply_swap_diagGL_mulSingle {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) {m : Fin N} {z : ρ}
    (hz : z ∈ levelSpace ρ.ρ (blockParahoric (update (min (m : ℕ)) m N))) (i : Fin N) :
    l (ρ (permGL (Equiv.swap m i)) (ρ (diagGL (mulSingle m ϖ⁻¹)) z)) =
      (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) := by
  -- `(m i) b = diag (mulSingle i ϖ⁻¹) (m i)`, which `apply_monomial_translate` evaluates.
  set t : Fin N → Fˣ := mulSingle i ϖ⁻¹
  set σ : Perm (Fin N) := Equiv.swap m i
  have h_val_le (a b : Fin N) (h_lt : σ b < σ a) : v (t (σ b)).val ≤ v (t (σ a)).val ∨
      update (min (m : ℕ)) m N a ≤ update (min (m : ℕ)) m N b ∧
        v (t (σ b)).val ≤ v (t (σ a)).val * exp 1 := by
    simp +decide [t, σ, apply_ite, ite_apply, hϖ, mulSingle_apply, update_apply]
    grind
  have h_prod : permGL σ * diagGL (mulSingle m ϖ⁻¹) = diagGL t * permGL σ := by
    simp [t, σ, diagGL_mul_permGL, mulSingle_comp_equiv]
  have h_char : (torusChar θ t : ℂ) = (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val := by
    simp [t, hϖ, normAbsChar]
  rw [← Module.End.mul_apply, ← map_mul, h_prod, ← h_char]
  exact hl.apply_monomial_translate hϖ hz And.left σ h_val_le

/-- The descent step, for an exponent `(torusChar θ, l)` with `‖θ_i(ϖ)‖` non-increasing in `i`. Let
`l` be Iwahori-invariant and vanish on the averages over the parahoric `P = blockParahoric (min m)`,
and let `x` be fixed by the `p ∈ P` whose column `m` lies in `𝔭` off the diagonal. Write `(m i)` for
the permutation matrix `permGL (Equiv.swap m i)`. If `l ((m i) x) = 0` for all `i ≥ j` (where
`j : Fin (N + 1)`, so that `j = N` asks nothing), then `l x = 0`. -/
lemma New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_invariant : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, l (ρ k z) = l z) {m : Fin N}
    (h_mean_eq_zero : ∀ y : ρ, l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0)
    (j : Fin (N + 1)) (x : ρ)
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (h_swap : ∀ i : Fin N, j ≤ i.castSucc → l (ρ (permGL (Equiv.swap m i)) x) = 0) :
    l x = 0 := by
  -- Induction on `j`. Write `l_i = l ∘ (m i)`. From `x` one builds `x'` of the same kind, killed
  -- by one more `l_i`; then `l x' = 0` and `l x ≠ 0` force `θ_j(ϖ) = q θ_m(ϖ)`, against `hθ_anti`.
  induction j using Fin.induction generalizing x with
  | zero => simpa [← Perm.one_def] using h_swap m bot_le
  | succ j ih =>
    by_contra h_ne
    have hmj : m ≤ j :=
      le_of_not_gt fun h_lt ↦ h_ne (by simpa [← Perm.one_def] using h_swap m (by grind))
    -- Put `a i = (q - 1) q ^ i l_i x`. There are an average over `P` on which `l` is
    -- `∑_{i ≥ m} a i`, and a vector `z` fixed by the `p ∈ P` with row `m` in `𝔭` off the diagonal,
    -- with `l_i z = a i + (1 - 1 / q) ∑_{i' > i} a i'` for `i ≥ m`.
    set q : ℂ := ↑(Nat.card 𝓀[F]) with hq
    let a (i : Fin N) : ℂ := q ^ N * ((1 - q⁻¹) / q ^ i.rev.val) * l (ρ (permGL (Equiv.swap m i)) x)
    obtain ⟨y, z, hz, hy_sum, hz_sum⟩ :
        ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),
          l (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ i ≥ m, a i ∧
          ∀ i ≥ m, l (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ i' > i, a i' + a i :=
      exists_compactMean_and_swap_eq_sum hx h_invariant
    have hq_lt : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
    have hq_zero : q ≠ 0 := Nat.cast_ne_zero.mpr hq_lt.ne_bot
    have hq_one : q - 1 ≠ 0 := by simpa [hq, sub_eq_zero] using hq_lt.ne'
    let b : GL (Fin N) F := diagGL (mulSingle m ϖ⁻¹)
    have h_shift (i : Fin N) : l (ρ (permGL (Equiv.swap m i)) (ρ b z)) =
        (θ i ϖ).val⁻¹ * q ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) :=
      hl.apply_swap_diagGL_mulSingle hϖ hz i
    let x' : ρ := (θ j ϖ).val • ρ b z - q ^ N • (1 - q⁻¹) • x
    -- Conjugation by `b⁻¹` carries the group fixing `x` into the group fixing `z`.
    have hx' (p : GL (Fin N) F) (hp : p ∈ blockParahoric (min m))
        (hp_col : ∀ r ≠ m, v (p r m) < 1) : ρ p x' = x' := by
      simpa [x', b, hx p hp hp_col, Representation.inv_apply_eq_iff] using
        hz ⟨b⁻¹ * p * b, New.conj_diagGL_mulSingle_mem_blockParahoric hϖ hp hp_col⟩
    -- For `i ≥ j` the terms beyond `i` vanish; the two parts of `l_i x'` cancel if `i = j` and are
    -- both zero if `i > j`.
    have h_swap' (i : Fin N) (hi : j.castSucc ≤ i.castSucc) :
        l (ρ (permGL (Equiv.swap m i)) x') = 0 := by
      have h_beyond : ∑ i' > i, a i' = 0 :=
        sum_eq_zero fun i' hi' ↦ by simp [a, h_swap i' (by grind)]
      have hz_i : l (ρ (permGL (Equiv.swap m i)) z) = a i := by
        rw [hz_sum i (hmj.trans hi), h_beyond, mul_zero, zero_add]
      obtain rfl | h_lt : j = i ∨ j < i := j.eq_or_lt_of_le hi
      · simp [x', h_shift, hz_i, a, field]
      · simp [x', h_shift, hz_i, a, h_swap i h_lt]
    have hx'_zero :
        (θ j ϖ).val * l (ρ (permGL (Equiv.swap m m)) (ρ b z)) = q ^ N * ((1 - q⁻¹) * l x) := by
      simpa [x', sub_eq_zero, ← Perm.one_def] using ih x' hx' h_swap'
    -- By `h_mean_eq_zero` the terms beyond `m` add up to `-a m`, so `l z = a m / q`.
    have hz_m : l (ρ (permGL (Equiv.swap m m)) z) = a m / q := by
      rw [h_mean_eq_zero y, ← sum_Ioi_add_eq_sum_Ici, eq_comm, add_eq_zero_iff_eq_neg] at hy_sum
      rw [hz_sum m le_rfl, hy_sum]
      ring
    -- Both sides of `hx'_zero` are now multiples of `q ^ N * (1 - 1 / q) * l x ≠ 0`.
    have h_root : θ j ϖ = q * θ m ϖ := by
      rw [h_shift, hz_m] at hx'_zero
      simp only [a, swap_self, ← Perm.one_def, map_one, Module.End.one_apply] at hx'_zero
      field_simp at hx'_zero
      grind
    simpa [h_root, hq, hq_lt.not_ge] using hθ_anti hmj

/-- Let `l` be an exponent of the smooth representation `ρ` with character `torusChar θ`. That is,
`l` is `proIwahori`-invariant and `l (ρ t x) = ∏ i, θ i (t i) |t i| ^ (N - 1 - i) · l x` for
`proIwahori`-fixed `x` and dominant diagonal `t`. Assume all `θ i` are trivial on the units of `𝒪`
and `‖θ i ϖ‖` is non-increasing in `i` for the uniformiser `ϖ`. If `l` vanishes on the vectors fixed
by `GL_N(𝒪)`, then `l` is zero: a converse to the fact that spherical representations have a sorted
exponent of unramified characters.

This is a form, in terms of exponents, of one direction of the description of spherical
representations of `GL_N` in the Langlands–Zelevinsky classification: a nonzero sorted unramified
exponent forces a spherical vector. -/
lemma New.IsExponent.eq_zero_of_eq_zero_on_spherical {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} (hϖ : v ϖ.val = exp (-1))
    (hl : IsExponent ρ (torusChar θ) l)
    (hθ_unit : ∀ y : Fˣ, v y.val = 1 → ∀ i : Fin N, (θ i y).val = 1)
    (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_sph : ∀ y ∈ levelSpace ρ.ρ (intGL (Fin N) 𝒪[F]), l y = 0) :
    l x = 0 := by
  -- `l` is invariant under the Iwahori group `blockParahoric (min N)`: an element of it is a
  -- diagonal matrix of units times a pro-`p` Iwahori element, and `θ` is trivial on units.
  have h_invariant (k : GL (Fin N) F) (hk : k ∈ blockParahoric (min N)) (z : ρ) :
      l (ρ k z) = l z := by
    have hk_int : k ∈ intGL (Fin N) 𝒪[F] := (mem_blockParahoric.mp hk).left
    have h_val_diag (i : Fin N) : v (k i i) = 1 := by
      grind [exists_v_entry_eq_one_of_mem_intGL hk_int i, inv_mem hk, one_pos]
    have h_diag_ne (i : Fin N) : k i i ≠ 0 := fun h_zero ↦ by simpa [h_zero] using h_val_diag i
    let d (i : Fin N) : Fˣ := (Units.mk0 (k i i) (h_diag_ne i))⁻¹
    have h_dk_mem : diagGL d * k ∈ proIwahori := by
      simp_all [d, mem_intGL_iff_det, mem_proIwahori_iff_blockParahoric, mem_blockParahoric]
    -- `θ` is trivial on the unit entries of `d`, so `diagGL d` does not change the values of `l`
    have h_char_d : (torusChar θ d : ℂ) = 1 := by
      simp [d, torusChar, monoidHomMulEquiv, hθ_unit, h_val_diag, normAbsChar]
    calc l (ρ k z) = l (ρ (diagGL d) (ρ k z)) := by
          rw [hl.apply_diagGL_unit (by simp [d, h_val_diag]), h_char_d, one_mul]
      _ = l (ρ (diagGL d * k) z) := by rw [map_mul, Module.End.mul_apply]
      _ = l z := hl.apply_proIwahori _ h_dk_mem z
  -- By induction on `m`, `l` vanishes on the averages over each parahoric `blockParahoric (min m)`.
  have h_mean_eq_zero (m : Fin (N + 1)) (y : ρ) :
      l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0 := by
    induction m using Fin.induction generalizing y with
    | zero => simp_all [mem_blockParahoric]
    | succ m ih =>
      -- There is no `i ≥ N`, so at `j = N` the descent step assumes no vanishing. The `p` in
      -- `blockParahoric (min m)` with column `m` in `𝔭` off the diagonal lie in
      -- `blockParahoric (min (m + 1))`, so they fix the mean.
      refine hl.eq_zero_of_apply_permGL_swap_eq_zero hϖ hθ_anti h_invariant ih (.last N) _ ?_
        (by simp)
      grind [New.apply_compactMean]
  rw [← map_compactMean_of_const l fun k hk ↦ h_invariant k hk x]
  exact h_mean_eq_zero (Fin.last N) x

end SphericalExponent

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.IwahoriCompatibility
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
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

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let the eigenform `f` for the system `P` of Hecke polynomials be a pro-`p` Iwahori eigenvector
at `w` with eigencharacter `torusChar ξ`. If the `ξ i` are unramified and `‖ξ i ϖ‖` is antitone in
`i` for a uniformiser `ϖ`, then some eigenform for the same system `P` is spherical at `w` with
Hecke roots `ξ i ϖ` (`New.HasHeckePolyAt`). -/
lemma IsIwahoriEigen.exists_hasHeckePolyAt
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {ϖ : (LocField w)ˣ} (he : IsEigenform f.val P)
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    ∃ g : (stdSpace E n).forms κ,
      IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) := by
  -- `f` gives an exponent `(torusChar ξ, B u)` with `u` in the span of the translates of `f`, for
  -- an invariant scalar product `B`. The form is the mean `g` of `u` over `K = GL_N(𝒪_w)`: it is
  -- not zero by `IsExponent.eq_zero_of_eq_zero_on_spherical`, and Satake's formula
  -- `IsExponent.apply_partialHecke` gives its Hecke eigenvalues.
  let ρ : Rep.{0, 0, 0} ℂ (GL (Fin (card n)) (LocField w)) := localFormRep (stdSpace E n) κ hw
  obtain ⟨B, hB⟩ : ∃ B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ, IsUnitary ρ.ρ B := ⟨_, isUnitary_localFormRep⟩
  obtain ⟨u, hu_mem, hu_ne, hexp⟩ := hf_iwahori.exists_isExponent hB self_mem_cyclicSpan
  let K : Subgroup (GL (Fin (card n)) (LocField w)) := localIntGL (Fin (card n)) w
  let S : Submodule ℂ ρ := levelSpace ρ.ρ K
  let g : (stdSpace E n).forms κ := compactMean ρ.ρ K u
  have hg : g ∈ S := compactMean_mem_levelSpace u
  have B_g (y : ρ) (hy : y ∈ S) : B g y = B u y := by
    rw [hB.compactMean_adjoint, compactMean_eq_self y hy]
  have hg_ne : g ≠ 0 := fun hzero ↦ hu_ne <|
    hexp.eq_zero_of_eq_zero_on_spherical hϖ hunr hξ_antitone fun y hy ↦ by
      simp [← B_g y hy, hzero]
  -- The Hecke eigenvalues are `e_j (ξ i ϖ) / q ^ (j (j - 1) / 2)`, with `e_j` elementary symmetric.
  let roots : Multiset ℂ := List.ofFn fun i : Fin (card n) ↦ (ξ i ϖ).val
  let t (j : ℕ) : ℂ := roots.esymm j / w.q ^ j.choose 2
  refine ⟨g, he.of_mem_cyclicSpan (by simpa using compactMean_mem_cyclicSpan 1 hu_mem) hg_ne,
    hasHeckePolyAt_iff_localFormRep.mpr ⟨hg, t, ?_, fun j ↦ ?_⟩⟩
  · -- Vieta's formula
    rw [show ∏ i : Fin (card n), (X - C (ξ i ϖ).val) = (roots.map (X - C ·)).prod by
      simp [roots, List.map_ofFn, Fin.prod_ofFn, Function.comp_def],
      Multiset.prod_X_sub_X_eq_sum_esymm]
    simp [roots, t, heckePoly, mul_div_cancel₀, mul_assoc]
  -- Let `T` be the `j`-th Hecke operator and `T'` its adjoint, which commutes with `T` on spherical
  -- vectors. Satake's formula says that `B g (T y) = t j * B g y` for spherical `y`.
  let T : Module.End ℂ ρ := heckeGL ρ.ρ j
  let c : GL (Fin (card n)) (LocField w) → ℂ := (basicDoubleCoset (Fin (card n)) w j).indicator 1
  let T' : Module.End ℂ ρ := heckeFun ρ.ρ K fun a ↦ starRingEnd ℂ (c a⁻¹)
  have hbi : IsHeckeFunction K c := isHeckeFunction_basicDoubleCoset j
  have hbi' : IsHeckeFunction K _ := (hbi.heckeFun_adjoint B hg hB.2 hg).1
  have adjoint (y : ρ) (hy : y ∈ S) : B (T g) y = B g (T' y) :=
    (hbi.heckeFun_adjoint B hg hB.2 hy).2
  have satake (y : ρ) (hy : y ∈ S) : B g (T y) = t j * B g y := by
    rw [B_g (T y) (hbi.heckeFun_mem hy), B_g y hy,
      show T = partialHecke ρ.ρ 0 j from partialHecke_zero_eq_heckeGL.symm]
    exact hexp.apply_partialHecke hϖ hy bot_le j
  have normal : B (T g) (T g) = t j * B (T g) g := by
    rw [adjoint (T g) (hbi.heckeFun_mem hg), adjoint _ hg, ← satake (T' g) (hbi'.heckeFun_mem hg)]
    exact congrArg _ (hbi.heckeFun_comm hbi' hg).symm
  -- Hence `T g - t j • g` is orthogonal to `T g` and to `g`, so to itself.
  by_contra hne
  refine (hB.1 _ (sub_ne_zero.mpr hne)).ne' ?_
  change B (T g - t j • g) (T g - t j • g) = 0
  simp [normal, satake g hg]

variable [Nonempty n] [WeilData E]

/-- The unramified case of `New.GaloisRep.Attached.local_global_of_eigencharacter`. Let `r` be
attached to the Hecke polynomials `P` of the eigenform `f` on the standard space over the CM field
`E`, where `f` is a pro-`p` Iwahori eigenvector at the split place `w` for `torusChar ξ`, each `ξ i`
is trivial on units, and `‖ξ i ϖ‖` is antitone in `i` for a uniformiser `ϖ`. If `A` lies above `w`
and `s⁻¹` is a Frobenius at `A`, then `r` is of finite type at `A` (trivial on inertia near `1` if
`ℓ` is a unit at `A`, and potentially crystalline), its Hodge–Tate jumps at `A` are
`jumps κ (card n)`, and `∏ i, (X - ιℓ (ξ i ϖ))` kills `r(s)` at `A` in the sense of
`New.GaloisRep.PolyKillsAt`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter_of_unramified_oai
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) {s : Gal(Ω/E)} (hs_frob : IsFrob A w.q s⁻¹)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s (∏ i : Fin (card n), (X - C (ιℓ (ξ i ϖ)))) := by
  -- By `sphericalCompat_std` at a spherical form `g` for `P`, `r` is unramified or crystalline at
  -- `A`, has the jumps of `κ`, and the Hecke polynomial kills `s`.
  obtain ⟨g, hg, hgw⟩ : ∃ g : (stdSpace E n).forms κ, IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) :=
    hf_iwahori.exists_hasHeckePolyAt he hϖ hunr hξ_antitone
  obtain ⟨hgood, hjump, hpoly⟩ : IsCompatibleAt g.val (card n) w r A :=
    (sphericalCompat_std w g.2 hg).2 hr hgw.1 A hA
  refine ⟨(isGoodAt_iff.1 hgood).1, hjump, ?_⟩
  simpa [Polynomial.map_prod] using hpoly hw _ hgw s hs_frob

end New

/-!
## Frobenius and inertia for parahoric types

At a finite place `w ≠ w̄` of `E` not above `ℓ`, the action of `GL_N(E_w)`, with `N` the cardinality
of `n`, on a form `y` of an isotypic space `x` (`New.Patching.localFormRep`) is compared with the
Galois representation `x.galRep` attached to `x`. A place `A` of the algebraic closure above `w` is
fixed. `New.proIwahori` is the pro-`p` Iwahori subgroup and `ιℓ : ℂ ≃+* ℚ̄_ℓ`.
-/
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.GaloisRep.Attached.local_global_of_eigencharacter_of_unramified_oai := @GRHReadable.New.GaloisRep.Attached.local_global_of_eigencharacter_of_unramified_oai
