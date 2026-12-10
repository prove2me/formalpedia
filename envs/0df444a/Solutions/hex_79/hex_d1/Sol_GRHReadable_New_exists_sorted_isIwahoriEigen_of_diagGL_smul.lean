-- Prove2me | solution 1 for GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:29:18.05641+00:00
-- url     : https://prove2.me/submissions/a357becf-0e04-44f1-a818-e3d2185578f1

import Mathlib
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_fa.hex_13.Def_GRHReadableT090

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.ClassSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instIsSmoothRepSubtypeMemSubmoduleComplexSmoothVectorsSmoothVectorRep _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

omit [LinearOrder n] in
/-- A diagonal matrix whose diagonal entries have valuation `1` lies in `GL_n(𝒪)`. -/
lemma diagGL_mem_intGL (ht_unit : ∀ i : n, v (t i : F) = 1) : diagGL t ∈ intGL n 𝒪[F] := by
  aesop (add simp [mem_intGL_iff_det, diagonal_apply])

/-! ### Decompositions -/

/-! ### Conjugation by the torus and the operators `U_t` -/

end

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
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SortedExponents
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- If `j` is the successor of `i` in `Fin n`, then `i.rev` is the successor of `j.rev`. -/
theorem _root_.GRHReadable.Fin.rev_val_eq_rev_val_add_one_of_covBy {n : ℕ} {i j : Fin n} (h : i ⋖ j) :
    i.rev.val = j.rev.val + 1 := by
  have h_succ : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
  rw [Fin.val_rev, Fin.val_rev]
  omega

/-- Exchanging two neighbouring components of `θ` in `torusChar θ` amounts to exchanging the entries
of the argument, up to the factor `normAbsChar (t i / t j)`. Here `normAbsChar` is the absolute
value `|·|` whose powers occur in `torusChar θ t = ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)`. -/
lemma torusChar_comp_swap [CompactSpace 𝒪[F]]
    (θ : Fin N → Fˣ →* ℂˣ) {i j : Fin N} (hcov : i ⋖ j) (t : Fin N → Fˣ) :
    torusChar (θ ∘ Equiv.swap i j) t =
      torusChar θ (t ∘ Equiv.swap i j) * normAbsChar (t i / t j) := by
  have hrev : i.rev.val = j.rev.val + 1 := Fin.rev_val_eq_rev_val_add_one_of_covBy hcov
  -- Both sides are characters of `t`, so it is enough to compare them on each `mulSingle a u`.
  -- The powers of `normAbsChar` in `torusChar` at `i` and `j` differ by one (`hrev`).
  ext
  induction t using mulSingle_induction with
  | one => simp
  | mul f g hf hg => simp [mul_comp, field, hf, hg]
  | mulSingle a u =>
    simp [field, mulSingle_comp_equiv, mulSingle_apply]
    grind [val_one, hcov.ne]

/-- A transvection moves past a diagonal matrix with its entry rescaled; if the rescaled
transvection lies in `proIwahori`, it is absorbed by the mean. -/
lemma transvectionGL_apply_diagGL_compactMean [CompactSpace 𝒪[F]]
    {a b : Fin N} {t : Fin N → Fˣ} {c : F} {z : ρ} {h : a ≠ b}
    (hc : transvectionGL h ((t b).val / (t a).val * c) ∈ proIwahori) :
    ρ (transvectionGL h c) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)) =
      ρ (diagGL t) (compactMean ρ.ρ proIwahori z) := by
  have h_comm : transvectionGL h c * diagGL t = diagGL t * transvectionGL h (t b / t a * c) := by
    ext
    simp [transvection, Matrix.one_apply]
    grind [ne_zero]
  rw [← Module.End.mul_apply, ← map_mul ρ.ρ, h_comm]
  simp [hc]

/-- After the exchange of two neighbours `i`, `j`, an exponent still satisfies its defining
identity, for the exchanged character, at the dominant `t` with `t i / t j` of order at most `1`. -/
lemma IsExponent.apply_permGL_swap_diagGL_compactMean [CompactSpace 𝒪[F]] {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l)
    (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus)
    (ht₁ : log (v (t j / t i).val) ≤ 1) (z : ρ) :
    l (ρ (permGL (Equiv.swap i j)) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z))) =
      ξ (t ∘ Equiv.swap i j) * l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by
  refine .trans ?_ (hl.apply_monomial_translate hϖ (compactMean_mem_levelSpace z)
    mem_proIwahori_iff_blockParahoric.mpr (swap i j) ?_)
  · -- `ρ (swap i j) ρ (diagGL t)` is `ρ (diagGL (t ∘ swap i j)) ρ (swap i j)`
    simp [diagGL_mul_permGL, Function.comp_def]
  · -- the order condition of `IsExponent.apply_monomial_translate` for `σ = swap i j`: only the
    -- pair `(i, j)` is reversed, and there the orders differ by at most one (`ht₁`)
    simp_all [dominantTorus, log_le_iff_le_exp, Monotone]
    grind

/-- For a uniformiser `ϖ`, `stepTorus ϖ j` is dominant: the order of its entries drops by one
from `j - 1` to `j` and nowhere else. -/
private lemma stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) (j : Fin N) :
    stepTorus ϖ j ∈ dominantTorus := by
  simp +decide [dominantTorus, stepTorus, apply_ite, ite_apply, hϖ, Monotone]
  omega

omit [Valued F ℤᵐ⁰] in
/-- For `i < j`, exchanging the entries `i` and `j` of `stepTorus ϖ j` moves one factor `ϖ`
from the index `i` to the index `j`. -/
private lemma stepTorus_comp_swap {i j : Fin N} (hij : i < j) :
    stepTorus ϖ j ∘ Equiv.swap i j = stepTorus ϖ j * mulSingle j ϖ * mulSingle i ϖ⁻¹ := by
  ext
  simp [stepTorus, mulSingle_apply]
  grind

/-- Let `ϖ` be a uniformiser, `j = i + 1`, and `t` dominant with `v (t i) < v (t j)`. Then
`t / stepTorus ϖ j` is still dominant. -/
private lemma div_stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) {i j : Fin N}
    (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) (h_lt : v (t i).val < v (t j).val) :
    t / stepTorus ϖ j ∈ dominantTorus := by
  -- In terms of the integers `log (v (t a))`: adding `1` to the entries before `j` keeps them
  -- monotone.
  simp [dominantTorus, stepTorus, ← log_le_log, ← log_lt_log, apply_ite, hϖ, Monotone]
    at ht h_lt hcov ⊢
  have h_from_j (b : Fin N) (hb : j ≤ b) : (v (t j).val).log ≤ (v (t b).val).log := ht hb
  have h_to_i (a : Fin N) (ha : a ≤ i) : (v (t a).val).log ≤ (v (t i).val).log := ht ha
  grind

variable [CompactSpace 𝒪[F]]

/-- Let `l` be an exponent and `j = i + 1`. On a vector `z` fixed by the transvections `1 + a E_ij`
with `a` integral, the form `l ∘ ρ (swap i j)` does not see the mean over `New.proIwahori`. -/
private lemma IsExponent.apply_permGL_swap_compactMean_of_forall_transvectionGL
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l) {i j : Fin N} (hcov : i ⋖ j) {z : ρ}
    (hz : ∀ a : F, v a ≤ 1 → ρ (transvectionGL hcov.ne a) z = z) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) =
      l (ρ (permGL (Equiv.swap i j)) z) := by
  -- Each `k ∈ proIwahori` is, up to a transvection that fixes `z`, conjugated into
  -- `proIwahori` by the swap.
  refine map_compactMean_of_factor hl.apply_proIwahori fun k hk ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : 𝒪[F], MulAut.conj (permGL (Equiv.swap i j))
      (k * transvectionGL hcov.ne c.val) ∈ proIwahori := exists_swap_conj_mem_proIwahori hcov hk
  have h_fix : ρ ((k * transvectionGL hcov.ne c.val)⁻¹ * k) z = z := by
    simp [hz _ c.prop, Representation.inv_apply_eq_iff]
  exact ⟨_, hc, h_fix⟩

/-- The quadratic relation at the vector `U_w z`, for `w = stepTorus ϖ j` and `j = i + 1`. Here
`U_w` is the mean over `New.proIwahori` followed by `ρ (diagGL w)`, and `q` is the order of the
residue field. Let `l` be an exponent for `ξ` that takes the value `κ` at the translates of `U_w z`
by the diagonal `d` with `-u⁻¹` at `i`, `u` at `j` and `1` elsewhere, for units `u`. Then
`q l (s (mean of U_w z)) = ξ (w ∘ swap i j) l (s (mean of z)) + (q - 1) κ`, with `s = ρ (swap i j)`.
-/
private lemma IsExponent.quadratic_relation_stepTorus {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) (z : ρ) (κ : ℂ)
    (hκ : ∀ u : Fˣ, v u.val = 1 → letI d := mulSingle i (-u⁻¹) * mulSingle j u
      (∀ a : Fin N, v (d a).val = 1) →
        l (ρ (diagGL d) (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z))) = κ) :
    Nat.card 𝓀[F] • l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z)))) =
      ξ (stepTorus ϖ j ∘ Equiv.swap i j) *
          l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) +
        (Nat.card 𝓀[F] - 1) • κ := by
  have hij : i < j := hcov.lt
  -- The order of `w i / w j` is `1`, so `IsExponent.apply_permGL_swap_diagGL_compactMean` turns the
  -- first term on the right into `l (s (U_w z))`.
  have h_order : log (v (stepTorus ϖ j j / stepTorus ϖ j i).val) ≤ 1 := by
    simp [stepTorus, hij, hϖ]
  rw [← hl.apply_permGL_swap_diagGL_compactMean hϖ hcov (stepTorus_mem_dominantTorus hϖ j) h_order
    z]
  -- The transvections `1 + c E_ji` with `c` integral fix `U_w z`.
  have h_fix (c : F) (hc : v c ≤ 1) :
      ρ (transvectionGL hcov.ne' c) (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z)) =
        ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z) := by
    -- the rescaled entry is `ϖ c`, of valuation less than `1`
    have h_small : v ((stepTorus ϖ j i).val / (stepTorus ϖ j j).val * c) < 1 := by
      have h_lt : exp (-1 : ℤ) * v c < 1 :=
        (mul_le_of_le_one_right' hc).trans_lt (exp_lt_exp.2 neg_one_lt_zero)
      simpa [stepTorus, hij, hϖ] using h_lt
    exact transvectionGL_apply_diagGL_compactMean
      (transvectionGL_mem_proIwahori hcov.ne' (.inl h_small))
  exact quadratic_relation hcov κ hl.apply_proIwahori h_fix fun u hu ↦
    hκ u hu (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu)

/-- Let `l` be an exponent for `torusChar θ`, let `j = i + 1` and let `z` lie in the kernel of
`l`. Then the form `l ∘ ρ (swap i j) ∘ (mean over New.proIwahori)` is an eigenform at `z` of
the operator `U_t` (the mean followed by `ρ (diagGL t)`) for dominant `t`, with the exchanged
character `torusChar (θ ∘ swap i j)`. -/
private lemma IsExponent.swap_compactMean_apply_diagGL_of_apply_eq_zero
    (hl : IsExponent ρ (torusChar θ) l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j)
    {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) {z : ρ} (hz : l z = 0) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)))) =
      torusChar (θ ∘ Equiv.swap i j) t *
        l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by
  -- Induction on the order of `t i / t j`. At order `0` the mean drops out; each step splits off
  -- one factor `w = stepTorus ϖ j`, for which the quadratic relation gives the eigenvalue.
  have hij : i < j := hcov.lt
  let l_mean : ρ →ₗ[ℂ] ℂ := l ∘ₗ ρ (permGL (Equiv.swap i j)) ∘ₗ compactMean ρ.ρ proIwahori
  let U (t : Fin N → Fˣ) : Module.End ℂ ρ := ρ (diagGL t) * compactMean ρ.ρ proIwahori
  let w : Fin N → Fˣ := stepTorus ϖ j
  have hw : w ∈ dominantTorus := stepTorus_mem_dominantTorus hϖ j
  show l_mean (U t z) = torusChar (θ ∘ Equiv.swap i j) t * l_mean z
  induction h_gap : (v (t j / t i).val).log.toNat generalizing t z with
  | zero =>
    -- Order `0`: `t i` and `t j` have the same valuation, so the transvections at `(i, j)` fix
    -- `U_t z` and the mean drops out.
    have h_v_eq : v (t i).val = v (t j).val := by simpa [(ht hij.le).ge_iff_eq] using h_gap
    have h_fix (c : F) (hc : v c ≤ 1) : ρ (transvectionGL hcov.ne c) (U t z) = U t z :=
      transvectionGL_apply_diagGL_compactMean
        (by simp [h_v_eq, hc, hij, transvectionGL_mem_proIwahori])
    calc l_mean (U t z) = l (ρ (permGL (Equiv.swap i j)) (U t z)) :=
          hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov h_fix
      _ = torusChar θ (t ∘ Equiv.swap i j) * l_mean z :=
          hl.apply_permGL_swap_diagGL_compactMean hϖ hcov ht (by simp [h_v_eq]) z
      _ = _ := by simp [torusChar_comp_swap θ hcov t, normAbsChar, h_v_eq]
  | succ m ih =>
    -- Split off one factor `w`: `t / w` is still dominant, and the order drops by one.
    have h_log : log (v (t j).val) - log (v (t i).val) = m + 1 := by
      rw [← log_div (by simp) (by simp), ← map_div₀, ← val_div_eq_div_val]
      omega
    have htw : t / w ∈ dominantTorus := div_stepTorus_mem_dominantTorus hϖ hcov ht <|
      (log_lt_log (by simp) (by simp)).mp (by omega)
    have h_gap' : (v ((t / w) j / (t / w) i).val).log.toNat = m := by
      simp [w, stepTorus, hϖ, hij]
      omega
    have hl_Uw : l (U w z) = 0 := by simp [U, hl hw, hz]
    have h_eig_w : l_mean (U w z) = torusChar (θ ∘ Equiv.swap i j) w * l_mean z := by
      -- the quadratic relation with `κ = 0`: `l` vanishes at the diagonal translates of `U_w z`
      have h_quad : Nat.card 𝓀[F] • l_mean (U w z) =
          torusChar θ (w ∘ Equiv.swap i j) * l_mean z + (Nat.card 𝓀[F] - 1) • 0 :=
        hl.quadratic_relation_stepTorus hϖ hcov z 0 fun u _ hd ↦
          (hl.apply_diagGL_unit hd (U w z)).trans (by rw [hl_Uw, mul_zero])
      simpa [torusChar_comp_swap θ hcov w, w, stepTorus, field, hϖ, hij, eq_div_iff, NeZero.ne,
        mul_comm, normAbsChar] using h_quad
    -- `U_t` is `U_{t / w}` after `U_w`
    calc l_mean (U t z) = l_mean (U (t / w) (U w z)) := by
          simp only [l_mean, U, LinearMap.comp_apply, Module.End.mul_apply, div_mul_cancel,
            compactMean_diagGL_compactMean_diagGL htw hw (compactMean_mem_levelSpace z)]
      _ = torusChar (θ ∘ Equiv.swap i j) (t / w) * l_mean (U w z) := ih htw hl_Uw h_gap'
      _ = torusChar (θ ∘ Equiv.swap i j) t * l_mean z := by simp [h_eig_w, field]

/-- Let `l` be an exponent for `ξ`, and let each integral diagonal matrix `diagGL t` act on `x` by
the scalar `τ t`. For an index `b`, a unit `ε` and a permutation `σ'`, either `ξ` at `mulSingle b ε`
equals `τ` at `mulSingle (σ' b) ε`, or `l` vanishes at `ρ (permGL σ'⁻¹) x`. -/
private lemma IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (b : Fin N) {ε : Fˣ} (hε : v ε.val = 1) (σ' : Perm (Fin N)) :
    (ξ (mulSingle b ε) : ℂ) = τ (mulSingle (σ' b) ε) ∨ l (ρ (permGL σ'⁻¹) x) = 0 := by
  -- Move the diagonal unit past `permGL σ'⁻¹`; compare `IsExponent.apply_diagGL_unit` with `hτ`.
  have h_comm : l (ρ (diagGL (mulSingle b ε) * permGL σ'⁻¹) x) =
      l (ρ (permGL σ'⁻¹ * diagGL (mulSingle b ε ∘ ⇑σ'⁻¹)) x) := by rw [diagGL_mul_permGL]
  simpa [apply_ite, hl.apply_diagGL_unit, hε, hτ, mulSingle_apply, mulSingle_comp_equiv,
    diagGL_mem_intGL] using h_comm

/-- Let `l` be an exponent for `ξ`, let `j = i + 1`, let `x` be fixed by `New.proIwahori`, and put
`y = ρ (permGL (σ * swap i j)⁻¹) x`. If `l` vanishes at `y` but not at `ρ (swap i j) y`, then
`l ∘ ρ (swap i j)` does not vanish at the mean of `y` over `New.proIwahori`. -/
private lemma IsExponent.apply_permGL_swap_compactMean_ne_zero {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hx : x ∈ levelSpace ρ.ρ proIwahori) {σ : Perm (Fin N)}
    {i j : Fin N} (hcov : i ⋖ j) (hl_y : l (ρ (permGL (σ * Equiv.swap i j)⁻¹) x) = 0)
    (hl_swap_y : l (ρ (permGL (Equiv.swap i j)) (ρ (permGL (σ * Equiv.swap i j)⁻¹) x)) ≠ 0) :
    l (ρ (permGL (Equiv.swap i j))
      (compactMean ρ.ρ proIwahori (ρ (permGL (σ * Equiv.swap i j)⁻¹) x))) ≠ 0 := by
  -- If `σ * swap i j` keeps `i` before `j`, the transvections at `(i, j)` fix `y` and the mean
  -- drops out. Otherwise the quadratic relation, with `κ = 0` by `hl_y`, gives
  -- `q l (s (mean of y)) = l (s y)` with `s = ρ (swap i j)`.
  set y : ρ := ρ (permGL (σ * Equiv.swap i j)⁻¹) x
  obtain h_lt | h_gt := ((σ * Equiv.swap i j).injective.ne hcov.ne).lt_or_gt
  · rwa [hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov
      (transvectionGL_apply_permGL_inv hx h_lt)]
  · have h_diag (u : Fˣ) (hu : v u.val = 1) :
        l (ρ (diagGL (mulSingle i (-u⁻¹) * mulSingle j u)) y) = 0 := by
      rw [hl.apply_diagGL_unit (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu), hl_y, mul_zero]
    have h_quad : Nat.card 𝓀[F] • l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori y)) =
        l (ρ (permGL (Equiv.swap i j)) y) + (Nat.card 𝓀[F] - 1) • (0 : ℂ) :=
      quadratic_relation hcov 0 hl.apply_proIwahori (transvectionGL_apply_permGL_inv hx h_gt) h_diag
    have h_rhs_ne : l (ρ (permGL (Equiv.swap i j)) y) + (Nat.card 𝓀[F] - 1) • (0 : ℂ) ≠ 0 := by
      simpa using hl_swap_y
    exact right_ne_zero_of_smul (h_quad.trans_ne h_rhs_ne)

attribute [local simp] WithZero.exp_neg

/-- Sorting an exponent. Let `ϖ` be a uniformiser, let `x` be fixed by `New.proIwahori` (`hx`), let
the integral torus act on `x` by `τ` (`hτ`), and let every permutation matrix whose permutation
preserves `τ` on units act on `x` by a scalar (`hP`). Let `l` be an exponent for `torusChar θ` with
`l x ≠ 0`. Here an exponent (`IsExponent`) for `ξ` is a form with
`l (ρ t (mean of y over I₁)) = ξ t * l y` for dominant diagonal `t`, and `torusChar θ t = ∏ i, θ i
(t i) * |t i| ^ (N - 1 - i)`. Then there is a permutation `σ` such that (a) some exponent for
`torusChar (θ ∘ σ)` is nonzero at `ρ (permGL σ⁻¹) x`, and (b) `‖θ (σ i) ϖ‖` does not increase in
`i`.

A special case of the Bernstein–Zelevinsky results on cuspidal exponents: a torus exponent nonzero
on a pro-p-Iwahori-fixed vector with a type can be permuted so that |θ_i(ϖ)| is non-increasing. -/
lemma IsExponent.exists_sorted (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    (hl : IsExponent ρ (torusChar θ) l) (hlx : l x ≠ 0) :
    ∃ σ : Perm (Fin N),
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar (θ ∘ σ)) l ∧ l (ρ (permGL σ⁻¹) x) ≠ 0) ∧
      Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) := by
  -- By bubble sort (`exists_antitone_of_swap`) it is enough to exchange two neighbours `i` and
  -- `j = i + 1` whose roots are out of order. Let `s` be `l` after the exchange and `S` its mean.
  -- On the kernel of `l`, `S` is an eigenform for the exchanged character, so `S ∘ (U w - ξ w)`
  -- is an exponent for it; were it zero at the permuted vector `y`, the roots would be in order.
  refine exists_antitone_of_swap _ _ ⟨1, l, hl, by simpa⟩ ?_
  rintro σ i j hcov hf ⟨l, hl, hl_ne⟩
  have hij : i < j := hcov.lt
  have hne : i ≠ j := hcov.ne
  have hrev : i.rev.val = j.rev.val + 1 := Fin.rev_val_eq_rev_val_add_one_of_covBy hcov
  let π : Perm (Fin N) := σ * swap i j
  set y : ρ := ρ (permGL π⁻¹) x
  set ξ : (Fin N → Fˣ) →* ℂˣ := torusChar (θ ∘ σ)
  have χ_eq (t : Fin N → Fˣ) : torusChar (θ ∘ π) t = ξ (t ∘ swap i j) * normAbsChar (t i / t j) :=
    torusChar_comp_swap (θ ∘ σ) hcov t
  let s : ρ →ₗ[ℂ] ℂ := l ∘ₗ ρ (permGL (swap i j))
  -- (`swap_inv` is kept out so that `(swap i j)⁻¹` cancels against `swap i j`)
  have hsy : s y ≠ 0 := by simpa [y, π, s, -swap_inv]
  let S : ρ →ₗ[ℂ] ℂ := s ∘ₗ compactMean ρ.ρ proIwahori
  -- `U t` takes the mean first and then applies `ρ (diagGL t)`, as in `IsExponent`
  let U (t : Fin N → Fˣ) : Module.End ℂ ρ := ρ (diagGL t) * compactMean ρ.ρ proIwahori
  -- the dominant element whose order drops by one from `i` to `j` and nowhere else
  let w : Fin N → Fˣ := stepTorus ϖ j
  have hw : w ∈ dominantTorus := stepTorus_mem_dominantTorus hϖ j
  have w_swap : w ∘ swap i j = w * mulSingle j ϖ * mulSingle i ϖ⁻¹ := stepTorus_comp_swap hij
  -- The mean drops out on vectors fixed by the transvections at `(i, j)`.
  have S_eq {z : ρ} (hz : ∀ a : F, v a ≤ 1 → ρ (transvectionGL hne a) z = z) : S z = s z :=
    hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov hz
  -- On the kernel of `l`, `S` is an eigenform for `torusChar (θ ∘ π)`.
  have S_U (t : Fin N → Fˣ) (ht : t ∈ dominantTorus) (z : ρ) (hz : l z = 0) :
      S (U t z) = torusChar (θ ∘ π) t * S z :=
    hl.swap_compactMean_apply_diagGL_of_apply_eq_zero hϖ hcov ht hz
  let q : ℕ := Nat.card 𝓀[F]
  refine ⟨S ∘ₗ (U w - (ξ w : ℂ) • 1), fun d hd z ↦ ?_, fun h_zero ↦ ?_⟩
  · -- `U w - ξ w` maps every vector into the kernel of `l`
    have h_ker : l ((U w - (ξ w : ℂ) • 1) z) = 0 := by simp [U, hl hw]
    refine .trans ?_ (S_U d hd _ h_ker)
    simp [S, U, compactMean_diagGL_compactMean_diagGL, mul_comm, hd, hw]
  replace h_zero : S (U w y) = ξ w * S y := by simpa [sub_eq_zero] using h_zero
  -- The exchange of `σ i` and `σ j` preserves `τ` on units, so it acts on `x` by a scalar (`hP`):
  -- otherwise `l y = 0`, and the two roots would be equal.
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ρ (permGL (swap (σ i) (σ j))) x = c • x := by
    refine hP _ fun a ε hε ↦ by_contra fun hτ_ne ↦ ?_
    -- `ξ` agrees with `τ` moved along `σ`, as `l` is nonzero there, hence not along `π`
    have hξ : ξ (mulSingle (σ⁻¹ a) ε) = τ (mulSingle a ε) := by
      simpa using
        (hl.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero hτ (σ⁻¹ a) hε σ).resolve_right hl_ne
    have hly : l y = 0 :=
      (hl.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero hτ (σ⁻¹ a) hε π).resolve_left <| by
        rw [hξ]
        simpa [π, mul_swap_eq_swap_mul] using hτ_ne
    have hSy : S y ≠ 0 := hl.apply_permGL_swap_compactMean_ne_zero hx hcov hly hsy
    -- `S_U` and `h_zero` both evaluate `S (U w y)`
    have h_eq : (θ (σ j) ϖ : ℂ) = θ (σ i) ϖ := by
      -- (`Fin.val_rev` is kept out so that `hrev` applies to `i.rev`)
      simpa [χ_eq, ξ, w, w_swap, stepTorus, hϖ, hij, hrev, hSy, field, pow_succ, mul_assoc,
        NeZero.ne, -Fin.val_rev] using (S_U w hw y hly).symm.trans h_zero
    simp [h_eq] at hf
  -- Hence `y` is also a multiple of `ρ (permGL σ⁻¹) x`, so both transvections at `i`, `j` fix it.
  have tv_y {a b : Fin N} (hab : σ a < σ b ∨ π a < π b) (h : a ≠ b) (d : F) (hd : v d ≤ 1) :
      ρ (transvectionGL h d) y = y := by
    obtain hab | hab := hab
    · -- (`map_inv` is kept out so that `ρ (permGL σ⁻¹)` stays in the form of the lemma)
      simp [y, π, mul_swap_eq_swap_mul σ, -map_inv, transvectionGL_apply_permGL_inv hx hab, hc, hd]
    · exact transvectionGL_apply_permGL_inv hx hab d hd
  -- By `swap_mul_transvectionGL`, `l (ρ d (U w y)) = ξ w * s y` for the torus elements `d` of the
  -- quadratic relation.
  have hκ : ∀ u : Fˣ, v u.val = 1 → letI d := mulSingle i (-u⁻¹) * mulSingle j u
      (∀ a : Fin N, v (d a).val = 1) → l (ρ (diagGL d) (U w y)) = ξ w * s y := fun u hu hd ↦ by
    have h_fact : l (ρ (permGL (swap i j) * transvectionGL hne u.val) y) =
        l (ρ (transvectionGL hne u.val⁻¹ * diagGL (mulSingle i (-u⁻¹) * mulSingle j u) *
          transvectionGL hne.symm u.val⁻¹) y) := by rw [swap_mul_transvectionGL]
    simpa [hl.apply_diagGL_unit, apply_ite, U, s, hl hw, field, π, hne.symm, hl.apply_proIwahori,
      hu, hd, tv_y, hij, hne, mulSingle_apply, transvectionGL_mem_proIwahori] using h_fact.symm
  have h_quad : q • S (U w y) = ξ (w ∘ swap i j) * S y + (q - 1) • (ξ w * s y) :=
    hl.quadratic_relation_stepTorus hϖ hcov y (ξ w * s y) hκ
  -- With `h_zero` this reads `q * a = q * b + (q - 1) * a` for the roots `a` at `i` and `b` at `j`
  -- up to a common factor, so `a = q * b`, against `‖a‖ < ‖b‖`.
  have h_root : (θ (σ i) ϖ : ℂ) = q * θ (σ j) ϖ := by
    -- (`Fin.val_rev` is kept out so that `hrev` applies to `i.rev`)
    simpa [S_eq (tv_y _ hne), hne, h_zero, χ_eq, w_swap, w, stepTorus, hij, hrev, hsy, π, ξ, q, hϖ,
      field, pow_succ, ← sub_eq_iff_eq_add, -Fin.val_rev, normAbsChar] using h_quad
  simp [NeZero.ne, h_root, q] at hf

/-- Let `x` be fixed by `New.proIwahori`, let `l` be an exponent for `torusChar θ` that vanishes at
every permuted vector `ρ (permGL σ) x`, and let `s` be strictly dominant. Then for every `z` in the
span of the translates of `x`, `l` vanishes at `ρ (diagGL (s ^ n)) z` for all large `n`. -/
private lemma IsExponent.eventually_apply_diagGL_pow_eq_zero (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori) {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val)
    (h_perm : ∀ σ : Perm (Fin N), l (ρ (permGL σ) x) = 0) {z : ρ} (hz : z ∈ cyclicSpan ρ.ρ x) :
    ∀ᶠ n : ℕ in Filter.atTop, l (ρ (diagGL (s ^ n)) z) = 0 := by
  induction hz using span_induction with
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with n h₁n h₂n using by rw [map_add, map_add, h₁n, h₂n, add_zero]
  | smul a z _ h => filter_upwards [h] with n hn using by rw [map_smul, map_smul, hn, smul_zero]
  | mem z hz_mem =>
    -- Write `g = u t σ k` with `u` unitriangular and `k ∈ proIwahori`. For large `n`, `s ^ n`
    -- conjugates `u` into `proIwahori` and `s ^ n * t` is dominant.
    obtain ⟨g, rfl⟩ := hz_mem
    obtain ⟨u, hu, ⟨t, σ, hk⟩, -⟩ := exists_iwasawa_bruhat g
    have iwasawa : ρ g x = ρ u (ρ (diagGL t) (ρ (permGL σ) x)) := by
      simpa [Representation.inv_apply_eq_iff] using hx ⟨_, hk⟩
    filter_upwards [eventually_v_mul_pow_le_one hs u,
      eventually_pow_mul_mem_dominantTorus hs t] with n h_small h_dom
    have conj_mem : MulAut.conj (diagGL (s ^ n)) u ∈ proIwahori := by
      -- (`map_pow` is kept out here and below: it would turn `diagGL (s ^ n)` into a power of
      -- operators, a form that the lemmas used are not stated for)
      simp_all [mem_proIwahori_iff_of_unitriangular, diagGL, field, -map_pow, Matrix.one_apply]
    calc l (ρ (diagGL (s ^ n)) (ρ g x))
        = l (ρ (MulAut.conj (diagGL (s ^ n)) u) (ρ (diagGL (s ^ n * t) * permGL σ) x)) := by
          simp [iwasawa, -map_pow]
      _ = l (ρ (diagGL (s ^ n * t) * permGL σ) x) := hl.apply_proIwahori _ conj_mem _
      _ = torusChar θ (s ^ n * t) * l (ρ (permGL σ) x) :=
        hl.apply_monomial_translate hϖ hx mem_proIwahori_iff_blockParahoric.2 σ
          fun a b hab ↦ .inl (h_dom hab.le)
      _ = 0 := by rw [h_perm, mul_zero]

omit [CompactSpace 𝒪[F]] in
/-- Let `s` be strictly dominant. Every torus element `t` becomes dominant when multiplied by a
power of `s`: `t * s ^ k` is dominant for some `k`, in the form that
`MonoidHom.toLocalizationMap` asks for. -/
private lemma exists_mul_powers_eq_of_strictMono {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val) (t : Fin N → Fˣ) :
    ∃ p : dominantTorus (n := Fin N) (F := F) ×
        Submonoid.powers (⟨s, hs.monotone⟩ : dominantTorus),
      t * (p.2.val : Fin N → Fˣ) = (p.1 : Fin N → Fˣ) := by
  obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus hs t).exists
  exact ⟨(⟨s ^ k * t, hk⟩, ⟨⟨s, hs.monotone⟩ ^ k, k, rfl⟩), mul_comm t (s ^ k)⟩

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

/-- Let `ρ` be unitary (`hB`), `ϖ` a uniformiser, and `x ≠ 0` fixed by `New.proIwahori`, where the
span of the translates of `x` has finite-dimensional `proIwahori`-invariants. Let the integral torus
act on `x` by `τ` (`hτ`), and let each permutation matrix whose permutation preserves `τ` on units
act on `x` by a scalar (`hP`). Then some `θ` has (a) an exponent for `torusChar θ` nonzero at `x`,
that is, a form `l` with `l (ρ t (mean of y over I₁)) = torusChar θ t * l y` for dominant diagonal
`t`; (b) `θ i ε = τ (mulSingle i ε)` for units `ε`; (c) a `σ` with `‖θ (σ i) ϖ‖` not increasing, and
a nonzero `I₁`-fixed `y` in the span of translates of `x` with
`(mean over I₁) (ρ t y) = torusChar (θ ∘ σ) t • y` for dominant `t`. -/
lemma exists_sorted_isIwahoriEigen_of_diagGL_smul_oai (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
    ∃ θ : Fin N → Fˣ →* ℂˣ,
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
      ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
        ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y := by
  -- A common eigenvector of the `U_t` in `cyclicSpan ρ.ρ x` on which diagonal units act through `τ`
  -- gives a character `torusChar θ` and an exponent `B w`, which is not zero at `x`. Sort it by
  -- `IsExponent.exists_sorted`; the sorted eigenform gives an eigenvector for the sorted character.
  -- `s` is strictly dominant and `iwahoriHeckeHom ρ s` is injective
  obtain ⟨s, hs, hs_inj⟩ := exists_iwahoriHeckeHom_injective ρ hϖ
  let C : Submodule ℂ (levelSpace ρ.ρ proIwahori) :=
    (cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori)
  have stable (t : dominantTorus) : C ∈ (iwahoriHeckeHom ρ t).invtSubmodule :=
    fun _ ↦ compactMean_mem_cyclicSpan _
  -- the fixed vectors on which each `mulSingle i ε`, `ε` a unit, acts by its value under `τ`
  have h_dom (i : Fin N) (ε : Fˣ) (h : v ε.val = 1) : mulSingle i ε ∈ dominantTorus := by
    simp [dominantTorus, apply_ite, h, Monotone, mulSingle_apply]
  let E : Submodule ℂ (levelSpace ρ.ρ proIwahori) := ⨅ (i : Fin N) (ε : Fˣ) (h : v ε.val = 1),
    (iwahoriHeckeHom ρ ⟨mulSingle i ε, h_dom i ε h⟩).eigenspace (τ (mulSingle i ε))
  have hxE : ⟨x, hx⟩ ∈ E := by
    aesop (add simp [iwahoriHeckeHom, apply_ite]) (add simp [mulSingle_apply, diagGL_mem_intGL])
  have stable_E (t : dominantTorus) (y : levelSpace ρ.ρ proIwahori) (hy : y ∈ E) :
      iwahoriHeckeHom ρ t y ∈ E := by
    simp only [E, Submodule.mem_iInf, End.mem_eigenspace_iff] at hy ⊢
    intro i ε hε
    rw [← End.mul_apply, ← map_mul, mul_comm, map_mul, End.mul_apply, hy i ε hε, map_smul]
  have hx_mem : (⟨x, hx⟩ : levelSpace ρ.ρ proIwahori) ∈ C ⊓ E := ⟨self_mem_cyclicSpan, hxE⟩
  obtain ⟨χ, y, ⟨hy, hyE⟩, y_ne, hy_eigen⟩ := exists_eigencharacter (S := C ⊓ E) (iwahoriHeckeHom ρ)
    (fun t y ⟨hy_C, hy_E⟩ ↦ ⟨stable t hy_C, stable_E t y hy_E⟩)
    fun h ↦ hx_ne (congrArg Subtype.val (h hx_mem))
  -- the torus is the localisation of `dominantTorus` away from `s`, and `χ s ≠ 0`, so `χ` extends
  -- to it
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin N → Fˣ →* ℂˣ,
      ∀ t : dominantTorus, χ t = torusChar θ (t : Fin N → Fˣ) := by
    let loc : AwayMap (⟨s, hs.monotone⟩ : dominantTorus) (Fin N → Fˣ) :=
      dominantTorus.subtype.toLocalizationMap (fun _ ↦ Group.isUnit _)
        (exists_mul_powers_eq_of_strictMono hs) (by simp)
    have hχs : IsUnit (χ ⟨s, hs.monotone⟩) := by simpa [hy_eigen, y_ne] using hs_inj.ne y_ne
    refine ⟨torusChar.symm (AwayMap.lift _ loc hχs).toHomUnits, fun t ↦ ?_⟩
    rw [apply_symm_apply]
    exact (AwayMap.lift_eq _ loc hχs t).symm
  have hθτ (i : Fin N) (ε : Fˣ) (hε : v ε.val = 1) : θ i ε = τ (mulSingle i ε) := by
    simp +contextual [E, smul_left_inj, hy_eigen, hθ, y_ne, normAbsChar] at hyE
    exact hyE i ε hε
  have y_eig : IsIwahoriEigen ρ (torusChar θ) (y : ρ) := by
    refine ⟨by simpa using y_ne, y.prop, fun t ht ↦ ?_⟩
    rw [← hθ ⟨t, ht⟩]
    exact congrArg Subtype.val (hy_eigen ⟨t, ht⟩)
  obtain ⟨w, hw, w_ne, hl⟩ := y_eig.exists_isExponent hB hy
  have hwx : B w x ≠ 0 := by
    intro hwx_zero
    -- Then `B w` kills all permuted vectors: where it does not, the permutation preserves `τ` on
    -- units, so it acts on `x` by a scalar (`hP`).
    have h_perm_zero (σ : Perm (Fin N)) : B w (ρ (permGL σ) x) = 0 := by
      by_contra h
      -- move the diagonal unit past `permGL σ` and compare `IsExponent.apply_diagGL_unit`, `hθτ`
      -- and `hτ`
      have h_type : ∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 →
          τ (mulSingle i ε) = τ (mulSingle (σ i) ε) := by
        intro i ε hε
        have h_comm : B w (ρ (diagGL (mulSingle (σ i) ε) * permGL σ) x) =
            B w (ρ (permGL σ * diagGL (mulSingle (σ i) ε ∘ ⇑σ)) x) := by rw [diagGL_mul_permGL]
        simpa [hτ, hε, h, hθτ, hl.apply_diagGL_unit, apply_ite, mulSingle_comp_equiv,
          mulSingle_apply, diagGL_mem_intGL, normAbsChar] using h_comm.symm
      obtain ⟨c, hc⟩ := hP σ h_type
      simp [hc, hwx_zero] at h
    -- So `B w` kills `ρ (diagGL (s ^ n)) z` for `z` in `cyclicSpan ρ.ρ x` and large `n`.
    have h_vanish (z : ρ) (hz : z ∈ cyclicSpan ρ.ρ x) :
        ∀ᶠ n in Filter.atTop, B w (ρ (diagGL (s ^ n)) z) = 0 :=
      hl.eventually_apply_diagGL_pow_eq_zero hϖ hx hs h_perm_zero hz
    -- for the mean of `w` the value is `torusChar θ (s ^ n) * B w w ≠ 0`
    obtain ⟨n, hn⟩ := (h_vanish _ (compactMean_mem_cyclicSpan (K := proIwahori) 1 hw)).exists
    -- (`map_pow` is kept out so that `hl` applies to `diagGL (s ^ n)`)
    simp [hl (pow_mem hs.monotone n), w_ne, -map_pow] at hn
  obtain ⟨σ, ⟨l, exp_l, l_ne⟩, anti⟩ := hl.exists_sorted hϖ hx hτ hP hwx
  -- `l` is an eigenfunctional that is nonzero on the fixed vectors of `cyclicSpan ρ.ρ x`
  let l' : levelSpace ρ.ρ proIwahori →ₗ[ℂ] ℂ := l.domRestrict (levelSpace ρ.ρ proIwahori)
  -- the mean of `ρ (permGL σ⁻¹) x` lies in `C`, and `l'` does not vanish there
  have h_mean_mem : (⟨_, compactMean_mem_levelSpace (ρ (permGL σ⁻¹) x)⟩ :
      levelSpace ρ.ρ proIwahori) ∈ C := compactMean_mem_cyclicSpan (permGL σ⁻¹) self_mem_cyclicSpan
  have l'_ne : ¬C ≤ l'.ker := fun h ↦ l_ne (exp_l.apply_compactMean.symm.trans (h h_mean_mem))
  have l'_eig (t : dominantTorus) (z : levelSpace ρ.ρ proIwahori) :
      l' (iwahoriHeckeHom ρ t z) = torusChar (θ ∘ σ) t * l' z := by
    simpa [l', iwahoriHeckeHom, exp_l.apply_compactMean] using exp_l t.prop z
  have h_comm (s t : dominantTorus) (z : levelSpace ρ.ρ proIwahori) (_ : z ∈ C) :
      iwahoriHeckeHom ρ s (iwahoriHeckeHom ρ t z) =
        iwahoriHeckeHom ρ t (iwahoriHeckeHom ρ s z) := by
    simp only [← End.mul_apply, ← map_mul, mul_comm]
  obtain ⟨y', hy', y'_ne, hy'_eigen⟩ :=
    exists_eigenvector_of_functional (iwahoriHeckeHom ρ) stable h_comm l' l'_ne l'_eig
  exact ⟨θ, ⟨_, hl, hwx⟩, hθτ, σ, anti, y', hy', by simpa, y'.prop,
    fun t ht ↦ congrArg Subtype.val (hy'_eigen ⟨t, ht⟩)⟩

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

theorem solution.{u_1, u_2} : type_of% @GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul_oai.{u_1, u_2} := @GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul_oai.{u_1, u_2}
