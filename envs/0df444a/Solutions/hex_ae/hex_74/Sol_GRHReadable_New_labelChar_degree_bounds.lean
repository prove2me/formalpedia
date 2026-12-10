-- Prove2me | solution 1 for GRHReadable.New.labelChar_degree_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:16:57.278791+00:00
-- url     : https://prove2.me/submissions/ce505783-75a6-4cb0-bac0-85472bd432bd

import Mathlib
import Definitions.hex_43.hex_98.Def_GRHReadableT043

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- Fubini: the average over a product is the iterated average. -/
lemma finMean_prod (f : α × β → ℂ) :
    finMean f = finMean fun x : α ↦ finMean fun y : β ↦ f (x, y) := by
  simp only [finMean_eq, sum_prod_type, card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

/-- Let `p : α →+ β` be a surjective homomorphism of finite additive groups. Then the mean of
`f ∘ p` over `α` equals the mean of `f` over `β`. -/
lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : Function.Surjective p)
    (f : β → ℂ) : finMean (fun x : α ↦ f (p x)) = finMean f := by
  -- `α` is in bijection with `β × ker p`, and `p` becomes the first projection
  let e : α ≃ β × p.ker :=
    (Equiv.sigmaFiberEquiv p).symm.trans (.sigmaEquivProdOfEquiv (p.fiberEquivKerOfSurjective hp))
  calc
    _ = finMean fun x : β × p.ker ↦ f x.1 := (finMean_equiv e fun _ ↦ rfl).symm
    _ = finMean f := by simp_rw [finMean_prod, finMean_const]

end Average

/-!
## Characters and the algebra of virtual characters

* `New.IsChar.exists_sum_addChar_zpowers`: on a cyclic subgroup a character is a sum of linear
  characters; hence `New.IsChar.apply_inv`, `New.IsChar.isIntegral`, `New.IsChar.norm_apply_le` and
  `New.IsChar.star`.
-/

/-!
## Central projections of group algebras and their tensor products

* `New.piTensorElem`: the tensor product ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i], for a finite
  index type ι. If every x_i is a central idempotent, so is ⊗ x_i
  (`New.IsCentralProj.piTensorElem`).
* `New.piTensorElem_apply_eq_zero`, `New.piTensorElem_mul_eq_zero`: a tensor product kills a vector,
  or another tensor product, as soon as one factor does.
-/

/-!
## Irreducibility criteria and expansion of class functions

* `New.sum_mul_trace_block_eq_card_mul`, `New.classInner_eq_sum_of_eq_sum`: the trace computation
  behind the expansion of a class function in the block characters, and Parseval's identity.
* `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff`: `∑ g, conj (χ g) • g` acts as zero in `ρ` iff
  `χ` is orthogonal to the character of `ρ`. `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero` is a
  sufficient condition for `∑ g, χ (i g * s) • g` to act as zero, `i` a group homomorphism.
-/

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, by a bijection between the
  stable subspaces of the block maps and triples (pair of stable subspaces, map, shear).
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation. It follows
  from Mackey's formula `New.Hall.blockAverage_mul` and the degree-zero case
  `New.Hall.rankInner_mul_of_isCuspidal`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

noncomputable section

namespace New

/-!
## Similarity classes of matrices and the induction product

* `New.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `New.simClassOf g` is the class of an endomorphism `g`, and `New.SimClass.dim` and
  `New.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`New.SimClass.dim_mk`).
-/

/-!
## The commutative ring of class functions and invertibility of the constant function

* `New.simClassOf_eq_dualMap`: an endomorphism is similar to its transpose; this gives
  commutativity.
-/

section HallAlgebra

open _root_.Module _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.LinearEquiv _root_.Polynomial _root_.BilinForm _root_.LinearMap.BilinForm _root_.Module.AEval' _root_.Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

/-! ### Similarity classes and stable subspaces -/

/-! ### Values of sums and products -/

/-- If `f` vanishes in dimensions below `m` and `h` in dimensions below `n`, then the induction
product `f * h` vanishes in dimensions below `m + n`. -/
lemma Hall.mul_apply_eq_zero_of_dim_lt {m n : ℕ} (hf : ∀ c : SimClass k, c.dim < m → f c = 0)
    (hh : ∀ c : SimClass k, c.dim < n → h c = 0) (c : SimClass k) (hc : c.dim < m + n) :
    (f * h) c = 0 := by
  -- The dimensions of `W` and of the quotient add up to `c.dim < m + n`, so one factor vanishes.
  rw [Hall.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun W ↦ ?_
  have h_dims : finrank k ((Fin c.out.1 → k) ⧸ W.val) + finrank k W.val = c.dim := by
    rw [W.val.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  rcases lt_or_ge (finrank k W.val) m with h_lt | h_ge
  · rw [hf _ (dim_simClassOf.trans_lt h_lt), zero_mul]
  · have h_quot_lt : finrank k ((Fin c.out.1 → k) ⧸ W.val) < n := by omega
    rw [hh _ (dim_simClassOf.trans_lt h_quot_lt), mul_zero]

variable [Finite k]

/-! ### The constant function 1 is a unit -/

attribute [local simp] _root_.GRHReadable.New.Hall.mul_simClassOf
/-- The m-th power of 1 − 𝟙, where 1 is the unit and 𝟙 the constant function, vanishes in
dimensions below m. -/
lemma Hall.one_sub_constOne_pow_apply_eq_zero (m : ℕ) :
    ∀ c : SimClass k, c.dim < m → ((1 - constOne : Hall k) ^ m) c = 0 := by
  -- `1 - constOne` vanishes in dimension `0`, and such bounds add under products.
  have h_zero (c : SimClass k) (hc : c.dim < 1) : (1 - constOne : Hall k) c = 0 := by
    have h_dim : c.dim = 0 := by omega
    simp [sub_eq_add_neg, h_dim]
  induction m with
  | zero =>
    intro c hc
    exact absurd hc (Nat.not_lt_zero _)
  | succ m ih =>
    intro c hc
    rw [pow_succ]
    exact mul_apply_eq_zero_of_dim_lt ih h_zero c hc

/-- Over a finite field `k`, the constant function `𝟙` on similarity classes of square matrices of
all sizes is invertible for the induction product. -/
lemma Hall.isUnit_constOne : IsUnit (constOne : Hall k) := by
  -- `(1 - constOne) ^ i` vanishes in dimensions below `i`, so the geometric series in
  -- `1 - constOne` is a finite sum at each class; its sum inverts `constOne = 1 - (1 - constOne)`.
  have h_sum : Summable fun i : ℕ ↦ (1 - constOne : Hall k) ^ i := by
    refine Pi.summable.mpr fun c ↦ summable_of_ne_finset_zero (s := Finset.range (c.dim + 1))
      fun i hi ↦ ?_
    exact one_sub_constOne_pow_apply_eq_zero i c (by simpa [Nat.succ_le_iff] using hi)
  -- The product is continuous: each of its values is a finite sum of products of values.
  have h_topRing : IsTopologicalRing (Hall k) := by
    refine { continuous_mul := continuous_pi fun c ↦ ?_ }
    rw [← simClassOf_out c]
    simp only [mul_simClassOf, finsum_eq_sum_of_fintype]
    fun_prop
  have h_geom : constOne * ∑' i : ℕ, (1 - constOne : Hall k) ^ i = 1 := by
    simpa only [sub_sub_cancel] using h_sum.one_sub_mul_tsum_pow
  exact .of_mul_eq_one _ h_geom

end

end HallAlgebra

end New

namespace New.Hall

/-!
## Block averages, cuspidality and inner products

* `New.Hall.rankInner`, `New.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `New.Hall.brauerLift`, `New.Hall.mulMoebius`, `New.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `New.Hall.moebius` is the
  inverse of `New.Hall.constOne`.
-/

/-! ## Mackey's formula for block averages -/

section MackeyFormula

open _root_.Module _root_.Submodule.Quotient _root_.GRHReadable.New.StableSubspace _root_.Module.Free _root_.LinearMap _root_.Fintype _root_.QuotientAddGroup

variable {k V W : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (F H : Hall k) (a : End k V) (b : End k W)

/-- The block average of `F` at the classes of `a` and `b` is the average of `F` over the block maps
`New.blockTriangularEnd a b x`, the map `(w, v) ↦ (b w, x w + a v)` of `W × V` for `x : W →ₗ[k] V`,
for these representatives `a`, `b` rather than the chosen ones. -/
lemma blockAverage_simClassOf :
    F.blockAverage (simClassOf a) (simClassOf b) =
      finMean fun x : W →ₗ[k] V ↦ F (simClassOf (blockTriangularEnd a b x)) := by
  -- `blockAverage` is defined with the chosen representatives of the two classes; the isomorphisms
  -- `e` and `f` carry them to `a` and `b`, and `f × e` conjugates the block maps.
  obtain ⟨e, he⟩ : ∃ e : (Fin (simClassOf a).out.1 → k) ≃ₗ[k] V,
      ∀ x, e ((simClassOf a).out.2 x) = a (e x) := exists_equiv_simClassOf_out a
  obtain ⟨f, hf⟩ : ∃ f : (Fin (simClassOf b).out.1 → k) ≃ₗ[k] W,
      ∀ x, f ((simClassOf b).out.2 x) = b (f x) := exists_equiv_simClassOf_out b
  refine finMean_equiv (f.arrowCongr e).symm.toEquiv fun x ↦ congrArg F ?_
  exact simClassOf_eq_of_equiv (f.prodCongr e) (by simp [he, hf])

omit [Finite k] [Module.Finite k V] [Module.Finite k W] in
/-- Any maps `B → A` and `W ⧸ B → V ⧸ A` are induced by one map `W → V` that takes `B` into `A`. -/
lemma exists_restrict_eq_and_mapQ_eq {A : Submodule k V} {B : Submodule k W} (α : B →ₗ[k] A)
    (β : W ⧸ B →ₗ[k] V ⧸ A) :
    ∃ (y : W →ₗ[k] V) (hy : ∀ w ∈ B, y w ∈ A), y.restrict hy = α ∧ B.mapQ A y hy = β := by
  -- Extend `α` to `c : W → A`, lift `β` to `r : W ⧸ B → V`, and add.
  obtain ⟨c, rfl⟩ : ∃ g : W →ₗ[k] A, g ∘ₗ B.subtype = α := α.exists_extend
  obtain ⟨r, rfl⟩ := projective_lifting_property _ β A.mkQ_surjective
  refine ⟨A.subtype ∘ₗ c + r ∘ₗ B.mkQ, fun w hw ↦ by simp [(mk_eq_zero _).mpr hw], ?_, ?_⟩
  all_goals
    ext w
    simp [(mk_eq_zero _).mpr]

/-- The right side of Mackey's formula written out: a sum over the pairs `P = (A, B)` of stable
subspaces of `a` and `b` of the mean, over the maps `B → A` and `W ⧸ B → V ⧸ A`, of `F` at the block
map `blockTriangularEnd` on `B × A` of the restrictions `endOnSub` of `a`, `b`, times `H` at the
block map on the quotients of the induced maps `endOnQuot`. -/
private lemma sum_blockAverage_mul_blockAverage_eq :
    ∑ A : StableSubspace a,
        (F.blockAverage (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot))
          (simClassOf b) =
      ∑ P : StableSubspace a × StableSubspace b,
        (∑ z : (P.2.1 →ₗ[k] P.1.1) × (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1),
          F (simClassOf (blockTriangularEnd P.1.endOnSub P.2.endOnSub z.1)) *
            H (simClassOf (blockTriangularEnd P.1.endOnQuot P.2.endOnQuot z.2))) /
          ((Fintype.card (P.2.1 →ₗ[k] P.1.1) * Fintype.card (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1) : ℕ) :
            ℂ) := by
  -- Expand the Hall product and the two block averages, and multiply the two means.
  simp [mul_simClassOf, blockAverage_simClassOf, finMean_eq, finsum_eq_sum_of_fintype,
    div_mul_div_comm, ← Nat.cast_mul, sum_mul_sum, ← sum_prod_type']

/-- Mackey formula for the block averaging map δ = `New.Hall.blockAverage`, where δF(x, y) averages
`F` over block upper triangular endomorphisms with diagonal blocks x, y and arbitrary off-diagonal
block. The claim is that δ(F * H) at the classes of `a` and `b` equals a sum over the `a`-stable
subspaces `A`, with `A.endOnSub` and `A.endOnQuot` the maps `a` induces on `A` and on `V ⧸ A`. Each
term is the Hall product of the functions δF(class of `A.endOnSub`, ·) and δH(class of
`A.endOnQuot`, ·), taken in the second variable and evaluated at the class of `b`. -/
lemma blockAverage_mul :
    (F * H).blockAverage (simClassOf a) (simClassOf b) =
      ∑ A : StableSubspace a,
        (F.blockAverage (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot))
          (simClassOf b) := by
  classical
  -- The left side sums over pairs `(x, U)` with `U` stable under `blockTriangularEnd a b x`. Such a
  -- `U` is the preimage of a product `B × A` of stable subspaces under a shear
  -- `(w, v) ↦ (w, v + s w)`. Here `s` is unique modulo the space `S (A, B)` of maps taking `B` into
  -- `A`, which contains `y = x - (a s - s b)`. So `φ` parametrises the pairs by `(A, B)`, `y` and
  -- the class of `s`.
  let S (P : StableSubspace a × StableSubspace b) : Submodule k (W →ₗ[k] V) :=
    P.snd.val.compatibleMaps P.fst.val
  let φ : (Σ P : StableSubspace a × StableSubspace b, S P × ((W →ₗ[k] V) ⧸ S P)) →
      Σ x : W →ₗ[k] V, StableSubspace (blockTriangularEnd a b x)
    | ⟨⟨A, B⟩, y, s⟩ => ⟨a ∘ₗ s.out - s.out ∘ₗ b + y,
      comap (LinearEquiv.skewProd 1 1 s.out).1 (g' := blockTriangularEnd a b y) (by simp; grind)
        ⟨.prod B A, by aesop⟩⟩
  have mem_φ (P : StableSubspace a × StableSubspace b) (y : S P) (s : (W →ₗ[k] V) ⧸ S P) (w : W)
      (v : V) : (w, v) ∈ (φ ⟨P, y, s⟩).snd.val ↔ w ∈ P.snd.val ∧ v + s.out w ∈ P.fst.val := by
    simp [φ, comap]
  have φ_inj : φ.Injective := by
    rintro ⟨⟨A, B⟩, y, s⟩ ⟨⟨A', B'⟩, y', s'⟩ h
    obtain ⟨hx, hU⟩ := Sigma.subtype_ext_iff.1 h
    have mem_iff (w : W) (v : V) :
        w ∈ B.1 ∧ v + s.out w ∈ A.1 ↔ w ∈ B'.1 ∧ v + s'.out w ∈ A'.1 := by
      rw [← mem_φ (A, B) y, ← mem_φ (A', B') y', hU]
    have hA (v : V) : v ∈ A.1 ↔ v ∈ A'.1 := by simpa using mem_iff 0 v
    obtain rfl : A = A' := Subtype.ext (SetLike.ext hA)
    -- at `v = -s w` the left side holds for `w ∈ B`, and at `v = -s' w` the right side for `w ∈ B'`
    have h_left (w : W) (hw : w ∈ B.1) : w ∈ B'.1 ∧ -s.out w + s'.out w ∈ A.1 := by
      have h_mem : w ∈ B.1 ∧ -s.out w + s.out w ∈ A.1 := ⟨hw, by simp⟩
      exact (mem_iff w (-s.out w)).1 h_mem
    have h_right (w : W) (hw : w ∈ B'.1) : w ∈ B.1 := by
      have h_mem : w ∈ B'.1 ∧ -s'.out w + s'.out w ∈ A.1 := ⟨hw, by simp⟩
      exact ((mem_iff w (-s'.out w)).2 h_mem).1
    obtain rfl : B = B' :=
      Subtype.ext (SetLike.ext fun w ↦ ⟨fun hw ↦ (h_left w hw).left, h_right w⟩)
    -- `-s w + s' w ∈ A` for `w ∈ B`: the two classes agree
    obtain rfl : s = s' := s.out_equiv_out.1 (leftRel_apply.2 fun w hw ↦ (h_left w hw).right)
    simpa [φ] using hx
  have φ_surj : φ.Surjective := by
    rintro ⟨x, U⟩
    -- `A` is the preimage of `U` under `inr` and `B` the first projection of `U`; the map `t`
    -- into `U` extends a section of `U → B`, and `s` is the class of minus its second component.
    let A : StableSubspace a := U.comap (inr ..) (by simp)
    let B : StableSubspace b := ⟨U.1.map (fst ..), fun _ ⟨z, hz, h_fst⟩ ↦
      ⟨blockTriangularEnd a b x z, U.2 z hz, by simp [← h_fst]⟩⟩
    obtain ⟨r, hr⟩ := projective_lifting_property _ .id ((fst ..).submoduleMap_surjective U.1)
    obtain ⟨t, rfl⟩ := r.exists_extend
    have t_fst (w : W) (hw : w ∈ B.1) : (t w).val.fst = w := congr($hr ⟨w, hw⟩)
    let s := (S (A, B)).mkQ (-snd .. ∘ₗ U.1.subtype ∘ₗ t)
    -- For `w ∈ B` the vector `(w, -s.out w)` is `t w` plus an element of `0 × A`.
    have graph_mem (w : W) (hw : w ∈ B.1) : (w, -s.out w) ∈ U.1 := by
      simpa [Prod.add_def, t_fst w hw] using add_mem (t w).2 (QuotientAddGroup.eq.1 s.out_eq hw)
    have mem_U (w : W) (v : V) : w ∈ B.1 ∧ v + s.out w ∈ A.1 ↔ (w, v) ∈ U.1 := by
      refine (and_congr_right fun hw ↦ ?_).trans (and_iff_right_of_imp fun h ↦ ⟨_, h, rfl⟩)
      -- membership in `A` is membership of `(0, v)` in `U`
      have h_A_mem : v + s.out w ∈ A.1 ↔ ((0 : W), v + s.out w) ∈ U.1 := Iff.rfl
      rw [h_A_mem]
      simpa using U.1.sub_mem_iff_left (x := (w, v)) (graph_mem w hw)
    have hy : x - (a ∘ₗ s.out - s.out ∘ₗ b) ∈ S (A, B) := fun w hw ↦ by
      simpa [sub_add, ← sub_eq_add_neg] using ((mem_U _ _).mpr (U.2 _ (graph_mem w hw))).right
    -- `(A, B)`, `y` and `s` give back the map `x`, and by `mem_U` the subspace `U`.
    let y : S (A, B) := ⟨x - (a ∘ₗ s.out - s.out ∘ₗ b), hy⟩
    refine ⟨⟨(A, B), y, s⟩, Sigma.subtype_ext ?_ ?_⟩
    · exact add_sub_cancel ..
    · exact SetLike.ext fun ⟨w, v⟩ ↦ (mem_φ (A, B) y s w v).trans (mem_U w v)
  have φ_bij : φ.Bijective := ⟨φ_inj, φ_surj⟩
  -- The left side is the sum over the pairs `(x, U)`, reindexed by `φ`, divided by `#(W → V)`.
  have h_lhs : (F * H).blockAverage (simClassOf a) (simClassOf b) =
      (∑ i, F (simClassOf (φ i).2.endOnSub) * H (simClassOf (φ i).2.endOnQuot)) /
        (Fintype.card (W →ₗ[k] V) : ℂ) := by
    simp [mul_simClassOf, blockAverage_simClassOf, finMean_eq, finsum_eq_sum_of_fintype,
      ← sum_sigma', ← φ_bij.sum_comp]
  -- The right side is a sum over the pairs `(A, B)`; compare the terms of one pair.
  rw [h_lhs, sum_blockAverage_mul_blockAverage_eq, sum_sigma, Finset.sum_div]
  congr with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  -- The number of all `x` is that of the `y` times that of the classes `s`.
  have h_card : Fintype.card (W →ₗ[k] V) =
      Fintype.card (B.compatibleMaps A) * Fintype.card ((W →ₗ[k] V) ⧸ B.compatibleMaps A) := by
    simpa using (B.compatibleMaps A).card_eq_card_quotient_mul_card
  simp_rw [S, h_card, ← card_prod, ← finMean_eq]
  -- So both sides are averages. The term at `(y, s)` depends only on the maps `B → A` and
  -- `W ⧸ B → V ⧸ A` that `y` induces, and every pair of such maps occurs.
  let induced :
      B.compatibleMaps A × (_ ⧸ B.compatibleMaps A) →+ (B →ₗ[k] A) × (_ ⧸ B →ₗ[k] _ ⧸ A) :=
    -- (`clear * -` keeps `aesop` fast: the context here is large.)
    .mk' (fun (⟨y, hy⟩, _) ↦ (y.restrict fun w hw ↦ hy hw, B.mapQ A y fun w hw ↦ hy hw))
      (by clear * -; aesop)
  have induced_surj : Function.Surjective induced := fun ⟨α, β⟩ ↦
    have ⟨y, hy, hα, hβ⟩ := exists_restrict_eq_and_mapQ_eq α β
    ⟨(⟨y, hy⟩, 0), Prod.ext hα hβ⟩
  refine (congrArg finMean (funext fun _ ↦ ?_)).trans (finMean_comp_surjective _ induced_surj _)
  -- The shear is bijective, so it identifies the maps on `U` and on the quotient by `U` with those
  -- for `B × A`; these are block maps on `B × A` and on the product of the quotients.
  rw [simClassOf_endOnSub_comap, simClassOf_endOnQuot_comap,
      simClassOf_endOnSub (B.subtype.prodMap A.subtype),
      simClassOf_endOnQuot (B.mkQ.prodMap A.mkQ)] <;>
    simp [induced, endOnSub, endOnQuot, ← ker_eq_bot, ← range_eq_top]

/-- If the class `o` has dimension `0`, the block average of `F` at `(o, a)` and at `(a, o)` is
`F a`. -/
lemma blockAverage_of_dim_eq_zero {o : SimClass k} (h_dim : o.dim = 0) (a : SimClass k) :
    F.blockAverage o a = F a ∧ F.blockAverage a o = F a := by
  -- With one block of dimension zero, each block map is similar to the other diagonal block.
  have h_empty : IsEmpty (Fin o.out.1) := (Fin.cast h_dim).isEmpty
  have h_left (x : (Fin a.out.1 → k) →ₗ[k] Fin o.out.1 → k) :
      simClassOf (blockTriangularEnd o.out.2 a.out.2 x) = simClassOf a.out.2 :=
    simClassOf_eq_of_equiv .prodUnique (by simp)
  have h_right (x : (Fin o.out.1 → k) →ₗ[k] Fin a.out.1 → k) :
      simClassOf (blockTriangularEnd a.out.2 o.out.2 x) = simClassOf a.out.2 :=
    simClassOf_eq_of_equiv .uniqueProd (by simp [Subsingleton.elim x 0])
  simp [blockAverage, h_left, h_right]

omit [Finite k] in
/-- For an `a`-stable subspace `U`, the characteristic polynomial of `a` is the product of those of
its restriction to `U` and of the induced map on `V ⧸ U`. -/
lemma charpoly_endOnSub_mul_endOnQuot (U : StableSubspace a) :
    U.endOnSub.charpoly * U.endOnQuot.charpoly = a.charpoly := by
  -- In a basis of `V` made of a basis of `U` and lifts of a basis of `V ⧸ U`, the matrix of `a`
  -- is block upper triangular, with the matrices of `U.endOnSub` and `U.endOnQuot` on the diagonal.
  let bU := chooseBasis k U.1
  let bQ := chooseBasis k (V ⧸ U.1)
  let M := toMatrix (bU.sumQuot bQ) (bU.sumQuot bQ) a
  have h_block :
      M = .fromBlocks (toMatrix bU bU U.endOnSub) M.toBlocks₁₂ 0 (toMatrix bQ bQ U.endOnQuot) := by
    -- For the lower right block, `bQ j` is the class of the lifted basis vector. (Without
    -- `-Basis.sumQuot_inr` the reversed rewrite loops.)
    ext (i | i) (j | j) <;>
      simp [M, U.2, endOnSub, restrict_apply, (mk_eq_zero _).2, Matrix.toBlocks₁₂, endOnQuot,
        ← Basis.sumQuot_inr bU bQ, -Basis.sumQuot_inr, toMatrix_apply]
  have h_charpoly : a.charpoly = M.charpoly := (charpoly_toMatrix a _).symm
  rw [h_charpoly, h_block, Matrix.charpoly_fromBlocks_zero₂₁, charpoly_toMatrix, charpoly_toMatrix]

end MackeyFormula

/-!
## Block averages as adjoint of the induction product

* `New.Hall.rankInner_eq_classInner_simClassOf`, `New.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

section InductionMean

open _root_.Module _root_.Pointwise _root_.LinearMap _root_.LinearMap.GeneralLinearGroup _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.MulAction

attribute [local instance low] Fintype.ofFinite

variable {k V ι : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {F H : Hall k} {a : End k V} (n : ℕ) (X A B : Hall k) [Fintype ι]

omit [Finite k] in
/-- The chosen representative of the class of `a` is the identity if and only if `a` is. -/
lemma simClassOf_out_eq_one_iff :
    (∀ x : Fin (Quot.out (simClassOf a)).fst → k, (simClassOf a).out.2 x = x) ↔ a = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_simClassOf_out a
  simp [e.surjective.forall, ← he, LinearMap.ext_iff]

/-- The pairing `New.Hall.rankInner` in rank `dim V` is the mean over the automorphisms of `V`. -/
lemma rankInner_eq_classInner_simClassOf :
    rankInner (finrank k V) F H =
      classInner (fun g : (End k V)ˣ ↦ F (simClassOf g.val)) fun g : (End k V)ˣ ↦
        H (simClassOf g.val) := by
  -- Conjugate by the coordinates of a basis of `V`; this is how `simClassOf` is defined.
  refine finMean_equiv (congrLinearEquiv (finBasis k V).equivFun).1 fun g ↦ ?_
  congr!
  all_goals exact (Quot.sound ⟨_, rfl⟩).symm

/-- `Hall k` is the space of complex functions on similarity classes of matrices over the finite
field k, with product given by parabolic induction. In it, `rankInner n (A * B) X`, the
GL_n(k)-average of conj(A * B)·X, equals ∑_{p+q=n} `rankInner p A (skew q B X)`. Here `skew q B X`
sends a class a to the GL_q(k)-average over b of conj B(b) times the block average of X at (a,
b). -/
lemma rankInner_mul_eq_sum_skew :
    rankInner n (A * B) X =
      ∑ p ∈ HasAntidiagonal.antidiagonal n, rankInner p.1 A (skew p.2 B X) := by
  -- Expand `A * B` as a sum over pairs `(g, U)`, `U` a `g`-stable subspace, and sum first over `g`
  -- in the stabiliser of `U`, which is the group of block triangular matrices for `U ⊕ Z`.
  let d (U : Submodule k (Fin n → k)) : ℕ := finrank k U
  have smul_eq (g : (End k (Fin n → k))ˣ) {U Y : Submodule k (Fin n → k)} (h : ∀ x ∈ U, g.1 x ∈ Y)
      (hd : d Y = d U) : g • U = Y :=
    eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 h)
      (((toLinearEquiv g).finrank_map_eq U).trans hd.symm)
  -- A sum over dimensions `p ≤ n` is a sum over subspaces, each weighted by `1 / #{dim = p}`.
  have image_d : Finset.range (n + 1) = univ.image d := by
    refine Subset.antisymm (fun p hp ↦ ?_) (by simp [subset_iff, (finrank_le _).trans, d])
    obtain ⟨f, hf⟩ : ∃ f : (Fin p → k) →ₗ[k] Fin n → k, Function.Injective f :=
      finrank_le_iff_exists_linearMap.1 (by simpa [Nat.lt_succ_iff] using hp)
    exact mem_image.2 ⟨_, mem_univ _, (finrank_range_of_inj hf).trans (finrank_fin_fun k)⟩
  have sum_dim (M : ℕ → ℂ) : ∑ p ∈ .range (n + 1), M p = ∑ U, M (d U) / #{Y | d Y = d U} := by
    rw [sum_comp (fun p ↦ M p / (#{Y | d Y = p} : ℂ)) d]
    exact sum_congr image_d (by simp [field])
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, rankInner, finMean_eq, sum_dim]
  -- Expanding the product, the left side is a sum over the pairs `(g, U)`.
  suffices h_pairs : (∑ x : Σ g : (End k (Fin n → k))ˣ, StableSubspace g.1,
        starRingEnd ℂ (A (simClassOf x.2.endOnSub)) * starRingEnd ℂ (B (simClassOf x.2.endOnQuot)) *
          X (simClassOf x.1.1)) / (Fintype.card (End k (Fin n → k))ˣ : ℂ) =
      ∑ U, rankInner (d U) A (skew (n - d U) B X) / (#{Y | d Y = d U} : ℂ) by
    simpa [mul_simClassOf, sum_mul, sum_sigma', finsum_eq_sum_of_fintype] using h_pairs
  -- Reindex the pairs `(g, U)` by `U` first, then `g` in its stabiliser.
  let pairs : (Σ U : Submodule k (Fin n → k), stabilizer (End k (Fin n → k))ˣ U) ≃
      Σ g : (End k (Fin n → k))ˣ, StableSubspace g.1 :=
    { toFun x := ⟨x.snd, x.fst, map_le_iff_le_comap.1 x.snd.property.le⟩
      invFun y := ⟨y.snd.val, y.fst, smul_eq y.fst y.snd.property rfl⟩ }
  rw [← pairs.sum_comp, Fintype.sum_sigma, sum_div]
  congr with U
  -- The orbit of `U` consists of the subspaces of the same dimension.
  have mem_orbit (Y : Submodule k (Fin n → k)) : d Y = d U ↔ Y ∈ orbit (End k (Fin n → k))ˣ U := by
    refine ⟨fun hY ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (.ofFinrankEq U Y hY.symm)
      exact ⟨ofLinearEquiv g, smul_eq _ (fun x hx ↦ by simp [← hg ⟨x, hx⟩]) hY⟩
    · rintro ⟨g, rfl⟩
      exact (toLinearEquiv g).finrank_map_eq U
  -- The stabiliser of `U` is parametrised by the three blocks.
  obtain ⟨Z, hZ⟩ : ∃ Z, IsCompl U Z := U.exists_isCompl
  let e : (Z × U) ≃ₗ[k] Fin n → k := Z.prodEquivOfIsCompl U hZ.symm
  -- The automorphism of `Z × U` with diagonal blocks `b`, `a` and off-diagonal block `x`, carried
  -- to `Fin n → k` by `e`, maps `U` into `U`; an element of the stabiliser maps `U` onto `U`.
  have skewProd_mem (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) (u : U) :
      (congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)) :
        End k (Fin n → k)) u ∈ U := by
    simp [e]
  have map_eq (g : (End k (Fin n → k))ˣ) (hg : g ∈ stabilizer (End k (Fin n → k))ˣ U) :
      U.map (toLinearEquiv g : (Fin n → k) →ₗ[k] Fin n → k) = U := hg
  let blocks : (End k U)ˣ × (End k Z)ˣ × (Z →ₗ[k] U) ≃ stabilizer (End k (Fin n → k))ˣ U :=
    { toFun := fun (a, b, x) ↦
        ⟨congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)),
          smul_eq _ (fun u hu ↦ skewProd_mem a b x ⟨u, hu⟩) rfl⟩
      invFun := fun ⟨g, hg⟩ ↦
        (ofLinearEquiv ((toLinearEquiv g).ofSubmodules U U (map_eq g hg)),
          congrLinearEquiv (U.quotientEquivOfIsCompl Z hZ)
            (ofLinearEquiv (Quotient.equiv U U (toLinearEquiv g) (map_eq g hg))),
          U.projectionOnto Z hZ ∘ₗ domRestrict g Z)
      left_inv := by aesop_cat
      right_inv _ := by
        ext : 2
        simp [e, LinearMap.ext_iff]
        grind [projection_add_projection_eq_self] }
  -- Orbit-stabiliser: the order of the group is `#{dim = d U}` times that of the stabiliser, so
  -- the term of `U` is the weight times an average over the stabiliser.
  rw [← card_orbit_mul_card_stabilizer_eq_card_group _ U,
    Fintype.card_of_subtype {Y | d Y = d U} fun Y ↦ (mem_filter_univ Y).trans (mem_orbit Y),
    Nat.cast_mul, div_mul_eq_div_div_swap, ← finMean_eq, finMean_equiv blocks fun _ ↦ rfl]
  -- For the element with blocks `a`, `b`, `x`, the restriction to `U` is `a`, the map on the
  -- quotient is similar to `b`, and the whole map to `blockTriangularEnd a b x`.
  have h_sub (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnSub = simClassOf a.1 := by
    refine congrArg simClassOf (LinearMap.ext fun u ↦ Subtype.ext ?_)
    simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, endOnSub]
  have h_quot (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnQuot = simClassOf b.1 :=
    simClassOf_endOnQuot _ (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e]) _
      (projectionOnto_surjective hZ.symm) (by simp [pairs, ↓Equiv.coe_fn_mk])
  have h_whole (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).1.1 = simClassOf (blockTriangularEnd a.1 b.1 x) :=
    simClassOf_eq_of_equiv e.symm (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, add_comm])
  -- Both sides become means over `a`, `b`, `x`: `dim Z = n - dim U`, and `blockAverage_simClassOf`
  -- computes the block average on the representatives `a`, `b`.
  have dim_eq : n = finrank k Z + finrank k U := by simpa using e.finrank_eq.symm
  simp [h_sub, h_quot, h_whole, d, finMean_prod, rankInner_eq_classInner_simClassOf,
    blockAverage_simClassOf, skew, classInner, mul_assoc, ← finMean_const_mul, dim_eq]

end InductionMean

/-!
## Adjoint of multiplication by a class function

* `New.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d f c` is the scalar
  `New.Hall.rankInner d f c` times the unit.
-/

section SkewOperator

open _root_.Module _root_.GRHReadable.Finset _root_.Finset

variable {k : Type*} [Field k] [Finite k]
  {F H c f : Hall k} {d n : ℕ} {o : SimClass k} (hc : c.IsCuspidal) (hd : d ≠ 0)

/-- Here `rankInner m F₁ F₂` is the average over g ∈ GL_m(k) of conj F₁(g)·F₂(g), and `skew d f F`
sends a class a to the average over b ∈ GL_d(k) of conj f(b) times the block average
(`New.Hall.blockAverage`) of `F` at (a, b). Adjunction: if `f` vanishes on the classes of dimension
other than `d`, then `rankInner (d + n) (f * H) F = rankInner n H (skew d f F)`, where `*` is the
parabolic induction product. -/
lemma rankInner_mul_eq_rankInner_skew (hf : ∀ c : SimClass k, c.dim ≠ d → f c = 0) :
    rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by
  -- In the expansion `rankInner_mul_eq_sum_skew` over the sizes (p, q) of the two diagonal blocks
  -- only (p, q) = (n, d) survives, as `f` vanishes off dimension `d`.
  rw [mul_comm, rankInner_mul_eq_sum_skew, sum_eq_single_of_mem (n, d) (by simp [add_comm])]
  intro p hp hne
  have h_size : p.2 ≠ d := by grind [HasAntidiagonal.mem_antidiagonal]
  simp [hf, h_size, rankInner, skew]

omit [Finite k] in
/-- The only class of dimension `0` is that of the zero map of the zero space. -/
lemma eq_simClassOf_zero_of_dim_eq_zero (h_dim : o.dim = 0) :
    o = simClassOf (0 : End k (Fin 0 → k)) := by
  -- Both spaces are zero, so any isomorphism intertwines the maps.
  rw [← simClassOf_out o]
  exact simClassOf_eq_of_equiv (.funCongrLeft k k (finCongr h_dim.symm)) (by subsingleton)

@[simp]
lemma mul_apply_of_dim_zero (h_dim : o.dim = 0) : (F * H) o = F o * H o := by
  -- In size zero an average has one term, so `rankInner_mul_eq_sum_skew` against `1` is the
  -- conjugate of the claim.
  simpa [eq_simClassOf_zero_of_dim_eq_zero, h_dim, rankInner, skew, blockAverage_of_dim_eq_zero]
    using
    star_inj.2 (rankInner_mul_eq_sum_skew 0 1 F H)

end SkewOperator

end New.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.CuspidalFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products

Let `k` be a finite field. `New.Hall k` is the ring of functions on the similarity classes
`New.SimClass k` of endomorphisms over `k`, with the parabolic induction product. In it,
𝟙 = `New.Hall.constOne` is the constant function 1, μ = `New.Hall.moebius` is its inverse, and
C_η = `New.Hall.greenCuspidal k η`. The file proves that C_η is cuspidal and that cuspidal functions
vanish off classes whose characteristic polynomial is a power of an irreducible polynomial. It
computes μ and C_η at multiplication by a field generator, and writes the inner product of C_η with
B·μ as a mean over the units of a field extension.

## Main definitions and results

* `New.Hall.crapo_complementation`, `New.Hall.isSemisimple_of_moebius_ne_zero`: μ is a Möbius
  function on the lattice of stable subspaces, so it vanishes off semisimple classes.
* `New.Hall.greenCuspidal_mul_constOne`, `New.Hall.isCuspidal_greenCuspidal`: C_η ∗ 𝟙 = −β_η, and
  C_η is cuspidal.
* `New.Hall.IsCuspidal.exists_charpoly_eq_pow`: a cuspidal function vanishes at the class of `g`
  unless the characteristic polynomial of `g` is a power of an irreducible one.
* `New.greenCuspidal_simClassOf_eq_mul`: the value of `New.Hall.greenCuspidal k η` at the class of
  `g` depends on `η` only at the elements whose Frobenius orbit gives all eigenvalues of `g`.
* `New.rankInner_greenCuspidal_mulMoebius`: the inner product on GL_{[L:k]}(k) of C_η
  (`New.Hall.greenCuspidal`) with B·μ (`New.Hall.mulMoebius`) is the mean over z ∈ L^× of conj η(φz)
  times B at multiplication by z.

Notions from other files:
* `New.Hall.IsCuspidal`: F is cuspidal when its average over block triangular endomorphisms with
  diagonal blocks a, b vanishes whenever both a and b have nonzero dimension.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ of 𝟙, multiplied in the induction product by the constant
  function 𝟙.

## Relation to the literature

Known result: Brauer lift is a virtual character; cuspidal times Steinberg is induced from a torus.
Brauer induction is not used here. The character induced from the Coxeter torus is instead divided
by the Steinberg character, read as a Möbius function on semisimple classes compatibly with the
Galois action, and only the vanishing half of Crapo's theorem is used. Source: Green 1955, Thm 1; T.
A. Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; R. Carter, Finite groups of Lie type (1985), for
Steinberg times a torus character; P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem, for the vanishing of the Möbius number off semisimple modules.

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-! ## Crapo's lemma, the inverse μ of 𝟙, and cuspidality of C_η -/

namespace New.Hall

open _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.LinearMap _root_.ComplexConjugate _root_.Module.End _root_.Polynomial

open scoped _root_.Classical in
/-- A form of Crapo's complementation theorem. Let `μ` be a function on a finite modular lattice
whose sum over the elements below `X` vanishes for every `X ≠ ⊥`. If `μ ⊤ ≠ 0`, every element
has a complement. -/
lemma crapo_complementation {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [Fintype L] {μ : L → ℂ} (h_sum : ∀ X ≠ ⊥, ∑ U : L with U ≤ X, μ U = 0) (h_ne : μ ⊤ ≠ 0)
    (W : L) : IsComplemented W := by
  -- Take `C` maximal among the elements disjoint from `W`; we show that `W ⊔ C = ⊤`.
  obtain ⟨C, hC, h_max⟩ : ∃ C : L, Maximal (Disjoint W) C :=
    exists_maximal_of_wellFoundedGT (Disjoint W) ⟨⊥, disjoint_bot_right⟩
  refine ⟨C, hC, codisjoint_iff_le_sup.mpr ?_⟩
  by_contra h_top
  apply h_ne
  -- By induction on `U`, `μ U = 0` unless `U ≤ W ⊔ C`.
  suffices h_vanish : ∀ U : L, ¬U ≤ W ⊔ C → μ U = 0 from h_vanish ⊤ h_top
  intro U hU
  induction U using WellFoundedLT.induction with | ind U ih => ?_
  -- If `U ⊓ (W ⊔ C) = ⊥` then `W` is disjoint from `C ⊔ U` (modularity), so `U ≤ C` by maximality.
  have meet_ne : U ⊓ (W ⊔ C) ≠ ⊥ := by
    grind [disjoint_iff, le_sup_left, le_sup_right,
      hC.disjoint_sup_right_of_disjoint_sup_left (c := U)]
  -- The sums of `μ` below `U` and below `U ⊓ (W ⊔ C)` vanish; by `ih` their difference is `μ U`.
  have h_sub : ({A | A ≤ U ⊓ (W ⊔ C)} : Finset L) ⊆ ({A | A ≤ U} : Finset L) := by
    grind [le_inf_iff]
  rw [← h_sum U (ne_bot_of_le_ne_bot meet_ne inf_le_left), ← sum_sdiff h_sub, h_sum _ meet_ne,
    sum_eq_single U]
  · rw [add_zero]
  · -- an `A < U` outside `U ⊓ (W ⊔ C)` is not below `W ⊔ C`, so `μ A = 0` by `ih`
    grind [Ne.lt_of_le, le_inf_iff]
  · -- `U` itself lies in the difference, as `¬U ≤ W ⊔ C`
    grind [le_inf_iff]

variable {k V K : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {g : End k V} {o : SimClass k} (B : Hall k) [Field K] [Algebra k K] (η : K → ℂ)

/-! ### The inverse of the constant function -/

/-- `μ` is inverse to `New.Hall.constOne`; at `g` this reads: the sum of `μ (g|W)` over the stable
subspaces `W` is `1` in dimension `0` and `0` otherwise. -/
lemma moebius_mul_constOne : moebius * constOne = (1 : Hall k) := by grind [isUnit_constOne]

/-- At the class of `g`, the sum of `μ (g|W)` over the `g`-stable subspaces `W` is the value of the
unit `1` of `New.Hall k` at the class of `g`. -/
lemma sum_moebius_simClassOf_endOnSub :
    ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) = (1 : Hall k) (simClassOf g) := by
  rw [← moebius_mul_constOne]
  simp [mul_simClassOf, finsum_eq_sum_of_fintype]

/-- An endomorphism at whose class `μ` does not vanish is semisimple. -/
lemma isSemisimple_of_moebius_ne_zero (h_mu_ne : moebius (simClassOf g) ≠ 0) : g.IsSemisimple := by
  classical
  -- Apply `crapo_complementation` to the (modular, finite) lattice of `g`-stable subspaces, with
  -- the function `U ↦ μ (simClassOf (endOnSub U))`: every stable subspace has a stable complement.
  have h_modular : IsModularLattice g.invtSubmodule :=
    ⟨fun y ↦ sup_inf_le_assoc_of_le (y : Submodule k V)⟩
  let fintype_invt : Fintype g.invtSubmodule := fintypeStableSubspace
  refine isSemisimple_iff'.mpr
    (crapo_complementation (μ := fun U ↦ moebius (simClassOf (endOnSub U))) (fun X hX ↦ ?_) ?_)
  · -- The sum over `U ≤ X` is that of `sum_moebius_simClassOf_endOnSub` for `endOnSub X`, which is
    -- `0` for `X ≠ ⊥`; `sum_comap` matches the stable subspaces of `X` with the stable `U ≤ X`.
    have h_subtype : ∀ v : (X : Submodule k V),
        (X : Submodule k V).subtype (endOnSub X v) = g ((X : Submodule k V).subtype v) := by aesop
    have h_reindex (F : StableSubspace (endOnSub X) → ℂ) :
        ∑ W, F W = ∑ U : StableSubspace g, if (U : Submodule k V) ≤ X then
          F (comap (X : Submodule k V).subtype h_subtype U) else 0 := by
      simpa [sum_filter] using sum_comap (g := endOnSub X) (X : Submodule k V).subtype h_subtype F
    -- The sum of the statement, over `g.invtSubmodule`, is the same sum over `StableSubspace g`.
    show ∑ U ∈ univ.filter fun U : StableSubspace g ↦ U.val ≤ X.val,
      moebius (simClassOf U.endOnSub) = 0
    simpa +contextual [hX, h_reindex, sum_filter] using sum_moebius_simClassOf_endOnSub
      (g := endOnSub X)
  · -- The restriction of `g` to `⊤` is similar to `g`.
    have h_top : simClassOf (endOnSub (⊤ : g.invtSubmodule)) = simClassOf g :=
      simClassOf_eq_of_equiv topEquiv fun _ ↦ rfl
    rwa [h_top]

@[simp]
lemma moebius_eq_one_of_dim_eq_zero (h_dim : o.dim = 0) : moebius o = 1 := by
  simpa [h_dim] using congrFun (moebius_mul_constOne (k := k)) o

/-- Let μ (`moebius`) be the inverse of the constant class function 1 for the parabolic-induction
product on similarity classes over the finite field k. For any class function `B`, the average of
the pointwise product `B μ` over the block triangular endomorphisms with diagonal blocks `a`, `b` is
`μ a * μ b * B (b ⊕ a)`. Here `b ⊕ a` is the block diagonal map of the chosen representatives of `b`
and `a`. -/
@[simp ↓]
lemma blockAverage_mulMoebius (a b : SimClass k) :
    B.mulMoebius.blockAverage a b =
      moebius a * moebius b * B (simClassOf (b.out.snd.prodMap a.out.snd)) := by
  -- First `δ moebius = moebius ⊗ moebius` for `δ = blockAverage`: cancel the unit `constOne` in
  -- each of the two variables. By the Mackey formula `blockAverage_mul` and `δ 𝟙 = 𝟙 ⊗ 𝟙`, the left
  -- side becomes `δ (moebius * 𝟙) = δ 1`; this and the right side `(moebius * 𝟙) ⊗ (moebius * 𝟙)`
  -- are `1 ⊗ 1`.
  have delta_eq : blockAverage moebius a = moebius a • moebius := by
    refine isUnit_constOne.mul_right_cancel (ext fun _ y ↦ ?_)
    let F : Hall k := fun c ↦ (blockAverage moebius c * constOne : Hall k) (simClassOf y)
    let F' : Hall k := fun c ↦ (moebius c • moebius * constOne : Hall k) (simClassOf y)
    suffices key : F * constOne = F' * constOne from
      congrFun (isUnit_constOne.mul_right_cancel key) a
    ext _ x
    have h_mackey : (moebius * constOne).blockAverage (simClassOf x) (simClassOf y) =
        ∑ A : StableSubspace x, (moebius.blockAverage (simClassOf A.endOnSub) *
          constOne.blockAverage (simClassOf A.endOnQuot)) (simClassOf y) :=
      blockAverage_mul moebius constOne x y
    simp_all [F, F', blockAverage_simClassOf, ite_and, ← mul_sum, mul_simClassOf,
      finsum_eq_sum_of_fintype, sum_moebius_simClassOf_endOnSub]
  -- So it suffices that `B` agrees at a block triangular map and at `b ⊕ a` whenever `moebius` does
  -- not vanish at the former.
  have h_mu_ab : moebius a * moebius b = moebius.blockAverage a b := by simp [delta_eq]
  rw [h_mu_ab, blockAverage, blockAverage, mul_comm, ← finMean_const_mul]
  congr! 2 with x
  simp only [mul_eq_mul_right_iff, or_iff_not_imp_right]
  intro h_ne
  -- Then that map, say `g`, is semisimple, so the second factor has a stable complement `C`.
  have h_inv_prod : (⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤ ∈
      invtSubmodule (blockTriangularEnd a.out.snd b.out.snd x) := fun v ↦ by aesop
  obtain ⟨C, C_inv, hC⟩ : ∃ C : Submodule k ((Fin b.out.fst → k) × (Fin a.out.fst → k)),
      C ∈ invtSubmodule (blockTriangularEnd a.out.snd b.out.snd x) ∧
        IsCompl ((⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤) C :=
    isSemisimple_iff.mp (isSemisimple_of_moebius_ne_zero h_ne) _ h_inv_prod
  -- As `C` is stable, the projection `p` onto `⊥ × ⊤` along `C` satisfies `p ∘ g ∘ p = p ∘ g`.
  have proj_comm :
      projection _ C hC ∘ₗ blockTriangularEnd a.out.snd b.out.snd x ∘ₗ projection _ C hC =
      projection _ C hC ∘ₗ blockTriangularEnd a.out.snd b.out.snd x :=
    (isIdempotentElem_projection hC).ker_mem_invtSubmodule_iff.mp (by simpa using C_inv)
  have proj_mem : ∀ v, projection _ C hC v ∈ (⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤ :=
    projection_apply_mem hC
  -- The first coordinate, paired with the projection `p`, conjugates `g` to `b ⊕ a`.
  refine congrArg B (simClassOf_eq_of_equiv
    (.ofInjectiveEndo (.prod (fst k (Fin b.out.fst → k) (Fin a.out.fst → k))
      (snd k (Fin b.out.fst → k) (Fin a.out.fst → k) ∘ₗ projection _ _ hC)) ?_) ?_)
  · -- the map is injective
    simp_all [injective_iff_map_eq_zero, Prod.ext_iff, mem_prod, DFunLike.ext_iff,
      projection_apply_of_mem_left]
  · -- and it conjugates the block triangular map to `b ⊕ a`; `↓`: membership in `⊥.prod ⊤` has
    -- to be split before the other lemmas act
    simp_all [Prod.ext_iff, ↓mem_prod, DFunLike.ext_iff, projection_apply_of_mem_left]

/-- `μ` takes real values: each value is its own complex conjugate. -/
@[simp]
lemma conj_moebius : ∀ c : SimClass k, conj (moebius c) = moebius c := by
  -- The values of `constOne` and `1` are real, so `conj moebius` is an inverse of `constOne` as
  -- well.
  let μ' : Hall k := fun c ↦ conj (moebius c)
  have h_inv : μ' * constOne = moebius * constOne := ext fun _ y ↦ by
    simp [μ', ← map_sum, mul_simClassOf, finsum_eq_sum_of_fintype, sum_moebius_simClassOf_endOnSub]
  exact congrFun (isUnit_constOne.mul_right_cancel h_inv)

/-! ### The cuspidal function attached to `η` -/

/-- The induction product of `New.Hall.greenCuspidal k η` with the constant function
`New.Hall.constOne` is minus the eigenvalue sum `New.Hall.brauerLift k η`. -/
@[simp]
lemma greenCuspidal_mul_constOne : greenCuspidal k η * constOne = -brauerLift k η := by
  -- It suffices that `greenCuspidal k η = -(moebius * brauerLift k η)`; multiply by `constOne`.
  suffices key : greenCuspidal k η + moebius * brauerLift k η = 0 by grind [moebius_mul_constOne]
  ext _ g
  -- `β = brauerLift k η` is additive, `β (g|W) + β (g|V/W) = β g`, so the two sums over stable `W`
  -- add up to `β g * ∑ W, moebius (g|W) = β g * 1 g`, which is `0` (in dimension `0` since
  -- `β g = 0`).
  calc
    _ = brauerLift k η (simClassOf g) *
        ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) := by
      -- termwise: `β (g|W) μ (g|W) + μ (g|W) β (g|V/W) = β g μ (g|W)`
      suffices h_terms : ∀ W : StableSubspace g,
          (brauerLift k η).mulMoebius (simClassOf W.endOnSub) +
              moebius (simClassOf W.endOnSub) * ((W.endOnQuot.charpoly.aroots K).map η).sum =
            (((charpoly g).aroots K).map η).sum * moebius (simClassOf W.endOnSub) by
        simpa [← sum_add_distrib, mul_sum, greenCuspidal, mul_simClassOf,
          finsum_eq_sum_of_fintype] using sum_congr rfl fun W _ ↦ h_terms W
      intro W
      simp [← charpoly_endOnSub_mul_endOnQuot _ W, field, charpoly_monic, Monic.ne_zero, aroots_mul]
    _ = 0 := by simp +contextual [← g.charpoly_natDegree, sum_moebius_simClassOf_endOnSub,
      charpoly_monic]

end New.Hall

namespace New

/-!
## Supports of cuspidal class functions

Idea: the Fitting decomposition for an irreducible factor of the characteristic polynomial makes all
block triangular maps with the two given diagonal blocks similar.
-/

section CuspidalSupport

open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.LinearMap _root_.Module _root_.Multiset _root_.Submodule _root_.GRHReadable.New.StableSubspace

variable {k K V : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  (η η' : K → ℂ) [AddCommGroup V] [Module k V] [Module.Finite k V] {g : End k V}

omit [Finite k] in
/-- If `P(g)` is nilpotent, with `P` monic irreducible, the characteristic polynomial of `g` is a
power of `P`. -/
lemma charpoly_eq_pow_of_isNilpotent {P : k[X]} (hP_irred : Irreducible P) (hP_monic : Monic P)
    (h_nilp : IsNilpotent (aeval g P)) :
    charpoly g = P ^ (finrank k V / P.natDegree) := by
  -- `charpoly g` divides `(charpoly P(g)).comp P`, and `charpoly P(g) = X ^ finrank k V`
  have h_dvd : charpoly g ∣ P ^ finrank k V := by
    -- `↓`: `aeval_algHom_apply` has to act before `toMatrixAlgEquiv` is unfolded
    simpa [↓aeval_algHom_apply, toMatrixAlgEquiv, h_nilp.charpoly_eq_X_pow_finrank] using
      charpoly_dvd_charpoly_aeval_comp (Y := g.toMatrixAlgEquiv (finBasis k V)) P
  -- a monic divisor of a power of the prime `P` is a power of `P`; compare degrees
  obtain ⟨j, -, hj⟩ : ∃ j ≤ finrank k V, Associated (charpoly g) (P ^ j) :=
    (dvd_prime_pow hP_irred.prime _).mp h_dvd
  have h_eq : charpoly g = P ^ j :=
    eq_of_monic_of_associated (charpoly_monic g) (hP_monic.pow j) hj
  have h_deg : finrank k V = j * P.natDegree := by
    rw [← charpoly_natDegree g, h_eq, natDegree_pow]
  rw [h_eq, h_deg, Nat.mul_div_cancel _ hP_irred.natDegree_pos]

end CuspidalSupport

/-!
## Values of μ and C_η at multiplication by a field generator

Let z generate a finite extension F = k[z] of k; class functions are evaluated at multiplication by
z.
-/

section CuspidalAtScalars

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.Polynomial _root_.Fintype _root_.Algebra _root_.minpoly _root_.Lagrange _root_.Submodule _root_.GRHReadable.New.StableSubspace _root_.Matrix.GeneralLinearGroup

attribute [local instance low] Fintype.ofFinite

variable {k K F V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field F] [Finite F]
  [Algebra k F]
  (z : PowerBasis k F) [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
  [Module.Finite k V] [Module.Finite F V]

open _root_.Classical in
/-- Let `g` be an endomorphism of a finite space `V` and `U ≠ V` a `g`-stable subspace. The sum of
μ at the classes of `g` on `V/W`, over the `g`-stable subspaces `W ⊇ U`, is `0`. -/
private lemma sum_moebius_endOnQuot_eq_zero_of_ne_top [Finite V] {g : Module.End k V}
    (U : StableSubspace g) (hU : (U : Submodule k V) ≠ ⊤) :
    ∑ W : StableSubspace g with (U : Submodule k V) ≤ W.1,
      moebius (simClassOf W.endOnQuot) = 0 := by
  -- The stable subspaces above `U` are those of `V/U`, so this sum is
  -- `(constOne * moebius)(V/U) = 0`.
  have h_mkQ_comm (x : V) :
      (U : Submodule k V).mkQ (g x) = U.endOnQuot ((U : Submodule k V).mkQ x) := rfl
  have h_quo : ∑ W : StableSubspace g with (U : Submodule k V).mkQ.ker ≤ W.1,
      moebius (simClassOf W.endOnQuot) =
        (constOne * moebius : Hall k) (simClassOf U.endOnQuot) := by
    refine (sum_comap (U : Submodule k V).mkQ (g' := U.endOnQuot) h_mkQ_comm _).trans ?_
    simp [mul_simClassOf, finsum_eq_sum_of_fintype]
  rw [mul_comm constOne, moebius_mul_constOne] at h_quo
  simpa [hU, finrank_zero_iff] using h_quo

/-- Let `F = k[z]` be a finite field extension of the finite field `k`, given by a power basis `z`,
and let `Q` be the number of elements of `F`. Let `V` be an `F`-space of dimension `d`, let
`N = ∏_{0≤i<d} (X − Q^i)`, and let `g` be multiplication by `z` on `V`, viewed as a `k`-linear
endomorphism. Then `moebius` (the inverse μ of the constant function 𝟙 under the induction product
on functions of similarity classes) takes the value `N(0)` at the class of `g`, and
`greenCuspidal k η` (the class function `C_η = (β_η·μ) ∗ 𝟙`) takes the value `−N′(1)` times the sum
of `η` over the roots in `K` of the minimal polynomial of `z`. -/
lemma moebius_and_greenCuspidal_lsmul (η : K → ℂ) :
    let N : ℂ[X] := nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)
    let g : Module.End k V := lsmul k k V z.gen
    moebius (simClassOf g) = N.eval 0 ∧
    greenCuspidal k η (simClassOf g) =
      -(((minpoly k z.gen).aroots K).map η).sum * N.derivative.eval 1 := by
  classical
  -- With `m = finrank F V`, `Q = |F|`: the polynomial `M = ∑_W μ(V/W) X ^ dim W` is monic of degree
  -- `m` and vanishes at `Q ^ j`, `j < m`, so `M = N`; both values are read off from `M`.
  intro N g
  have h_finite_V : Finite V := finite_of_finite k
  -- As `z.gen` generates `F`, a `g`-stable `k`-subspace is an `F`-subspace.
  let S (W : StableSubspace g) : Submodule F V :=
    { toAddSubmonoid := (W : Submodule k V).toAddSubmonoid
      smul_mem' := fun c x hx ↦ by
        obtain ⟨p, rfl⟩ : ∃ p : k[X], c = aeval z.gen p := z.exists_eq_aeval' c
        exact aeval_apply_smul_mem_of_le_comap' hx _ _ W.property }
  let M : ℂ[X] := ∑ W, monomial (finrank F (S W)) (moebius (simClassOf W.endOnQuot))
  -- `M` and `N` agree in degrees `≥ m`: there only `W = ⊤` contributes to `M`, giving `X ^ m`.
  have h_coeff (n : ℕ) (hn : finrank F V ≤ n) : (N - M).coeff n = 0 := by
    let W_top : StableSubspace g := ⟨⊤, fun _ _ ↦ Submodule.mem_top⟩
    have hS_top : S W_top = ⊤ := Submodule.ext fun _ ↦ by simp [S, W_top]
    have hN_monic : N.IsMonicOfDegree (finrank F V) := ⟨by simp [N], nodal_monic⟩
    rw [coeff_sub, ← (isMonicOfDegree_monomial_one _).coeff_eq hN_monic hn, finsetSum_coeff,
      Fintype.sum_eq_single W_top, hS_top, finrank_top]
    · simp [coeff_monomial, finrank_zero_iff, W_top]
    · intro W hW
      have h_lt : finrank F (S W) < finrank F V :=
        (S W).finrank_lt fun h ↦ hW (Subtype.ext (top_unique h.ge))
      rw [coeff_monomial, ite_eq_right (h_lt.trans_le hn).ne]
  -- `|W| ^ j` counts the `j`-tuples `v` in `W`; for `j < m` no `v` spans `V`.
  have h_root (j : ℕ) (hj : j < finrank F V) : M.eval ((Nat.card F ^ j : ℕ) : ℂ) = 0 := by
    have h_count (W : StableSubspace g) : ((Nat.card F ^ j : ℕ) : ℂ) ^ finrank F (S W) =
        ∑ v : Fin j → V, if span F (.range v) ≤ S W then 1 else 0 := by
      rw [← Nat.cast_pow, pow_right_comm, ← natCard_eq_pow_finrank]
      simp_rw [Nat.card_eq_fintype_card, Nat.cast_pow, Fintype.card_subtype, ← sum_boole,
        Fintype.sum_pow, Fintype.prod_boole, span_le, Set.range_subset_iff, SetLike.mem_coe]
      congr!
    simp_rw [M, eval_finsetSum, eval_monomial, h_count, mul_sum]
    rw [sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    -- The span `U` of `v` is a stable subspace other than `V`, as `j < m`.
    let U : StableSubspace g := ⟨(span F (.range v)).restrictScalars k, by aesop⟩
    have hU_ne : (U : Submodule k V) ≠ ⊤ := by simp [U, mt finrank_le_of_span_eq_top, hj]
    have h_le_iff (W : StableSubspace g) :
        span F (.range v) ≤ S W ↔ (U : Submodule k V) ≤ W := Iff.rfl
    simpa [sum_filter, h_le_iff] using sum_moebius_endOnQuot_eq_zero_of_ne_top U hU_ne
  -- `N - M` has degree `< m` and vanishes at the `m` distinct points `Q ^ j`.
  have h_deg : (N - M).degree < #(range (finrank F V)) := by
    simpa [Finset.card_range, degree_lt_iff_coeff_zero] using h_coeff
  have hN : N = M :=
    eq_of_degree_sub_lt_of_eval_index_eq _
      (Nat.cast_injective.comp (Nat.pow_right_injective Finite.one_lt_card)).injOn h_deg
      fun j hj ↦ (eval_nodal_at_node hj).trans (h_root j (mem_range.mp hj)).symm
  rw [hN]
  constructor
  · -- In `moebius = 1 * moebius` and in `M(0)` only `W = ⊥` contributes.
    have hS_subsingleton (W : StableSubspace g) :
        Subsingleton (S W) ↔ Subsingleton (W : Submodule k V) := Iff.rfl
    rw [← one_mul moebius]
    simp [M, zero_pow_eq, finrank_zero_iff, mul_simClassOf, finsum_eq_sum_of_fintype,
      eval_finsetSum, hS_subsingleton]
  · -- On `W` the characteristic polynomial is the `dim W`-th power of the minimal polynomial.
    have h_brauer (W : StableSubspace g) : brauerLift k η (simClassOf W.endOnSub) =
        finrank F (S W) * (((minpoly k z.gen).aroots K).map η).sum := by
      change brauerLift k η (simClassOf (lsmul k k (S W) z.gen)) = _
      simp [z.finrank, ← finrank_mul_finrank k F, z.dim_pos.ne', monic z.isIntegral_gen,
        charpoly_eq_pow_of_isNilpotent (irreducible z.isIntegral_gen), Multiset.map_nsmul,
        Multiset.sum_nsmul]
    -- `moebius` is inverse to `constOne`; expand the product over `W` and compare with `M'(1)`.
    have h_cusp : greenCuspidal k η = -brauerLift k η * moebius := by
      grind [moebius_mul_constOne, greenCuspidal_mul_constOne η]
    -- `h_brauer` is applied before `simp` unfolds `brauerLift` (hence `↓`).
    simp [M, h_cusp, ↓h_brauer, derivative_monomial, mul_sum, mul_simClassOf,
      finsum_eq_sum_of_fintype, eval_finsetSum]
    -- The two sums agree term by term up to the order of the factors.
    ac_rfl

/-- Let F = k[z] have Q elements and let V be an F-space of dimension d. At multiplication by z
on V, μ = 𝟙⁻¹ takes the value N(0), where N = ∏_{0≤i<d} (X − Q^i). -/
lemma moebius_simClassOf_lsmul :
    moebius (simClassOf (lsmul k k V z.gen)) =
      (nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)).eval 0 :=
  (moebius_and_greenCuspidal_lsmul (K := k) z fun _ : k ↦ (0 : ℂ)).1

/-- Let F = k[z] have Q elements and let V be an F-space of dimension d. At multiplication by z
on V, C_η takes the value −N′(1) times the sum of η over the roots in K of the minimal polynomial
of z, where N = ∏_{0≤i<d} (X − Q^i). -/
private lemma greenCuspidal_simClassOf_lsmul (η : K → ℂ) :
    greenCuspidal k η (simClassOf (lsmul k k V z.gen)) =
      -(((minpoly k z.gen).aroots K).map η).sum *
        (nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)).derivative.eval 1 :=
  (moebius_and_greenCuspidal_lsmul z η).2

/-- Let k be a finite field, μ (`moebius`) the inverse of the constant class function 𝟙 for the
parabolic-induction product ∗, and C_η = `greenCuspidal k η` = (β_η·μ) ∗ 𝟙 for η : K → ℂ, where β_η
is the eigenvalue sum of η. Let F = k[z] and V a non-zero finite-dimensional F-space. Then the value
of the pointwise product C_η·μ at multiplication by z on V, times #V - 1, is the sum of η over the
roots in K of the minimal polynomial of z, times the order of the centraliser of z in GL_k(V). -/
lemma mulMoebius_greenCuspidal_lsmul (η : K → ℂ) [Nontrivial V] :
    (greenCuspidal k η).mulMoebius (simClassOf (lsmul k k V z.gen)) * (Nat.card V - 1 : ℕ) =
      (((minpoly k z.gen).aroots K).map η).sum *
        Nat.card {e : V ≃ₗ[k] V // ∀ x : V, e (z.gen • x) = z.gen • e x} := by
  -- As `z.gen` generates `F`, the `k`-automorphisms of `V` that commute with it are `F`-linear.
  have h_F_linear (f : V ≃ₗ[k] V) (hf : ∀ x : V, f (z.gen • x) = z.gen • f x) (c : F) :
      ∀ x : V, f (c • x) = c • f x := by
    induction eq_top_iff.mp z.adjoin_gen_eq_top c using adjoin_induction with
    | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
    | algebraMap r => simp
    | add a b _ _ ha hb => simp [add_smul, ha, hb]
    | mul a b _ _ ha hb => simp [mul_smul, ha, hb]
  -- The `F`-linear automorphisms of `V` are the `k`-linear ones that commute with `z.gen`.
  let restrictScalarsEquiv : LinearMap.GeneralLinearGroup F V ≃
      {e : V ≃ₗ[k] V // ∀ x, e (z.gen • x) = z.gen • e x} :=
    .mk (fun g ↦ ⟨g.toLinearEquiv.restrictScalars k, by simp⟩) fun ⟨f, hf⟩ ↦
      .ofLinearEquiv { f with map_smul' := h_F_linear f hf }
  have h_card : Nat.card (GL (Fin (finrank F V)) F) =
      Nat.card {e : V ≃ₗ[k] V // ∀ x, e (z.gen • x) = z.gen • e x} :=
    Nat.card_congr ((toLin' (finBasis F V)).toEquiv.trans restrictScalarsEquiv)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, finrank F V = m + 1 := Nat.exists_eq_add_one.mpr finrank_pos
  -- With `N = (∏_{i<m} (X - Q ^ (i + 1))) (X - 1)`, `moebius_simClassOf_lsmul` and
  -- `greenCuspidal_simClassOf_lsmul` give the left side through `N'(1) = ∏_{i<m} (1 - Q ^ (i + 1))`
  -- and `N(0) = ∏_{i≤m} (-Q ^ i)`; compare with `card_GL_eq_prod`.
  simp_rw [mulMoebius, moebius_simClassOf_lsmul z, greenCuspidal_simClassOf_lsmul z η]
  rw [natCard_eq_pow_finrank (K := F) (V := V), eq_comm, ← h_card, card_GL_eq_prod, hm, nodal,
    prod_range_succ']
  -- With `s` the sum of `η` over the roots and `Q = |F|`, both sides are the following product.
  have h_regroup (s Q : ℂ) : s * ((-1) ^ m * ((∏ x ∈ range m, Q ^ x) * Q ^ m *
        ((∏ x ∈ range m, (1 - Q ^ x * Q)) * (1 - Q ^ m * Q)))) =
      (s * ∏ x ∈ range m, (1 - Q ^ x * Q)) * ((-1) ^ m * ((∏ x ∈ range m, Q ^ x) * Q ^ m)) *
        (1 - Q ^ m * Q) := by
    ring
  -- Write every factor in the form `1 - Q ^ j`; the two exclusions keep `simp` from undoing this.
  simpa [eval_prod, pow_succ, prod_range_succ, ← neg_sub (1 : ℂ), -neg_sub,
    -Nat.card_eq_fintype_card, prod_neg, prod_mul_distrib] using h_regroup _ _

end CuspidalAtScalars

/-!
## The inner product of C_η with B·μ

Let L be a finite extension of the finite field k, and let φ be a k-embedding of L into a field K.
Let η be a function K → ℂ.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.faithfulChar_injective _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

section GreenTau

open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.IsAlgClosed _root_.FiniteField _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.minpoly _root_.Multiset _root_.Module _root_.UniqueFactorizationMonoid _root_.ComplexConjugate _root_.AdjoinRoot

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

lemma greenTau_eq_zero_of_dim_ne (c : SimClass k) (hc : c.dim ≠ P.natDegree) :
    greenTau T P c = 0 := by
  simp [hc, greenTau]

end GreenTau

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

section LabelDegree

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Hall _root_.Fintype _root_.ComplexOrder _root_.LinearMap _root_.Matrix.GeneralLinearGroup _root_.LinearMap.GeneralLinearGroup

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

/-- For a real number q > 1 and m : ℕ, (q - m) q^m ∏_{i<m} q^i ≤ q ∏_{i<m} (q^(i+1) - 1). Divided by
q^(m+1) ∏_{i<m} q^i, this says that ∏_{i<m} (1 - q^(-(i+1))) is at least 1 - m/q. -/
lemma _root_.GRHReadable.sub_mul_pow_mul_prod_le_mul_prod {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i ≤
      q * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- One more factor on each side; it suffices that `q - m ≤ q ^ (m + 1)`.
    have h_factor_nonneg : 0 ≤ q ^ (m + 1) - 1 := sub_nonneg.2 (one_le_pow₀ hq.le)
    have h_key : (q - (m + 1)) * q ^ (m + 1) ≤ (q - m) * (q ^ (m + 1) - 1) := by
      nlinarith [le_self_pow₀ hq.le m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast [Finset.prod_range_succ]
    calc (q - (m + 1)) * q ^ (m + 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m)
        ≤ (q - m) * (q ^ (m + 1) - 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m) := by gcongr
      _ = (q - m) * q ^ m * (∏ i ∈ Finset.range m, q ^ i) * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) := by gcongr
      _ = q * ((∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

/-- The pointwise product `mulMoebius` with `moebius` of Green's cuspidal function
`greenCuspidal k η` at the identity of `Fin d → k`, times `q ^ d - 1` with `q = |k|`, is `η 1` times
the order of `GL_d(k)`. This is `mulMoebius_greenCuspidal_lsmul` at the generator `1`. -/
private lemma mulMoebius_greenCuspidal_one_mul (d : ℕ) [NeZero d] (η : K → ℂ) :
    (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin d → k))) * (Nat.card k ^ d - 1) =
      η 1 * Nat.card (End k (Fin d → k))ˣ := by
  have h := mulMoebius_greenCuspidal_lsmul (V := Fin d → k) (powerBasisOne k) η
  simp [minpoly.eq_X_sub_C'] at h
  simpa [powerBasisOne, Nat.card_fun, ← Nat.card_congr (generalLinearEquiv ..).1] using h

omit [IsFaithfulMulChar K T] in
/-- Let `δ` be the indicator function of the identity classes and `q = |k|`. Pairing with
`δ.mulMoebius`, a factor `τ_P` of degree `d = deg P` in front of `F` multiplies the pairing by
`(-1) ^ d / (q ^ d - 1)`. -/
private lemma rankInner_greenTau_mul_mulMoebius (P : Polynomial k) (hP : Irreducible P) (m : ℕ)
    (F : Hall k) :
    rankInner (P.natDegree + m) (greenTau T P * F) (identityIndicator k).mulMoebius *
        (Nat.card k ^ P.natDegree - 1 : ℕ) =
      (-1) ^ P.natDegree * rankInner m F (identityIndicator k).mulMoebius := by
  classical
  have h_deg_ne : NeZero P.natDegree := .of_pos hP.natDegree_pos
  have h_mulMu_one (η : K → ℂ) :
      (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin P.natDegree → k))) *
          (Nat.card k ^ P.natDegree - 1) =
        η 1 * Nat.card (End k (Fin P.natDegree → k))ˣ :=
    mulMoebius_greenCuspidal_one_mul K P.natDegree η
  -- Move `τ_P` to the other side of the pairing by adjunction. Conjugating turns the conjugates in
  -- `rankInner` into plain values; on both sides only the identity classes contribute.
  rw [rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne, ← star_inj]
  simp [identityIndicator, skew, greenTau, field, ite_div, ite_and, forall_and,
    LinearMap.ext_iff (M := _ × _), rankInner, finMean, finsum_eq_sum_of_fintype,
    simClassOf_out_eq_one_iff] at h_mulMu_one ⊢
  -- The goal now reads `F(1) C(1) μ(1) μ'(1) (q ^ d - 1) = F(1) μ'(1) |GL_d|`, where `C` is
  -- `greenCuspidal k θ_x` and `μ`, `μ'` are `moebius` at the identities of rank `d`, `m`.
  -- This is `h_mulMu_one` at `η = θ_x`, where `θ_x 1 = 1`, multiplied by `F(1) μ'(1)`.
  set one : SimClass k := simClassOf (1 : End k (Fin P.natDegree → k))
  set one_m : SimClass k := simClassOf (1 : End k (Fin m → k))
  have h_theta_one :
      greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P)) one *
          moebius one * ((Nat.card k : ℂ) ^ P.natDegree - 1) =
        Fintype.card (End k (Fin P.natDegree → k))ˣ := by
    rw [h_mulMu_one, map_one, one_mul]
  linear_combination (F one_m * moebius one_m) * h_theta_one

/-- Let `c` be a label of degree `r`, `q = |k|` and `δ` the indicator function of the identity
classes. There is a natural number `B ≤ q ^ r` such that the pairing of `labelChar T c` with
`δ.mulMoebius` in rank `r`, times `B`, is `(-1) ^ r`. -/
private lemma exists_le_rankInner_labelChar_mul_eq (hc : IsLabel r c) :
    ∃ B ≤ Nat.card k ^ r,
      rankInner r (labelChar T c) (identityIndicator k).mulMoebius * B = (-1) ^ r := by
  classical
  -- Induction over the irreducible factors, each contributing `q ^ deg P - 1` to `B`.
  refine hc.induction_irreducible_mul K ⟨1, ?_⟩ fun P m c' _ξ hm hP _hP_coeff _hξ ih ↦ ?_
  · simp [identityIndicator, mulMoebius, moebius_eq_one_of_dim_eq_zero, rankInner, finMean,
      finsum_eq_sum_of_fintype, simClassOf_out_eq_one_iff, eq_iff_true_of_subsingleton]
  obtain ⟨B, hB, h_pair⟩ := ih
  refine ⟨(Nat.card k ^ P.natDegree - 1) * B, ?_, ?_⟩
  · grw [pow_add, hB, Nat.sub_le]
  · rw [map_mul, labelChar_eq_greenTau T hP hm, Nat.cast_mul, ← mul_assoc,
      rankInner_greenTau_mul_mulMoebius K P hP, mul_assoc, h_pair, pow_add]

/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), and let `c` be a label of degree `r = card n`, i.e. a monic squarefree
polynomial over `k` of degree `r` with nonzero constant term. Let `q = |k|`, and let
`Ξ = labelChar T c` be the class function on `GL n k` obtained by parabolic induction from the
product of Green's functions `τ_P` over the monic irreducible factors `P` of `c`. (a) The real part
of `Ξ(1)` is non-negative. (b) `Ξ(1) conj Ξ(1) / |GL n k|` is at least `(1 - r / q) / q ^ r` in the
order of `ℂ`, so it is a real number. These bounds are consequences of the degree formula of Green
and Deligne–Lusztig for the characters attached to labels; the exact degree is not stated here. -/
lemma labelChar_degree_bounds_oai [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by
  classical
  -- With `q = |k|`, `r = |n|`: the value at `1` is `|GL| / (B ∏_(i<r) q ^ i)` for a natural number
  -- `B ≤ q ^ r`. To find it, pair with `(identityIndicator k).mulMoebius`, the indicator function
  -- of the identity maps times `moebius`.
  have hq : 1 < Nat.card k := Finite.one_lt_card
  obtain ⟨B, hB, h_pair⟩ :
      ∃ B ≤ Nat.card k ^ card n,
        rankInner (card n) (labelChar T c) (identityIndicator k).mulMoebius * B = (-1) ^ card n :=
    exists_le_rankInner_labelChar_mul_eq K hc
  -- `B = 0` would make the left side of `h_pair` vanish.
  have hB₀ : B ≠ 0 := by
    rintro rfl
    simp [eq_comm (a := (0 : ℂ))] at h_pair
  -- Only `1` contributes to the pairing, and `moebius 1 = ∏_(i<r) (-q ^ i)` by
  -- `moebius_simClassOf_lsmul`.
  let v : ℝ := Nat.card (GL n k) / B / ∏ i ∈ range (card n), (Nat.card k : ℝ) ^ i
  have value : (labelChar T c).evalGL (1 : GL n k) = v := by
    have μ_one :
        moebius (simClassOf (1 : End k (n → k))) = ∏ i ∈ range (card n), -(Nat.card k : ℂ) ^ i := by
      simpa [powerBasisOne, Lagrange.eval_nodal] using
        moebius_simClassOf_lsmul (V := n → k) (powerBasisOne k)
    rw [← finrank_pi k, rankInner_eq_classInner_simClassOf, classInner, ← star_inj] at h_pair
    -- The pairing identity now reads `Ξ(1) * ∏_(i<r) q ^ i * B = |GL|`.
    have h_value : labelChar T c (simClassOf (1 : End k (n → k))) *
        (∏ i ∈ range (card n), (Nat.card k : ℂ) ^ i) * B = Nat.card (GL n k) := by
      -- `↓`: the count of `GL n k` is rewritten before simp turns it into a count of units.
      simpa [identityIndicator, μ_one, prod_neg, field, ↓← Nat.card_congr toLin.toEquiv, finMean,
        finsum_eq_sum_of_fintype, simClassOf_out_eq_one_iff, NeZero.ne] using h_pair
    simp_all [v, ← eq_div_iff, evalGL, End.one_eq_id, prod_eq_zero_iff, NeZero.ne]
  suffices h : 0 ≤ v ∧
      (1 - card n / Nat.card k : ℝ) / Nat.card k ^ card n ≤ v / Nat.card (GL n k) * v by
    simp only [value, star_def, conj_ofReal]
    exact_mod_cast h
  rify at hq hB hB₀
  refine ⟨by positivity, ?_⟩
  -- The product inequality `∏_(i<r) (1 - q ^ (-i-1)) ≥ 1 - r / q`, with denominators cleared.
  have h_prod := sub_mul_pow_mul_prod_le_mul_prod hq (card n)
  -- Bound `B` by `q ^ r` and insert `|GL| = ∏_(i<r) q ^ i (q ^ (i + 1) - 1)`.
  unfold v
  grw [hB, hB]
  simpa [card_GL_eq_prod, field, prod_mul_distrib] using h_prod

end LabelDegree

end New

end
end GRHReadable
end

theorem solution.{u_1, u_2, u_3} : type_of% @GRHReadable.New.labelChar_degree_bounds_oai.{u_1, u_2, u_3} := @GRHReadable.New.labelChar_degree_bounds_oai.{u_1, u_2, u_3}
