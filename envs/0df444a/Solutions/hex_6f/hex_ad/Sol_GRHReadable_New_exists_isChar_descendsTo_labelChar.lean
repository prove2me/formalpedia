-- Prove2me | solution 1 for GRHReadable.New.exists_isChar_descendsTo_labelChar
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:19:57.36601+00:00
-- url     : https://prove2.me/submissions/39c3212e-f2a6-482d-aa01-791877ce223a

import Mathlib
import Definitions.hex_43.hex_98.Def_GRHReadableT043
import Definitions.hex_8d.hex_a4.Def_GRHReadableT050
import Theorems.hex_0d.hex_6f.Thm_GRHReadable_New_Hall_classInner_evalGL
import Theorems.hex_41.hex_53.Thm_GRHReadable_New_IsChar_exists_classInner_eq
import Theorems.hex_87.hex_c4.Thm_GRHReadable_New_IsChar_isClassFunction
import Theorems.hex_0b.hex_ac.Thm_GRHReadable_New_IsChar_mem_virtualChars
import Theorems.hex_ed.hex_15.Thm_GRHReadable_New_IsLabel_map
import Theorems.hex_7f.hex_f2.Thm_GRHReadable_New_exists_rankInner_labelChar_eq_finMean
import Theorems.hex_a9.hex_56.Thm_GRHReadable_New_isClassFunction_of_mem_virtualChars
import Theorems.hex_a6.hex_b5.Thm_GRHReadable_New_rankInner_greenCuspidal_mulMoebius

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

lemma finMean_sum (s : Finset ι) (f : ι → α → ℂ) :
    finMean (fun x : α ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, finMean (f i) := by
  simp [finMean_eq, s.sum_comm, sum_div]

@[simp]
lemma finMean_const [Nonempty α] (c : ℂ) : finMean (fun _ : α ↦ c) = c := by
  simp [finMean_eq]

lemma finMean_conj : finMean (fun x : α ↦ conj (f x)) = conj (finMean f) := by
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

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.Representation _root_.GRHReadable.Function _root_.Function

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

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.Representation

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

omit [Group G] in
/-- Parseval's identity: if `φ = ∑ i, ⟨χ i, φ⟩ • χ i` for the inner product `New.classInner`, then
`⟨φ, f⟩ = ∑ i, conj ⟨χ i, φ⟩ * ⟨χ i, f⟩`. -/
lemma classInner_eq_sum_of_eq_sum {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {φ : G → ℂ}
    (hφ : φ = ∑ i : ι, classInner (χ i) φ • χ i) (f : G → ℂ) :
    classInner φ f = ∑ i : ι, conj (classInner (χ i) φ) * classInner (χ i) f := by
  conv_lhs => rw [hφ, classInner]
  simp [sum_mul, finMean_sum, mul_assoc, finMean_const_mul, ← classInner.eq_1]

/-- Suppose `f = ∑ j, ⟨χ j, f⟩ • χ j` has norm `⟨f, f⟩ = 1` and `0 ≤ re (f 1)`. If the coefficient
`⟨χ i, f⟩` is a nonzero integer and `0 < re (χ i 1)`, then `f = χ i`. -/
lemma eq_of_eq_sum_of_classInner_eq_intCast {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {i : ι}
    {m : ℤ} (hf : f = ∑ j : ι, classInner (χ j) f • χ j) (h_norm : classInner f f = 1)
    (hf_one : 0 ≤ (f 1).re) (hχ_one : 0 < (χ i 1).re) (hm : classInner (χ i) f = m)
    (hm_ne : m ≠ 0) : f = χ i := by
  -- The squared norms of the coefficients add up to `1`, so all others vanish and `m = ±1`.
  have hm_sq : (1 : ℝ) ≤ ‖classInner (χ i) f‖ ^ 2 := by
    simpa [hm] using mod_cast Int.one_le_abs hm_ne
  have h_sum : ∑ j : ι, ‖classInner (χ j) f‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [classInner_eq_sum_of_eq_sum hf f, Complex.conj_mul'] using h_norm
  have h_other (j : ι) (hj : j ≠ i) : classInner (χ j) f = 0 := by
    by_contra h_ne
    have h_lt : ‖classInner (χ i) f‖ ^ 2 < ∑ k : ι, ‖classInner (χ k) f‖ ^ 2 :=
      single_lt_sum (f := fun k ↦ ‖classInner (χ k) f‖ ^ 2) hj (mem_univ i) (mem_univ j)
        (by positivity) (by simp)
    linarith
  have hf_eq : f = (m : ℂ) • χ i := by
    simpa +contextual [sum_eq_single i, h_other, hm] using hf
  obtain rfl | hm_neg : m = 1 ∨ (m : ℝ) = -1 := by
    simpa +contextual [sum_eq_single i, h_other, hm] using h_sum
  · simpa using hf_eq
  · have h_re : (f 1).re = -(χ i 1).re := by simp [hf_eq, hm_neg]
    linarith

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

/-- Let `f` and `I` be class functions on a finite group `G` with `⟨I, f⟩ ≠ 0`, `⟨f, f⟩ = 1` and
`0 ≤ re (f 1)`, where `⟨ , ⟩` is the inner product `New.classInner`. Suppose `⟨χ, f⟩` is an integer
for every character `χ` with `⟨χ, I⟩ ≠ 0` and `χ 1 * ⟨χ, I (· * y)⟩ = ⟨χ, I⟩ * χ y` for all `y`.
Then `f` is an irreducible character. -/
lemma IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast {I : G → ℂ}
    (hf : IsClassFunction f) (hI : IsClassFunction I) (h_inner_ne : classInner I f ≠ 0)
    (h_norm : classInner f f = 1) (h_re : 0 ≤ (f 1).re)
    (h_int : ∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
      (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
      ∃ m : ℤ, classInner χ f = m) :
    IsIrreducibleChar f := by
  -- Expand in characters `χ i`. Some `χ i` is orthogonal to neither `I` nor `f`; its coefficient in
  -- `f` is a nonzero integer `m`, which forces `f = χ i`.
  obtain ⟨n, χ, hχ⟩ := exists_isExpansionFamily G
  rw [classInner_eq_sum_of_eq_sum (hχ.eq_sum hI)] at h_inner_ne
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h_inner_ne
  obtain ⟨hI_ne, hf_ne⟩ : classInner (χ i) I ≠ 0 ∧ classInner (χ i) f ≠ 0 := by simpa using hi
  obtain ⟨m, hm⟩ := h_int (χ i) (hχ.isChar i) hI_ne (hχ.mul_classInner_translate hI i)
  obtain rfl : f = χ i := eq_of_eq_sum_of_classInner_eq_intCast (hχ.eq_sum hf) h_norm h_re
    (hχ.re_apply_one_pos i) hm (by simpa [hm] using hf_ne)
  exact ⟨hχ.isChar i, h_norm, fun φ hφ ↦ hχ.mul_classInner_translate hφ i⟩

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

/-- Let `f` be a class function on a finite group `G`. Suppose `a ∈ ℂ[G]` acts as zero in every
finite-dimensional representation in which `New.groupAlgElem f = ∑ g, f g • g` acts as zero. Then
`a = u * New.groupAlgElem f * a` for some `u ∈ ℂ[G]`. -/
lemma IsClassFunction.exists_eq_mul_groupAlgElem_mul (hf : IsClassFunction f) (a : ℂ[G])
    (ha : ∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) :
    ∃ u : ℂ[G], a = u * groupAlgElem f * a := by
  -- Wedderburn: `e` identifies `ℂ[G]` with a product of matrix algebras, and the `i`-th block of
  -- `groupAlgElem f` is a scalar `c i`. Take for `u` the blockwise scalar `(c i)⁻¹`.
  obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  choose c hc using hf.exists_block_eq_algebraMap e
  refine ⟨e.symm (c⁻¹ • 1), e.injective (funext fun i ↦ ?_)⟩
  by_cases hi : c i = 0
  · -- `groupAlgElem f` acts as zero on the `i`-th block, so `a` does too
    have ha_zero : e a i = 0 := by
      simpa [hc, hi, blockRepresentation, asAlgebraHom] using ha (.of (blockRepresentation e i))
    simp [ha_zero]
  · simp [hc, hi, algebraMap_eq_smul_one]

/-- Three criteria for a class function `f` on a finite group `G`, collected in one statement:
(a) `New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast`, for `f` to be an irreducible
character; (b) `New.IsClassFunction.mem_virtualChars`, for `f` to be a `Z`-combination of
characters, `Z` a commutative semiring with `ℂ` a `Z`-algebra;
(c) `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul`, for a left multiple of
`New.groupAlgElem f` to fix an element `a` of `ℂ[G]`. -/
lemma isIrreducibleChar_and_mem_virtualChars_and_exists_mul (hf_class : IsClassFunction f) :
    (∀ I : G → ℂ, IsClassFunction I → classInner I f ≠ 0 → classInner f f = 1 → 0 ≤ (f 1).re →
      (∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
        (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
        ∃ m : ℤ, classInner χ f = m) →
      IsIrreducibleChar f) ∧
    ((∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) → f ∈ virtualChars Z G) ∧
    ∀ a : ℂ[G],
      (∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) →
      ∃ u : ℂ[G], a = u * groupAlgElem f * a :=
  ⟨fun _ ↦ hf_class.isIrreducibleChar_of_classInner_eq_intCast, hf_class.mem_virtualChars,
    hf_class.exists_eq_mul_groupAlgElem_mul⟩

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains two summation lemmas.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.card_selfAdjoint`: the size of a finite field with an involution that moves `√-1`.
* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `New.HasPrimitiveRoot5040.isSplit_of_two_mem` is the case of the hypothesis
  `New.HasPrimitiveRoot5040 E`.
* `New.exists_sq_eq_q_of_star_eq`: if moreover `E` contains `√-1`, such a place has norm
  `w.q = r ^ 2` with `r % 4 = 3`; `New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert` is the case
  of the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

/-! ## Integer powers with a sum as exponent -/

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open _root_.Polynomial _root_.FiniteField _root_.GRHReadable.Nat _root_.Nat _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Let `P` be irreducible over a finite field with `q` elements and `x` a root of `P` in `K`. Then
`x^(q^n) = x` iff the degree of `P` divides `n`. -/
lemma root_pow_card_pow_eq_self_iff {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {n : ℕ} : x ^ Nat.card k ^ n = x ↔ P.natDegree ∣ n := by
  simp [hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← hP.dvd_iff_aeval_eq_zero hx, sub_eq_zero]

/-- Let `P` be irreducible over a finite field with `q` elements and `x` a root of `P` in `K`. Then
`x^(q^a) = x^(q^b)` iff `a ≡ b` modulo the degree of `P`. -/
lemma root_pow_card_pow_eq_iff_modEq {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {a b : ℕ} : x ^ Nat.card k ^ a = x ^ Nat.card k ^ b ↔ a ≡ b [MOD P.natDegree] := by
  -- Frobenius is injective, so cancel it on both sides until one exponent is `0`; then this is
  -- `root_pow_card_pow_eq_self_iff`.
  have h_inj {u v : K} : u ^ Nat.card k = v ^ Nat.card k ↔ u = v := by
    simpa [coe_frobeniusAlgHom] using (frobeniusAlgHom k K).injective.eq_iff (a := u) (b := v)
  induction a, b using Nat.recDiagAux with
  | zero_left n =>
    simpa [eq_comm, modEq_iff_dvd' n.zero_le] using root_pow_card_pow_eq_self_iff hP hx
  | zero_right m => simpa [modEq_zero_iff_dvd] using root_pow_card_pow_eq_self_iff hP hx
  | succ_succ m n ih => simp only [pow_succ, pow_mul, h_inj, ih, ModEq.add_iff_right (.refl 1)]

end New

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescendsTo.iff_comp_inl_eq_evalGL _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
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

open _root_.Module _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.LinearEquiv _root_.Polynomial _root_.BilinForm _root_.LinearMap.BilinForm _root_.Module.AEval' _root_.Quot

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

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Hall _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv

variable {k m n ι : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq n]
  [LinearOrder ι] (b : n → ι) (F : ι → Hall k)

/-- A function on `GL n k` that is invariant under conjugation is the restriction of a function on
similarity classes. -/
lemma exists_eq_evalGL {Y : GL n k → ℂ} (h_conj : IsClassFunction Y) :
    ∃ X : Hall k, Y = Hall.evalGL X := by
  -- Matrices in the same similarity class are conjugate, by the matrix of the intertwiner `e`.
  refine (factorsThrough_iff Y).1 fun g l h_cls ↦ ?_
  obtain ⟨e, he⟩ := simClassOf_eq_iff.1 h_cls.symm
  have h_g : g = toLin.symm (.ofLinearEquiv e) * l * (toLin.symm (.ofLinearEquiv e))⁻¹ := by
    simp_all [← toLin.injective.eq_iff, eq_mul_inv_iff_mul_eq, Units.ext_iff, DFunLike.ext_iff]
  rw [h_g, h_conj l]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.CuspidalFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescendsTo.iff_comp_inl_eq_evalGL _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

end New.Hall
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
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

section ThetaCharacters

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  {Q Q' m : ℕ} {x y z : K}

open _root_.Complex _root_.MulChar _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Nat _root_.Nat _root_.Units

/-- Change of Q. Let `T` be a multiplicative character of the field `K`, and let θ_x, formed with
Q, be the character T^j of `K` with j = `thetaExponent T Q x`.
Let Q ≥ 2, Q' = Q^r ≥ 2, x^(Q−1) = 1, y = x^a and z^(Q'−1) = 1. Then θ_y(z), formed with Q', equals
θ_x(z^(1 + Q + … + Q^(r−1)))^a, formed with Q; the power of z is its norm from the field with Q'
elements to the field with Q elements. -/
lemma thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) {r a : ℕ} (hQ' : 2 ≤ Q')
    (hr : Q' = Q ^ r) (hxy : x ^ a = y) (hz : z ^ (Q' - 1) = 1) :
    thetaChar T Q' y z = thetaChar T Q x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  -- Write `T z = exp (2πi / (Q' - 1)) ^ e`. By `thetaChar_apply_pow` the left side is `(T ^ e) y`
  -- and the right side is `(T ^ e) x ^ a`, since `Q ^ r - 1 = (Q - 1) * ∑ i < r, Q ^ i`.
  obtain ⟨e, -, hTz⟩ := exists_thetaChar_eq_pow T hQ' hz
  have hQ'_sub_ne : Q' - 1 ≠ 0 := by lia
  have h_geom : Q' - 1 = (Q - 1) * ∑ i ∈ .range r, Q ^ i := by
    rw [hr, mul_comm, geom_sum_mul_of_one_le (by lia)]
  have hy : y ^ (Q' - 1) = 1 := by simp [← hxy, pow_right_comm x a, h_geom, pow_mul, hx]
  have h_left : thetaChar T Q' y z = (T ^ e) y := by
    simpa using thetaChar_apply_pow T hQ' hy hQ'_sub_ne (mul_one _).symm hTz
  rw [h_left, thetaChar_apply_pow T hQ hx hQ'_sub_ne h_geom hTz, ← hxy, map_pow]

end ThetaCharacters

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

section GreenTau

open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.IsAlgClosed _root_.FiniteField _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.minpoly _root_.Multiset _root_.Module _root_.UniqueFactorizationMonoid _root_.ComplexConjugate _root_.AdjoinRoot

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

/-- A root `x` of an irreducible `P` with `P(0) ≠ 0` is a `(Q - 1)`-th root of unity, where
`Q = |k| ^ deg P ≥ 2`. -/
lemma root_pow_card_pow_pred_eq_one (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) :
    x ^ (Nat.card k ^ P.natDegree - 1) = 1 ∧ 2 ≤ Nat.card k ^ P.natDegree := by
  have hQ : 2 ≤ Nat.card k ^ P.natDegree := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hx0 : x ≠ 0 := fun h ↦ hP_coeff (by simpa [h, aeval_def] using hx)
  have h_fix : x ^ Nat.card k ^ P.natDegree = x :=
    (root_pow_card_pow_eq_self_iff hP hx).2 dvd_rfl
  exact ⟨(pow_pred_eq_one_iff hQ).mpr ⟨hx0, h_fix⟩, hQ⟩

end GreenTau

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetRootChoice
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Root choices in a coset, induction, and extension of invariant characters

This file treats descent of class functions along a coset, as in Shintani descent. Given
`π : E →* Γ`, `σ ∈ Γ` and `j : G → E`, it defines root choices over `σ`. It defines the induction
`New.induceClassFn` of class functions and proves Frobenius reciprocity for it. It proves that
descent keeps inner products and commutes with induction. It also proves the following for a
`Γ`-invariant irreducible character `Y` of `G` and a virtual character `Φ` of `G ⋊ Γ` with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m for some m ∈ ℤ. Under these conditions, the
function equal to `Y` on `G` and to `Φ` off `G` is an irreducible character of `G ⋊ Γ`
(`New.IsIrreducibleChar.extend_semidirect`). Here `New.classInner` is the mean of `conj f * h`,
and `New.virtualChars` is the span of the characters.

## Main definitions and results

* `New.DescendsOnCoset`: the function `h` on `E` descends to `f` on `G` over the coset of `σ`:
  `h s = f γ` for every `s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`.
* `New.IsRootChoice`, `New.exists_isRootChoice`: a conjugation-equivariant choice, for each `γ`, of
  a root `r γ` over `σ` with `r γ ^ orderOf σ = j γ`, and its existence for the units of an algebra
  over a finite field with a semilinear Galois action.
* `New.IsRootChoice.exists_conj_eq_of_map_eq`, `New.IsRootChoice.index_mul_finMean_eq_classInner`:
  the roots meet every class over `σ`, and descent keeps inner products.
* `New.IsRootChoice.descendsOnCoset_comp`: a function `g` invariant under the kernel of `π` descends
  to `g ∘ r`.
* `New.classInner_induceClassFn_of_surjective`: Frobenius reciprocity for `New.induceClassFn` when
  `π ∘ ρ` is onto.
* `New.DescendsOnCoset.induce`: descent commutes with induction.

Notions from other files:
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`, `f 1
  * New.classInner f (h (· * y)) = New.classInner f h * f y`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

section CosetRoots

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ComplexConjugate _root_.SemidirectProduct _root_.AddMonoidAlgebra _root_.ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

variable {π σ} {j : G →* E} {r : G → E} {ρ : E' →* E} {h : E' → ℂ} {g : E → ℂ} {α : Γ →* MulAut G}
  {Y : G → ℂ}

/-! ### Induction of class functions -/

/-- Conjugating `s` by `y` and `t` by `u`, where `u` and `y` have the same image under `π`, does not
change the number of elements of the kernel of `π` that conjugate `t` to `s`. -/
lemma conjCount_conj {u y : E} (h_eq : π u = π y) (s t : E) :
    conjCount π (y * s * y⁻¹) (u * t * u⁻¹) = conjCount π s t := by
  classical
  -- The substitution `x ↦ y * x * u⁻¹` preserves the kernel of `π` and matches the conjugators.
  refine (sum_equiv (.mulLeft y * .mulRight u⁻¹) (by simp) fun x _ ↦ ?_).symm
  have h_ker : π (y * (x * u⁻¹)) = 1 ↔ π x = 1 := by simp [h_eq, ← mul_assoc]
  -- both sides are the same conjugation equation, moved by `y`
  have h_conj : y * (x * u⁻¹) * (u * t * u⁻¹) * (y * (x * u⁻¹))⁻¹ = y * s * y⁻¹ ↔
      x * t * x⁻¹ = s := by
    rw [show y * (x * u⁻¹) * (u * t * u⁻¹) * (y * (x * u⁻¹))⁻¹ = y * (x * t * x⁻¹) * y⁻¹ by group]
    simp
  simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, h_ker, h_conj]

/-- Frobenius reciprocity for `induceClassFn`: let `ρ : E' →* E` with `π ∘ ρ` onto `Γ`, `h` a
function on `E'`, and `χ` a class function on `E`. Then the inner product of `χ` with the induction
of `h` equals the inner product of `χ ∘ ρ` with `h`. Here `induceClassFn π ρ h` at `s` is the index
of ker(π∘ρ) times the mean over t ∈ E' of h(t)·#{x ∈ ker π : xρ(t)x⁻¹ = s}. -/
lemma classInner_induceClassFn_of_surjective [Finite Γ] (h_surj : Surjective (π.comp ρ)) {χ : E → ℂ}
    (hχ : IsClassFunction χ) : classInner χ (induceClassFn π ρ h) = classInner (χ ∘ ρ) h := by
  classical
  -- The sum over `s` of `conj (χ s) * conjCount π s t` is `#π.ker * conj (χ t)`, and both `π.ker`
  -- and `(π.comp ρ).ker` have index `#Γ`, so the factors `#Γ * #π.ker = #E` cancel.
  have h_index : (π.comp ρ).ker.index = π.ker.index := by
    rw [index_ker, index_ker, MonoidHom.range_eq_top.mpr h_surj,
      MonoidHom.range_eq_top.mpr (h_surj.of_comp (f := π))]
  have h_count_sum (t : E) :
      ∑ s : E, conj (χ s) * conjCount π s t = Nat.card π.ker * conj (χ t) := by
    -- exchange the sums; the conjugate `x * t * x⁻¹` has the same value of `χ` as `t`
    simp only [conjCount, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    simp [ite_and, hχ, ← sum_filter, Fintype.card_subtype]
  have h_conj_count (s t : E) : conj (conjCount π s t) = conjCount π s t := by
    simp [conjCount]
  simp only [classInner, finMean, induceClassFn, h_index, h_conj_count, comp_apply,
    finsum_eq_sum_of_fintype, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  calc ∑ s : E, conj (χ s) * ((π.ker.index : ℂ) * (conjCount π s (ρ t) * h t / Nat.card E')) /
        Nat.card E
      = (∑ s : E, conj (χ s) * conjCount π s (ρ t)) *
          ((π.ker.index : ℂ) * h t / (Nat.card E' * Nat.card E)) := by
        rw [sum_mul]
        exact sum_congr rfl fun s _ ↦ by ring
    _ = conj (χ (ρ t)) * h t / Nat.card E' := by
        rw [h_count_sum, ← π.ker.index_mul_card, Nat.cast_mul]
        have h_ker_ne : (Nat.card π.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        field_simp [index_ne_zero_of_finite]

/-- Let `π ∘ ρ` be onto. If `h` is a `Z`-linear combination of characters of `E'`, then so is its
induction `induceClassFn π ρ h` to `E`. -/
lemma induceClassFn_mem_virtualChars [Finite Γ] {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (h_surj : Surjective (π.comp ρ)) (h_virtual : h ∈ virtualChars Z E') :
    induceClassFn π ρ h ∈ virtualChars Z E := by
  classical
  -- `induceClassFn π ρ h` is a class function: conjugation by `y` is matched by conjugation by an
  -- element `u` of `E'` with the same image in `Γ`.
  have h_class (s y : E) : induceClassFn π ρ h (y * s * y⁻¹) = induceClassFn π ρ h s := by
    obtain ⟨u, hu⟩ : ∃ u : E', π (ρ u) = π y := h_surj (π y)
    have h_term (t : E') :
        conj (conjCount π (y * s * y⁻¹) (ρ (MulAut.conj u t))) * h (MulAut.conj u t) =
          conj (conjCount π s (ρ t)) * h t := by
      simp [conjCount_conj hu, isClassFunction_of_mem_virtualChars h_virtual]
    unfold induceClassFn classInner
    congr 1
    exact finMean_equiv (MulAut.conj u) h_term
  -- a class function whose pairings with all characters come from `Z` is a `Z`-combination of them
  obtain ⟨-, h_mem_of_pairings, -⟩ := isIrreducibleChar_and_mem_virtualChars_and_exists_mul Z
    h_class
  refine h_mem_of_pairings fun (χ : E → ℂ) (hχ : IsChar χ) ↦ ?_
  -- Frobenius reciprocity moves the pairing to `E'`, where `h` is a `Z`-combination of characters
  rw [classInner_induceClassFn_of_surjective h_surj hχ.isClassFunction]
  exact (hχ.comp ρ).exists_classInner_eq h_virtual

/-! ### Semidirect products: existence of roots, extension of characters -/

attribute [local grind] _root_.GRHReadable.New.IsRootChoice
/-- Let `S` be an algebra over the finite field `k'`, let `σ ∈ Gal(k'/k)` act on `Sˣ` through a
`σ`-semilinear ring endomorphism `τ`, and let `j` embed the finite group `G` onto the units fixed by
`σ`. Then there is `r : G → Sˣ ⋊ Gal(k'/k)` such that (a) `r` is a root choice: each `r γ` lies over
`σ`, is an `(ord σ)`-th root of `j γ` and is compatible with conjugation, and any unit conjugating
some `r δ` to some `r γ` lies in `j(G)`; and (b) the unit part of `r γ` lies in every
`k'`-subalgebra that contains `j γ`. -/
theorem exists_isRootChoice {k k' S : Type*} [Field k] [Field k'] [Algebra k k'] [Ring S]
    [Finite k'] [Algebra k' S] {β : Gal(k'/k) →* MulAut Sˣ} {σ : Gal(k'/k)} (τ : S →+* S)
    (hβ : ∀ u : Sˣ, β σ u = τ u) (hτ : Semiconj (algebraMap k' S) σ τ) {j : G →* Sˣ}
    (hj : Injective j) (h_range : ∀ u : Sˣ, u ∈ j.range ↔ β σ u = u) :
    ∃ r : G → Sˣ ⋊[β] Gal(k'/k),
      -- (a)
      IsRootChoice rightHom σ (inl.comp j) r ∧
      -- (b)
      ∀ (B : Subalgebra k' S) (γ : G), ↑(j γ) ∈ B → ↑(r γ).left ∈ B := by
  -- Let R = k'[C], with C cyclic of order |G| and σ acting on the coefficients. A generator of C
  -- is the norm of a unit z of R. Evaluate the generator at j γ and put r γ = (z(γ), σ).
  let C : Type := ZMod (Nat.card G)
  let s : k'[C] →+* k'[C] := (mapAlgAut k C σ).toRingHom
  -- the evaluation map R → S that sends the generator to j γ; it turns σ on R into τ on S
  let ev (γ : G) : k'[C] →ₐ[k'] S := lift k' S C
    ⟨⟨fun c : Multiplicative C ↦ j (γ ^ c.toAdd.val), by simp⟩, by simp [C, val_add, pow_add]⟩
  have h_fix (γ : G) : β σ (j γ) = j γ := (h_range (j γ)).mp ⟨γ, rfl⟩
  have h_ev (γ : G) (z : k'[C]) : τ (ev γ z) = ev γ (s z) := by
    induction z using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single c x => simp [ev, s, Algebra.smul_def, ← hβ, h_fix, hτ.eq]
  have h_tame : IsTameAtLevel s (orderOf σ) (algebraMap k' k'[C] 1) := by
    refine (isTameAtLevel_gal σ).of_semiconj (algebraMap k' k'[C]) (by simp [s, Semiconj]) ?_
    -- `mapAlgAut_apply` is left out: it turns `s` into `mapAlgEquiv k C σ`, whose power simp
    -- does not evaluate
    ext <;> simp [s, ← AlgEquiv.coe_pow, ← map_pow, -mapAlgAut_apply]
  -- `IsTameAtLevel.exists_prod_range_pow_apply_eq`: a σ-fixed unit of the finite ring R is the norm
  -- of a unit
  obtain ⟨z, -, -, hz_norm⟩ := h_tame.exists_prod_range_pow_apply_eq
    (.inl (Module.finite_of_finite k'))
    ((of k' C).toHomUnits (.ofAdd 1)).isUnit (by simp [s]) (one_dvd _)
  -- (u, σ)^m = (u σ(u) ⋯ σ^(m-1)(u), σ^m); for m the order of σ the product is the norm
  have h_pow (γ : G) (m : ℕ) : (⟨z.map ↑(ev γ), σ⟩ : Sˣ ⋊[β] Gal(k'/k)) ^ m =
      ⟨.map (ev γ) (∏ i ∈ range m, z.map (s ^ i).toMonoidHom), σ ^ m⟩ := by
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ', ih]
      ext
      · simp [pow_succ', prod_range_succ', mul_comm, hβ, h_ev, -map_pow, left_inr]
      · simp [pow_succ', -map_pow, right_inr, AlgEquiv.coe_pow]
  have h_root (γ : G) : (⟨z.map ↑(ev γ), σ⟩ : Sˣ ⋊[β] Gal(k'/k)) ^ orderOf σ = inl (j γ) := by
    rw [h_pow]
    -- `map_pow` is left out: the power must stay inside `j` for `γ ^ (1 % |G|) = γ` to reduce
    ext <;> simp_all [ev, val_one_eq_one_mod, -map_pow]
  -- z(γ) is a polynomial in j γ, so it follows conjugation
  have h_conj {γ : G} (δ : G) (u : Sˣ) (h_eq : j γ = u * j δ * u⁻¹) :
      z.map ↑(ev γ) = u * z.map ↑(ev δ) * u⁻¹ := by
    simp [Units.ext_iff, ev, lift_apply, Finsupp.sum, h_eq, u.conj_pow, mul_sum, sum_mul]
  refine ⟨fun γ ↦ ⟨z.map ↑(ev γ), σ⟩,
    ⟨inl_injective.comp hj, fun γ ↦ rfl, h_root, fun v γ ↦ ?_, ?_⟩, fun B γ hγ ↦ ?_⟩
  · ext <;> simp [(h_range _).1, h_conj γ (j v)]
  · -- if u conjugates r δ to r γ, it conjugates j δ to j γ (take powers) and so z(δ) to z(γ);
    -- comparing with u z(δ) σ(u)⁻¹ = z(γ) gives σ(u) = u
    rintro ⟨u, _⟩ γ δ rfl h_conj_root
    have h_j : j γ = u * j δ * u⁻¹ := by
      -- `mk_eq_inl_mul_inr` is left out: it splits `r γ` into `inl _ * inr σ`, and the power of
      -- that product is not reduced
      simpa [h_root, -mk_eq_inl_mul_inr] using
        congrArg (fun x ↦ (x ^ orderOf σ).left) h_conj_root.symm
    have h_fixed : β σ u = u := by
      simpa [h_conj δ u h_j] using congrArg SemidirectProduct.left h_conj_root
    obtain ⟨a, ha⟩ : ∃ a : G, j a = u := (h_range u).mpr h_fixed
    exact ⟨a, congrArg inl ha⟩
  · simp [ev, lift_apply, Finsupp.sum, sum_mem, B.smul_mem, pow_mem hγ]

omit [Finite E] [Finite G] in
/-- For a choice of roots, the coset of `σ` has as many elements as the kernel of `π`. -/
private lemma IsRootChoice.card_preimage_eq (R : IsRootChoice π σ j r) :
    Nat.card (π ⁻¹' {σ}) = Nat.card π.ker := by
  rw [← R.map_apply 1]
  exact Nat.card_congr (π.fiberEquivKer _)

/-- For a choice of roots, `IsRootChoice.conjRoot` is a bijection onto the coset of `σ`: it is
injective by `IsRootChoice.mem_range_of_conj`, and both sides have `|ker π|` elements. -/
private lemma IsRootChoice.bijective_conjRoot (R : IsRootChoice π σ j r) :
    Bijective R.conjRoot := by
  have h_ker (x : π.ker) : π x = 1 := π.mem_ker.mp x.property
  have h_inj : Injective R.conjRoot := by
    rintro ⟨y, δ⟩ ⟨x, γ⟩ hc
    have h_val : (R.conjRoot (x, γ) : E) = R.conjRoot (y, δ) := congrArg Subtype.val hc.symm
    have h_conj : (y.out⁻¹ * x.out : π.ker) * r γ * ((y.out⁻¹ * x.out : π.ker) : E)⁻¹ = r δ := by
      simpa [IsRootChoice.conjRoot, mul_assoc] using
        congrArg (fun t : E ↦ (y.out : E)⁻¹ * t * y.out) h_val
    obtain ⟨a, ha⟩ : ∃ a : G, j a = (y.out⁻¹ * x.out : π.ker) :=
      R.mem_range_of_conj (y.out⁻¹ * x.out : π.ker) δ γ (h_ker _) h_conj
    have h_coset : y.out⁻¹ * x.out ∈ R.rangeInKer := ⟨a, Subtype.ext ha⟩
    obtain rfl : y = x := y.out_equiv_out.mp (QuotientGroup.leftRel_apply.mpr h_coset)
    -- equal roots have equal powers `j δ = j γ`, and `j` is injective
    have h_root : r δ = r γ := by simpa [IsRootChoice.conjRoot] using hc
    have h_j_eq : j δ = j γ := by rw [← R.pow_orderOf δ, ← R.pow_orderOf γ, h_root]
    rw [R.injective h_j_eq]
  have h_card_le : Nat.card (π ⁻¹' {σ}) ≤ Nat.card ((π.ker ⧸ R.rangeInKer) × G) := by
    rw [R.card_preimage_eq, ← R.rangeInKer.index_mul_card, Nat.card_prod]
    exact mul_le_mul_right (Finite.card_range_le _) _
  exact h_inj.bijective_of_nat_card_le h_card_le

/-- For a choice of roots `r`, every element `s` of `E` over `σ` is conjugate to some `r γ` by an
element of the kernel of `π`. -/
lemma IsRootChoice.exists_conj_eq_of_map_eq (R : IsRootChoice π σ j r) {s : E}
    (hs : π s = σ) : ∃ (x : E) (γ : G), π x = 1 ∧ x * r γ * x⁻¹ = s := by
  obtain ⟨⟨x, γ⟩, hc⟩ := R.bijective_conjRoot.surjective ⟨s, hs⟩
  exact ⟨x.out, γ, π.mem_ker.mp x.out.property, congrArg Subtype.val hc⟩

open scoped _root_.Classical in
/-- For a choice of roots `r`, let `h` and `g` descend on the coset of `σ` to `f` and `f'` and be
invariant under conjugation by the kernel of `π`. Then the index of the kernel times the mean of
`conj h * g` over `E`, taken as zero off the coset of `σ`, is the inner product of `f` and `f'`. -/
lemma IsRootChoice.index_mul_finMean_eq_classInner [Finite Γ]
    (R : IsRootChoice π σ j r) {h g : E → ℂ}
    {f f' : G → ℂ} (hh : DescendsOnCoset π σ j h f) (hg : DescendsOnCoset π σ j g f')
    (hh_conj : ∀ s x : E, π x = 1 → h (x * s * x⁻¹) = h s)
    (hg_conj : ∀ s x : E, π x = 1 → g (x * s * x⁻¹) = g s) :
    π.ker.index * finMean (fun s : E ↦ if π s = σ then conj (h s) * g s else 0) =
      classInner f f' := by
  -- Reindex the sum over the coset by `IsRootChoice.conjRoot`; the terms do not depend on `x`.
  have h_ker (x : π.ker) : π x = 1 := π.mem_ker.mp x.property
  -- `erw`: the sum over the coset carries another `Fintype` instance than `Bijective.sum_comp`
  erw [classInner, finMean, finMean_eq, finsum_eq_sum_of_fintype, ← sum_filter,
    sum_subtype _ mem_filter_univ, ← R.bijective_conjRoot.sum_comp, ← π.ker.index_mul_card,
    ← R.card_preimage_eq, ← Nat.card_eq_of_bijective _ R.bijective_conjRoot]
  have h_index : (π.ker.index : ℂ) ≠ 0 := mod_cast index_ne_zero_of_finite
  simp [IsRootChoice.conjRoot, h_ker, hh_conj, hg_conj, field, Fintype.sum_prod_type, mul_sum]
  -- the values at r(γ) are those of f and f'
  grind [DescendsOnCoset]

omit [Finite E] [Finite G] in
/-- A choice of roots restricts to a subgroup `H` of `E` and its preimage `H₀` in `G`, if the
roots of the elements of `H₀` lie in `H`. -/
lemma IsRootChoice.restrict_subgroup (R : IsRootChoice π σ j r) (H : Subgroup E) {H₀ : Subgroup G}
    (h_comap : comap j H = H₀) (h_mem : ∀ γ ∈ H₀, r γ ∈ H) :
    IsRootChoice (G := H₀) (π.comp H.subtype) σ (j.restrict h_comap.ge)
      fun γ : H₀ ↦ ⟨r γ, h_mem γ γ.property⟩ := by
  refine ⟨?_, fun γ ↦ R.map_apply γ, fun γ ↦ Subtype.ext (R.pow_orderOf γ),
    fun v γ ↦ Subtype.ext (R.map_conj v γ), fun u γ δ hu h_conj ↦ ?_⟩
  · exact fun a b h_eq ↦ Subtype.ext (R.injective (congrArg Subtype.val h_eq))
  -- An element `u` of `H ⊓ π.ker` that conjugates two roots is `j a`, and `a ∈ H₀` as `j a ∈ H`.
  obtain ⟨a, ha⟩ : ∃ a : G, j a = u := R.mem_range_of_conj u γ δ hu (congrArg Subtype.val h_conj)
  exact ⟨⟨a, h_comap.le (by simp [mem_comap, ha])⟩, Subtype.ext ha⟩

/-- Given a choice of roots `r`, a function `g` on `E` that is invariant under conjugation by the
kernel of `π` descends on the coset over `σ` to `g ∘ r`. -/
lemma IsRootChoice.descendsOnCoset_comp (R : IsRootChoice π σ j r)
    (h_inv : ∀ s x : E, π x = 1 → g (x * s * x⁻¹) = g s) :
    DescendsOnCoset π σ j g (g ∘ r) := by
  intro s γ hs h_pow
  -- Restrict the roots to the centraliser of `j γ`, which holds `s` as `s ^ orderOf σ = j γ`.
  have h_root : ∀ δ ∈ (centralizer {j γ}).comap j, r δ ∈ centralizer {j γ} := by
    simp_all [← map_mul, R.injective.eq_iff, ← R.map_conj, ← mul_inv_eq_iff_eq_mul,
      mem_centralizer_iff]
  have h_mem : s ∈ centralizer {j γ} := by simp [← h_pow, pow_mul_comm', mem_centralizer_iff]
  -- There `s` is conjugate to a root `r δ` by some `x` in the kernel of `π`. The power `orderOf σ`
  -- gives `x * j δ * x⁻¹ = j γ`, and `x` commutes with `j γ`, so `δ = γ`.
  obtain ⟨⟨x, hx⟩, δ, h_ker, h_s⟩ :=
    (R.restrict_subgroup (centralizer {j γ}) rfl h_root).exists_conj_eq_of_map_eq
      (s := ⟨s, h_mem⟩) hs
  have h_s_eq : x * r δ * x⁻¹ = s := congrArg Subtype.val h_s
  have h_conj_pow : x * j δ * x⁻¹ = j γ := by
    calc x * j δ * x⁻¹ = (x * r δ * x⁻¹) ^ orderOf σ := by rw [conj_pow, R.pow_orderOf δ]
      _ = j γ := by rw [h_s_eq, h_pow]
  have h_comm : j γ * x = x * j γ := mem_centralizer_iff.mp hx (j γ) rfl
  have h_j_eq : j δ = j γ := mul_left_cancel <| by rwa [← h_comm, ← mul_inv_eq_iff_eq_mul]
  show g s = g (r γ)
  rw [← h_s_eq, h_inv (r δ) x h_ker, R.injective h_j_eq]

omit [Finite G] in
/-- For a choice of roots `r`, the number of elements of the kernel of `π` that conjugate `r δ` to
`r γ` is the number of `v : G` with `δ = v⁻¹ * γ * v`. -/
private lemma IsRootChoice.conjCount_root (R : IsRootChoice π σ j r) [Fintype G] [DecidableEq G]
    (γ δ : G) :
    conjCount π (r γ) (r δ) = ∑ v : G, if δ = (MulAut.conj v)⁻¹ • γ then 1 else 0 := by
  classical
  have h_r_inj : Injective r :=
    fun a b h_eq ↦ R.injective (by rw [← R.pow_orderOf a, ← R.pow_orderOf b, h_eq])
  -- only the elements of `j G` contribute, by `IsRootChoice.mem_range_of_conj`
  refine (Fintype.sum_of_injective j R.injective _ _ ?_ ?_).symm
  · grind [j.mem_range]
  · -- `↓`: `eq_inv_smul_iff` must act before the action is unfolded to `v⁻¹ * γ * v`
    simp [R.apply_emb_eq_one, ← R.map_conj, ↓eq_inv_smul_iff, h_r_inj.eq_iff]

/-- Descent commutes with induction. Let `ρ₀ : G' → G` be compatible with `ρ : E' →* E`, with
choices of roots on both sides. If the class function `h` descends to `f`, and the class function
`F` is induced from `f` along `ρ₀` in the sense of Frobenius reciprocity (`hF`), then
`induceClassFn π ρ h` (the index of ker(π∘ρ) times the mean over t of h(t)·#{x ∈ ker π :
xρ(t)x⁻¹ = s}) descends to `F`. -/
lemma DescendsOnCoset.induce [Finite Γ]
    (R : IsRootChoice π σ j r) (h_class : IsClassFunction h) (ρ₀ : G' → G)
    {j' : G' →* E'} (h_comm : ∀ γ : G', ρ (j' γ) = j (ρ₀ γ)) {f : G' → ℂ} {r' : G' → E'}
    (R' : IsRootChoice (π.comp ρ) σ j' r') (h_lift : DescendsOnCoset (π.comp ρ) σ j' h f)
    {F : G → ℂ} (hF_class : IsClassFunction F)
    (hF : ∀ χ : G → ℂ, IsClassFunction χ → classInner F χ = classInner f (χ ∘ ρ₀)) :
    DescendsOnCoset π σ j (induceClassFn π ρ h) F := by
  classical
  -- By `IsRootChoice.index_mul_finMean_eq_classInner` for the roots r', the value of the induced
  -- function at s is the pairing on G' of the count `δ ↦ conjCount π s (r δ)`, pulled back by ρ₀,
  -- with f. By `hF` this is the conjugate of the pairing of F with that count on G, which is F γ.
  intro s γ hs hγ
  have h_conj_snd (t x : E) (hx : π x = 1) :
      conjCount π s (x * t * x⁻¹) = conjCount π s t := by
    simpa using conjCount_conj (hx.trans π.map_one.symm) s t
  have h_conj_fst (t t' x : E) (hx : π x = 1) :
      conjCount π (x * t' * x⁻¹) t = conjCount π t' t := by
    simpa using conjCount_conj (hx.trans π.map_one.symm).symm t' t
  -- the count vanishes off the coset of σ
  have h_coset : (fun t ↦ conj (conjCount π s (ρ t)) * h t) =
      fun t ↦ if π.comp ρ t = σ then conj (conjCount π s (ρ t)) * h t else 0 := by
    simp +contextual [funext_iff, conjCount, ne_of_apply_ne π, hs]
  have h_lifts :
      DescendsOnCoset (π.comp ρ) σ j' (conjCount π s ∘ ρ) ((conjCount π s ∘ r) ∘ ρ₀) := by
    intro t δ ht hδ
    have h_pow_eq : ρ t ^ orderOf σ = j (ρ₀ δ) := by rw [← map_pow, hδ, h_comm]
    exact R.descendsOnCoset_comp h_conj_snd (ρ t) (ρ₀ δ) ht h_pow_eq
  have h_induce : induceClassFn π ρ h s = classInner ((conjCount π s ∘ r) ∘ ρ₀) f := by
    change ((π.comp ρ).ker.index : ℂ) * finMean (fun t ↦ conj (conjCount π s (ρ t)) * h t) = _
    rw [h_coset]
    exact R'.index_mul_finMean_eq_classInner h_lifts h_lift
      (fun t x hx ↦ by simpa using h_conj_snd (ρ t) (ρ x) hx) fun t x _ ↦ h_class t x
  have h_count (δ : G) :
      conjCount π s (r δ) = ∑ v : G, if δ = (MulAut.conj v)⁻¹ • γ then 1 else 0 := by
    -- `s` may be replaced by the root `r γ`
    have h_at_root : conjCount π s (r δ) = conjCount π (r γ) (r δ) :=
      R.descendsOnCoset_comp (g := fun t ↦ conjCount π t (r δ)) (h_conj_fst _) s γ hs hγ
    rw [h_at_root, R.conjCount_root γ δ]
  have h_count_class : IsClassFunction (conjCount π s ∘ r) := by grind [R.apply_emb_eq_one]
  -- the count is real, so swapping the two sides of a pairing with it conjugates the pairing
  have h_count_real (t : E) : conj (conjCount π s t) = conjCount π s t := by
    simp [conjCount]
  -- `F` is a class function, so the mean over `δ` of the count at `r δ` times `F δ` is `F γ`
  have h_mean_count : classInner (conjCount π s ∘ r) F = F γ := by
    -- each `v` contributes `F (v⁻¹ * γ * v) = F γ`
    have h_sum : ∑ δ : G, conj (conjCount π s (r δ)) * F δ = Nat.card G * F γ := by
      -- `sum_boole` is left out so that the count stays a sum over `v` and the sums can be swapped;
      -- `inv_inv` is left out so that `hF_class` matches `v⁻¹ * γ * v⁻¹⁻¹`
      simp [h_count, apply_ite conj, -sum_boole, sum_comm (γ := G), ← map_inv,
        hF_class, -inv_inv, sum_mul]
    simp [classInner, finMean_eq, h_sum, ← Nat.card_eq_fintype_card, Nat.card_pos.ne']
  calc induceClassFn π ρ h s
      = classInner ((conjCount π s ∘ r) ∘ ρ₀) f := h_induce
    _ = conj (classInner f ((conjCount π s ∘ r) ∘ ρ₀)) := by
        simp [classInner, ← finMean_conj, h_count_real, mul_comm]
    _ = conj (classInner F (conjCount π s ∘ r)) := by rw [hF _ h_count_class]
    _ = classInner (conjCount π s ∘ r) F := by
        simp [classInner, ← finMean_conj, h_count_real, mul_comm]
    _ = F γ := h_mean_count

end CosetRoots

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

/-- Let σ have fixed field k₀. Then the matrices γ in GL_n(k₀) have (a) a natural choice of
(ord σ)-th roots r(γ) over σ in GL_n(k') ⋊ Gal(k'/k) (`New.IsRootChoice`) such that (b) the matrix
part of r(γ) lies in every k'-subalgebra of matrices that contains the image of γ. -/
lemma exists_isRootChoice_GL [Finite k'] (hσ : HasFixedField k₀ σ) :
    ∃ r : GL n k₀ → GalSemidirect k k' n,
      -- (a) `r` is a natural choice of roots in the coset of `σ`
      IsRootChoice rightHom σ (inl.comp (GeneralLinearGroup.map (algebraMap k₀ k'))) r ∧
      -- (b) the matrix part of `r γ` lies in every subalgebra that contains `γ`
      ∀ (B : Subalgebra k' (Matrix n n k')) (γ : GL n k₀),
        (γ.map (algebraMap k₀ k')).val ∈ B → (r γ).left.val ∈ B := by
  let j : GL n k₀ →* GL n k' := map (algebraMap k₀ k')
  -- A matrix over `k'` is fixed by `σ` exactly when its entries lie in `k₀`.
  have h_fixed (u : GL n k') : u ∈ j.range ↔ galActionGL k k' n σ u = u := by
    refine ⟨?_, exists_gl_map_eq_of_fixed (σ := σ.toRingHom) (RingHom.injective _) hσ.ge⟩
    rintro ⟨g, rfl⟩
    ext
    exact hσ.le ⟨_, rfl⟩
  -- `σ` acts on `GL n k'` through the ring map that applies `σ` to each entry.
  have h_act (u : GL n k') :
      (galActionGL k k' n σ u : Matrix n n k') = RingHom.mapMatrix (σ : k' →+* k') u := rfl
  have h_semiconj :
      Semiconj (algebraMap k' (Matrix n n k')) σ (RingHom.mapMatrix (σ : k' →+* k')) := by
    simp [algebraMap, Semiconj]
  exact exists_isRootChoice _ h_act h_semiconj
    (by simp [Injective, GeneralLinearGroup.ext_iff]) h_fixed

variable [Finite k] [Finite k']

/-! ### The inverse of the constant function, and characters of degree one -/

omit [Finite k] in
/-- Let S be a finite monoid, α an action of Gal(k'/k) on its unit group Sˣ, and ν : S → ℂ a monoid
homomorphism. Then there is a function ϑ on Sˣ ⋊ Gal(k'/k) such that (a) ϑ is a character, (b)
ϑ(s) = ∏_τ ν(α(τ) s₁), with s₁ the component of s in Sˣ, and (c) for σ with fixed field k,
ϑ(s) = ν(γ) whenever s lies over σ and s^{ord σ} = γ. -/
lemma exists_norm_char_semidirect {S : Type*} [Monoid S] [Finite S] (α : Gal(k'/k) →* MulAut Sˣ)
    (ν : S →* ℂ) :
    ∃ ϑ : Sˣ ⋊[α] Gal(k'/k) → ℂ,
      -- (a) `ϑ` is a character
      IsChar ϑ ∧
      -- (b) its value is the product of `ν` over the Galois conjugates
      (∀ s : Sˣ ⋊[α] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left)) ∧
      -- (c) on the cosets of the `σ` with fixed field `k` it is `ν` of the norm
      ∀ σ : Gal(k'/k), HasFixedField k σ →
        DescendsOnCoset rightHom σ inl ϑ fun u : Sˣ ↦ ν u.val := by
  classical
  -- `ϑ s = ∏ τ, ν (α τ s.left)` is multiplicative: in `(a * b).left = a.left * α a.right b.left`
  -- the twist by `a.right` only permutes the factors.
  let ϑ : Sˣ ⋊[α] Gal(k'/k) →* ℂ :=
    { toFun s := ∏ τ, ν (α τ s.left)
      map_one' := by simp
      map_mul' a b := by
        simp [← Equiv.prod_comp (.mulRight a.right) fun τ ↦ ν (α τ b.left), prod_mul_distrib] }
  refine ⟨ϑ, isChar_monoidHom ϑ, fun _ ↦ rfl, fun σ hσ s γ hs hγ ↦ ?_⟩
  -- The fixed field of `σ` is `k`, so `σ` generates the Galois group.
  have h_gen (τ : Gal(k'/k)) : τ ∈ Subgroup.zpowers σ := by
    refine (IntermediateField.fixingSubgroup_fixedField (.zpowers σ)).le fun x ↦ ?_
    obtain ⟨y, hy⟩ : (x : k') ∈ Set.range (algebraMap k k') :=
      hσ.ge (x.property ⟨σ, Subgroup.mem_zpowers σ⟩)
    simp [← hy]
  -- The first component of `s ^ i` is the product of the `α (σ ^ l) s.left`, `l < i`, in order.
  have h_pow (i : ℕ) : ∏ l ∈ range i, ν ((α σ ^ l) s.left) = ν (s ^ i).left := by
    subst hs
    induction i with
    | zero => simp
    | succ i ih =>
      -- the Galois part of `s ^ i` is the `i`-th power of that of `s`
      have h_right : (s ^ i).right = s.right ^ i := map_pow rightHom s i
      simp_all [pow_succ, prod_range_succ, ← map_pow]
  -- As `σ` generates the Galois group, `l ↦ σ ^ l` maps `range (orderOf σ)` bijectively onto it.
  calc ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left) := rfl
    _ = ∏ l ∈ range (orderOf σ), ν ((α σ ^ l) s.left) := by
      simp [← IsCyclic.image_range_orderOf h_gen, prod_image, pow_injOn_Iio_orderOf]
    _ = ν (s ^ orderOf σ).left := h_pow _
    _ = ν γ := by rw [hγ, left_inl]

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

section GreenLift

open _root_.Module _root_.GRHReadable.New.Hall _root_.ComplexConjugate _root_.SemidirectProduct _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.LinearMap _root_.FiniteField

attribute [local instance low] Fintype.ofFinite

variable (k k' : Type*) {K L : Type*}
  {m : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k'] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (θ : MulChar K ℂ) [Field L] [Finite L] [Algebra k L]

/-- For a basis `b` of a finite `k`-algebra `A` and an element `t` of `A`, the matrix of left
multiplication by `t` in the basis `b` and left multiplication by `t` on `A` have the same
similarity class. -/
lemma simClassOf_leftMulMatrix {A : Type*} [Ring A] [Algebra k A] [Finite A] (b : Basis (Fin m) k A)
    (t : A) :
    simClassOf (leftMulMatrix b t).toLin' = simClassOf (mulLeft k t) := by
  -- The coordinates in `b` turn multiplication by `t` into its matrix.
  have h_coords (x : A) :
      b.equivFun (mulLeft k t x) = Matrix.toLin' (leftMulMatrix b t) (b.equivFun x) := by
    simp [leftMulMatrix_mulVec_repr]
  exact (simClassOf_eq_of_equiv b.equivFun h_coords).symm

omit [Finite k'] [Finite L] in
/-- Let `b` be a basis of `L` over `k`, and `σ ∈ Gal(k'/k)`. Applying `σ` to the factor `k'` of
`k' ⊗[k] L` applies `σ` to the coordinates in the basis of `k' ⊗[k] L` over `k'` induced by `b`. -/
private lemma basis_repr_congr_one_apply (b : Basis (Fin m) k L) (σ : Gal(k'/k))
    (x : k' ⊗[k] L) (j : Fin m) :
    (basis k' b).repr (Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x) j =
      σ ((basis k' b).repr x j) := by
  induction x with
  | tmul a l => aesop
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Let `σ ∈ Gal(k'/k)` have fixed field `k` and act on `k' ⊗[k] L` through the factor `k'`. A unit
of `k' ⊗[k] L` is `1 ⊗ y` for a unit `y` of `L` exactly when `σ` fixes it. -/
private lemma mem_range_unitsMap_includeRight_iff {σ : Gal(k'/k)} (hσ : HasFixedField k σ)
    (x : (k' ⊗[k] L)ˣ) :
    x ∈ (Units.map (includeRight : L →ₐ[k] k' ⊗[k] L).toRingHom.toMonoidHom).range ↔
      Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x.val = x.val := by
  let b : Basis (Fin (finrank k L)) k L := Module.finBasis k L
  let B : Basis (Fin (finrank k L)) k' (k' ⊗[k] L) := basis k' b
  constructor
  · rintro ⟨y, rfl⟩
    simp
  intro hx
  -- the coordinates of `x` in `B` are fixed by `σ`, so they lie in `k`
  have h_coord_mem (j : Fin (finrank k L)) : ∃ c : k, algebraMap k k' c = B.repr x j :=
    hσ.ge <| show σ (B.repr x j) = B.repr x j by
      rw [← basis_repr_congr_one_apply k k' b σ x j, hx]
  choose c hc using h_coord_mem
  have h_tmul_eq : (1 : k') ⊗ₜ[k] b.equivFun.symm c = x.val :=
    B.ext_elem fun j ↦ by simp [B, hc, Finsupp.single_apply]
  have h_ne : b.equivFun.symm c ≠ 0 := fun h_zero ↦ x.ne_zero (by simp [← h_tmul_eq, h_zero])
  exact ⟨Units.mk0 _ h_ne, Units.ext h_tmul_eq⟩

omit [IsAlgClosed K] in
/-- Let `L` be an extension of `k` of degree `m` with basis `b`. Let `β` be the action of
`Gal(k'/k)` on `(k' ⊗[k] L)ˣ` through the factor `k'`, and let `ρ` map `(k' ⊗[k] L)ˣ ⋊ Gal(k'/k)` to
`GL_m(k') ⋊ Gal(k'/k)` by sending a unit to its multiplication matrix in the basis induced by `b`;
by `h_comp` this map turns `β` into the entrywise action `galActionGL`. Suppose `ϑ` is a character
of `(k' ⊗[k] L)ˣ ⋊ Gal(k'/k)` with `ϑ s = θ (φ u)` whenever `s` lies over some `σ` with fixed field
`k` and `s ^ orderOf σ = u`. Then the induction of `ϑ` along `ρ` descends over `k` to
`(New.Hall.greenCuspidal k θ).mulMoebius`, that is, to `((β_θ·μ) ∗ 𝟙)·μ`, where `μ` is the inverse
of `𝟙` for the induction product: its value at each such `s` equals that class function at
`s ^ orderOf σ ∈ GL_m(k)`. -/
private lemma descendsTo_induceClassFn_greenCuspidal_mulMoebius [Finite k] (hrank : finrank k L = m)
    (φ : k' ⊗[k] L →ₐ[k'] K) (b : Basis (Fin m) k L) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix (basis k' b)).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp
          (Units.map (leftMulMatrix (basis k' b)).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix (basis k' b)).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_descends : ∀ σ : Gal(k'/k), HasFixedField k σ →
      DescendsOnCoset rightHom σ inl ϑ fun u : (k' ⊗[k] L)ˣ ↦ θ (φ u.val)) :
    DescendsTo (induceClassFn rightHom ρ ϑ) (greenCuspidal k θ).mulMoebius := by
  subst hρ
  intro σ hσ
  let B : Basis (Fin m) k' (k' ⊗[k] L) := basis k' b
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- The units of `k' ⊗[k] L` fixed by `σ` are those of `L`.
  let ι : Lˣ →* (k' ⊗[k] L)ˣ :=
    Units.map (includeRight : L →ₐ[k] k' ⊗[k] L).toRingHom.toMonoidHom
  have hfix (x : (k' ⊗[k] L)ˣ) : x ∈ ι.range ↔ β σ x = x := by
    simpa [ι, Units.ext_iff, hβ_val] using mem_range_unitsMap_includeRight_iff k k' hσ x
  -- Descent commutes with induction (`DescendsOnCoset.induce`), so it remains to see by inner
  -- products that `(greenCuspidal k θ).mulMoebius` is induced from `Lˣ`: this is
  -- `rankInner_greenCuspidal_mulMoebius`.
  obtain ⟨r_GL, hr_GL, -⟩ := exists_isRootChoice_GL (n := Fin m) hσ
  -- `σ` acts on the units through a `σ`-semilinear ring map: both sides send `x` to `σ x ⊗ 1`
  have hg_semiconj : Function.Semiconj (algebraMap k' (k' ⊗[k] L)) σ
      (Algebra.TensorProduct.congr σ (1 : Gal(L/k)) : k' ⊗[k] L →+* k' ⊗[k] L) := fun _ ↦ rfl
  obtain ⟨r_units, hr_units, -⟩ := exists_isRootChoice (β := β)
    (Algebra.TensorProduct.congr σ (1 : Gal(L/k))) (hβ_val σ) hg_semiconj
    (Units.map_injective (RingHom.injective _)) hfix
  -- `ρ` sends a unit of `L` to its matrix in the basis `b`, seen over `k'`
  have h_comm (y : Lˣ) :
      SemidirectProduct.map (Units.map (leftMulMatrix B).toMonoidHom) (MonoidHom.id Gal(k'/k))
          h_comp ((SemidirectProduct.inl.comp ι) y) =
        (SemidirectProduct.inl.comp (Matrix.GeneralLinearGroup.map (algebraMap k k')))
          (Units.map (leftMulMatrix b).toMonoidHom y) := by
    ext i j
    · simp [B, ι, leftMulMatrix_eq_repr_mul]
    · rfl
  refine .induce hr_GL hϑ_char.isClassFunction (Units.map (leftMulMatrix b).toMonoidHom) h_comm
    hr_units (fun s γ ↦ hϑ_descends σ hσ s (ι γ)) isClassFunction_evalGL fun χ hχ ↦ ?_
  obtain ⟨Y, rfl⟩ := exists_eq_evalGL hχ
  -- `μ` is real, so it moves to the other side of the inner product
  have h_rank_eq : rankInner m (greenCuspidal k θ).mulMoebius Y =
      rankInner (finrank k L) (greenCuspidal k θ) Y.mulMoebius := by
    simp [← hrank, rankInner.eq_1, mul_right_comm, mul_assoc]
  -- the latter is a mean over `Lˣ` (`rankInner_greenCuspidal_mulMoebius`)
  rw [classInner_evalGL, Fintype.card_fin, h_rank_eq,
    rankInner_greenCuspidal_mulMoebius θ ((AlgHom.liftEquiv k k' L K).symm φ) Y]
  -- the matrix of `z` in `b` has the class of multiplication by `z`
  simp [ι, classInner, evalGL, simClassOf_leftMulMatrix]

omit [IsAlgClosed K] [Algebra k K] [IsScalarTower k k' K] in
/-- Descent over `k'` in `exists_torus_induced_descendsTo`. Let `B` be a `k'`-basis of `k' ⊗[k] L`,
let `β` be the action of `Gal(k'/k)` on `(k' ⊗[k] L)ˣ` through the factor `k'`, and let
`ρ : (k' ⊗[k] L)ˣ ⋊ Gal(k'/k) → GL_m(k') ⋊ Gal(k'/k)` send a unit to its matrix in `B`. If `ϑ` is a
character with `ϑ(s) = ∏_τ θ(φ(τ s₁))`, where `s₁` is the unit part of `s`, then the class function
induced from `ϑ` along `ρ` over `Gal(k'/k)` satisfies `DescendsTo` (equals `X` on `GL_m(k')`) for
every `X : Hall k'` whose rank-`m` inner product with every `Y` is the mean over units `t` of
`conj θ(φ(∏_τ τ t))` times `Y` at the class of multiplication by `t`. -/
private lemma descendsTo_induceClassFn_of_rankInner_eq (φ : k' ⊗[k] L →ₐ[k'] K)
    (B : Basis (Fin m) k' (k' ⊗[k] L)) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix B).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp (Units.map (leftMulMatrix B).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix B).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_eq_prod : ∀ s : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), θ (φ (β τ s.left)))
    (X : Hall k')
    (hX : ∀ Y : Hall k',
      rankInner m X Y =
        finMean fun t : (k' ⊗[k] L)ˣ ↦
          conj (θ (φ (∏ τ : Gal(k'/k),
              Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
            Y (simClassOf (mulLeft k' t.val))) :
    DescendsTo (induceClassFn rightHom ρ ϑ) X := by
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- Here `σ = 1`, and every unit of `k' ⊗[k] L` is its own root.
  intro σ hσ
  obtain rfl : σ = 1 := σ.ext fun x ↦ hσ.le ⟨x, rfl⟩
  obtain ⟨r_GL, hr_GL, -⟩ := exists_isRootChoice_GL (n := Fin m) hσ
  have hr_units : IsRootChoice (rightHom.comp ρ) 1 inl inl :=
    { injective := inl_injective
      -- `inl γ` lies over `1`, whose order is one
      map_apply := by simp [hρ]
      pow_orderOf := by simp
      map_conj := by simp [← map_inv, ← map_mul]
      -- the kernel of `rightHom` is the image of `inl`
      mem_range_of_conj := by simp +contextual [hρ, range_inl_eq_ker_rightHom] }
  have h_comm (t : (k' ⊗[k] L)ˣ) :
      ρ (inl t) = (SemidirectProduct.inl.comp (Matrix.GeneralLinearGroup.map (algebraMap k' k')))
        (t.map (leftMulMatrix B)) := by simp [hρ]
  have h_lift : DescendsOnCoset (rightHom.comp ρ) 1 inl ϑ (ϑ ∘ inl) := by simp_all [DescendsOnCoset]
  -- Descent commutes with induction; the inner products with class functions are those of `hX`.
  refine .induce hr_GL hϑ_char.isClassFunction (fun t ↦ t.map (leftMulMatrix B)) h_comm hr_units
    h_lift isClassFunction_evalGL fun χ hχ ↦ ?_
  obtain ⟨Y, rfl⟩ := exists_eq_evalGL hχ
  have h_summand (t : (k' ⊗[k] L)ˣ) :
      ϑ (inl t) =
        θ (φ (∏ τ : Gal(k'/k), Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val)) := by
    aesop (add simp [hϑ_eq_prod, hβ_val, map_prod])
  rw [classInner_evalGL, Fintype.card_fin, hX Y]
  -- the matrix of `t` in `B` has the class of multiplication by `t`
  simp [classInner, evalGL, simClassOf_leftMulMatrix, h_summand]

variable [Finite k]

omit [IsAlgClosed K] in
/-- Let `k ⊆ k'` be finite fields, `K` a field over `k'` with a multiplicative character `θ`, `L` an
extension of `k` of degree `m`, and `φ : k' ⊗[k] L → K` a `k'`-algebra map. (a) There is a character
`Φ` of `GL_m(k') ⋊ Gal(k'/k)` that (b) descends over `k` to `C_θ·μ`, and (c) descends over `k'` to
every `X : Hall k'` whose rank-`m` inner product with every `Y` is the mean over `t ∈ (k' ⊗[k] L)ˣ`
of `conj θ(φ(∏_τ τ t))` times `Y` at the class of multiplication by `t`. Here
`C_θ = greenCuspidal k θ = (β_θ·μ) ∗ 1`, `μ` is the inverse of the constant function 1 for parabolic
induction, `τ ∈ Gal(k'/k)` acts on the factor `k'`, and `DescendsTo Φ X` means `Φ(s) = X(s^{ord σ})`
whenever `s` lies over a `σ` whose fixed field is the field of `X`. -/
lemma exists_torus_induced_descendsTo (hrank : finrank k L = m) (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ Φ : GalSemidirect k k' (Fin m) → ℂ,
      -- (a)
      IsChar Φ ∧
      -- (b)
      DescendsTo Φ (greenCuspidal k θ).mulMoebius ∧
      -- (c)
      ∀ X : Hall k',
        (∀ Y : Hall k',
          rankInner m X Y =
            finMean fun t : (k' ⊗[k] L)ˣ ↦
              conj (θ (φ (∏ τ : Gal(k'/k),
                  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
                Y (simClassOf (mulLeft k' t.val))) →
        DescendsTo Φ X := by
  -- A basis of `L` embeds `Aˣ ⋊ Gal(k'/k)`, `A = k' ⊗ L`, in `GalSemidirect` (the map `ρ`);
  -- induce from there the character `ϑ (a, σ) = ∏ τ, θ (φ (τ a))`.
  let b : Basis (Fin m) k L := finBasisOfFinrankEq k L hrank
  let B : Basis (Fin m) k' (k' ⊗[k] L) := basis k' b
  have : Fintype (k' ⊗[k] L) := fintypeOfFintype B
  -- `σ` acts on `A` through the first factor, hence on coordinates in the basis `B`
  let g (σ : Gal(k'/k)) : k' ⊗[k] L ≃ₐ[k] k' ⊗[k] L := Algebra.TensorProduct.congr σ (1 : Gal(L/k))
  have hrepr (σ : Gal(k'/k)) (x : k' ⊗[k] L) (j : Fin m) : B.repr (g σ x) j = σ (B.repr x j) :=
    basis_repr_congr_one_apply k k' b σ x j
  let β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ :=
    .mk' (fun σ ↦ Units.mapEquiv (g σ).toMulEquiv) (by aesop (add simp B.ext_elem_iff))
  -- the matrix of `g σ x` in `B` is the matrix of `x` with `σ` applied to its entries
  have hβ_matrix (σ : Gal(k'/k)) :
      (Units.map (leftMulMatrix B).toMonoidHom).comp (β σ).toMonoidHom =
        (galActionGL k k' (Fin m) σ).toMonoidHom.comp
          (Units.map (leftMulMatrix B).toMonoidHom) := by
    ext
    simp [galActionGL, β, ← hrepr, B, g, Units.mapEquiv, leftMulMatrix_eq_repr_mul]
  let ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m) :=
    map (Units.map (leftMulMatrix B).toMonoidHom) (MonoidHom.id Gal(k'/k)) hβ_matrix
  obtain ⟨ϑ, hϑ_char, hϑ_eq_prod, hϑ_descends⟩ := exists_norm_char_semidirect β (θ.comp φ)
  have hΦ_char : IsChar (induceClassFn rightHom ρ ϑ) :=
    isChar_of_mem_virtualChars
      (induceClassFn_mem_virtualChars rightHom_surjective hϑ_char.mem_virtualChars)
  have hβ_val (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ) : (β τ u : k' ⊗[k] L) = g τ u := rfl
  refine ⟨induceClassFn rightHom ρ ϑ, hΦ_char, ?_, fun X hX ↦ ?_⟩
  · exact descendsTo_induceClassFn_greenCuspidal_mulMoebius k k' θ hrank φ b hβ_val hβ_matrix rfl
      hϑ_char hϑ_descends
  · exact descendsTo_induceClassFn_of_rankInner_eq k k' θ φ B hβ_val hβ_matrix rfl
      hϑ_char hϑ_eq_prod X hX

end GreenLift

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.LiftingGreenCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shintani lifting of Green's characters along extensions of prime degree

For an extension `k'/k` of finite fields of prime degree, the file shows that Green's characters of
`GL_m` lift from `k` to `k'` by true characters. `New.Hall k` is the ring of complex functions on
similarity classes of square matrices over `k` of all sizes, with parabolic induction as product,
and μ is the inverse of the constant function 1 in it. For a label `c` (monic, squarefree,
`c(0) ≠ 0`), `New.labelChar T c` is the product Ξ_c of Green's functions `New.greenTau T P` over the
irreducible factors `P` of `c`. `thetaChar T q x` is a character of `K` attached to `x` and a field
size `q`; for `x` in `k`, `thetaChar T |k| x` at the norm from `k'` is `thetaChar T |k'| x`.
`New.Lift Z F F'` says that in each rank `m` one `Z`-combination of characters of
`GL_m(k') ⋊ Gal(k'/k)` restricts to `F'` on `GL_m(k')` and is `F` of the norm on the cosets of the
`σ` with fixed field `k` (`New.DescendsTo Φ F` for `F` over `k`; for `F'` over `k'`,
`DescendsTo Φ F'` means `Φ ∘ inl = F'.evalGL`).

## Main definitions and results

* `New.sum_evalGL_prod_eq_zero_iff`: the element `∑ conj (χ g) g` of a parabolically induced
  character `χ` kills a vector `v` if and only if the corresponding sum over the block upper
  triangular matrices kills all translates of `v`.
* `New.exists_isChar_descendsTo_labelChar`: let `P` be irreducible of degree `r = [L : k]`, a label
  (`IsLabel r P`), with a root `x`. Then one character of `GL_r(k') ⋊ Gal(k'/k)` descends both to
  the cuspidal function of `θ_x` times `μ` and to `(-1) ^ r Ξ_P μ` over `k'`. This is used to lift
  `Ξ_P` from `k` to `k'`.
* `New.lift_detChar`: the lift of `χ ∘ det`.
* `New.DescendsTo.card_mul_classInner`: the inner product of two lifts in terms of the inner
  products over `k'` and over `k`.
* `New.shintani_lift_labelChar`: the lift by true characters for any label (`New.IsLabel`: monic,
  squarefree, non-zero constant term).

Notions from other files:
* `New.Hall.evalGL`: for `F : Hall k` and `g : GL n k`, the value of `F` at the similarity class of
  the endomorphism of `n → k` given by `g`.
* `New.blockHom b a`: the homomorphism sending a block upper triangular invertible matrix (for the
  level function `b`) to its diagonal block of level `a`.
* `New.classInner f h`: the inner product of complex functions on a finite set, the average of
  `conj (f g) * h g`; `New.Hall.rankInner n F H` is the same over `GL_n(k)` for functions on
  classes, `F.mulMoebius` is `F` times `μ`, and `New.finMean f` is the average of `f` over a finite
  type.

## Relation to the literature

Known result: Shintani lifting of characters of GL_n(F_q) to an extension field, with the lift
identified for Green's characters. Here the degree is prime, and only Green's characters with
squarefree labels and characters of the determinant are treated. For these, one character of the
semidirect product with the Galois group is the lifted character on GL_n(k'), and on the cosets of
the σ with fixed field k it is the original character at the norm; no bijection of characters is
given. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A. Silberger and E.-W. Zink, J.
Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction, Gluck-Isaacs, Illinois J. Math. 27
(1983).

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-!
## Frobenius reciprocity for parabolically induced characters

A criterion for the element `∑ conj (χ g) g` of a parabolically induced character `χ` to kill a
vector, in terms of the sum over the block upper triangular matrices.
-/

/-! ## A Galois-twisted character descending to Green's functions -/

section TorusLift

namespace New

open _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.ComplexConjugate _root_.LinearMap _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.FiniteField _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.IntermediateField _root_.IsGalois _root_.Units _root_.minpoly _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

attribute [local instance low] Fintype.ofFinite

variable {k L K : Type*} {r : ℕ}
  (k' : Type*) [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k'] [Field L]
  [Algebra k L] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {P : k[X]} {x : K}

omit [IsScalarTower k k' K] in
/-- Let irreducible polynomials `S` over `k'` and `P` over `k` have a common root `z`. Then
`deg S ∣ n ↔ deg P ∣ [k' : k] * n`, as both sides say that `z ^ |k'| ^ n = z`. -/
lemma natDegree_dvd_iff_of_common_root (hP : Irreducible P) {S : k'[X]} (hS : Irreducible S)
    {z : K} (hzS : Polynomial.aeval z S = 0) (hzP : Polynomial.aeval z P = 0) (n : ℕ) :
    S.natDegree ∣ n ↔ P.natDegree ∣ finrank k k' * n := by
  rw [← root_pow_card_pow_eq_self_iff hS hzS, ← root_pow_card_pow_eq_self_iff hP hzP, Nat.pow_mul,
    ← natCard_eq_pow_finrank (K := k) (V := k')]

/-- Let `x` be a root of the irreducible `P` over `k`, and let `a j < deg P` (`j < g`) be exponents
such that every root of `P` over `k'` is conjugate over `k'` to some `x ^ |k| ^ a j`. If
`g * [k'(x) : k'] = deg P` and `[k' : k] * [k'(x) : k'] = deg P * s`, then the map
`(j, i) ↦ F ^ (a j + deg P * i)`, for `F` the Frobenius of `k'` over `k`, is a bijection from
`Fin g × Fin s` onto `Gal(k'/k)`. -/
private lemma bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots (hP : Irreducible P)
    (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, Polynomial.aeval z (P.map (algebraMap k k')) = 0 →
      ∃ j : Fin g, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j)
    (hg : g * finrank k' k'⟮x⟯ = P.natDegree)
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s) :
    Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  -- Every element `F ^ u` of `Gal(k'/k)` is hit; both sides have `g * s = [k' : k]` elements.
  set F : k' ≃ₐ[k] k' := frobeniusAlgEquivOfAlgebraic k k'
  have h_surj : Surjective fun i : Fin g × Fin s ↦ F ^ (a i.1 + P.natDegree * i.2) := by
    refine (bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2.forall.mpr fun u ↦ ?_
    -- The root `x ^ |k| ^ u` of `P` is conjugate over `k'` to some `x ^ |k| ^ a j`.
    have h_root : Polynomial.aeval (x ^ Nat.card k ^ (u : ℕ)) (P.map (algebraMap k k')) = 0 := by
      simpa [hx, coe_frobeniusAlgHom] using P.aeval_algHom_apply (frobeniusAlgHom k K ^ (u : ℕ)) x
    obtain ⟨j, v, hv, a_lt, h_conj⟩ : ∃ j : Fin g, ∃ v < finrank k' k'⟮x⟯, a j < P.natDegree ∧
        (x ^ Nat.card k ^ (u : ℕ)) ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j :=
      roots _ h_root
    have h_mod : (u + finrank k k' * v) % P.natDegree = a j := by
      rw [natCard_eq_pow_finrank (K := k) (V := k'), ← pow_mul, ← pow_mul, ← pow_add,
        root_pow_card_pow_eq_iff_modEq hP hx] at h_conj
      exact mod_eq_of_modEq h_conj a_lt
    have h_bound : u + finrank k k' * v < P.natDegree * s := by nlinarith [u.isLt]
    have h_exp : a j + P.natDegree * ((u + finrank k k' * v) / P.natDegree) =
        u + finrank k k' * v := by rw [← h_mod, mod_add_div]
    refine ⟨(j, ⟨_, Nat.div_lt_of_lt_mul h_bound⟩), ?_⟩
    ext
    simp [h_exp, F, pow_add, pow_mul, coe_frobeniusAlgEquivOfAlgebraic,
      ← card_eq_pow_finrank, pow_card_pow]
  refine h_surj.bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  nlinarith [hP.natDegree_pos]

/-- Let `χ m : k' ⊗ L → k'(x)` be `k'`-algebra maps such that `χ 0` after the power
`F ^ (a j + deg P * i)` of the Frobenius `F` of `k'` over `k` is `χ (a j)` followed by the same
power of the Frobenius of `k'(x)` (`χ_frob`), and let these powers run once through `Gal(k'/k)`
(`frob_bij`). Then for a unit `t` of `k' ⊗ L`, `conj θ_x` at `χ 0` of the norm `∏ τ, τ t` is the
product over `j` of `conj θ_(x ^ |k| ^ a j)` at `χ (a j) t`. -/
private lemma conj_thetaChar_prod_eq_prod_conj_thetaChar (hP : Irreducible P)
    (hP_coeff : P.coeff 0 ≠ 0) (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯]
    [Finite k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s)
    (χ : ℕ → k' ⊗[k] L →ₐ[k'] k'⟮x⟯)
    (frob_bij : Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2))
    (χ_frob : ∀ (i : Fin g × Fin s) (t : k' ⊗[k] L),
      χ 0 (map (frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2)).toAlgHom
          (.id k L) t) =
        (frobeniusAlgEquivOfAlgebraic k k'⟮x⟯ ^ (a i.1 + P.natDegree * i.2)) (χ (a i.1) t))
    (t : (k' ⊗[k] L)ˣ) :
    conj (thetaChar T (.card k ^ P.natDegree) x
        (k'⟮x⟯.val.comp (χ 0) (∏ τ : Gal(k'/k), map τ.toAlgHom (.id k L) (t : k' ⊗[k] L)))) =
      ∏ j : Fin g, conj (thetaChar T (.card k'⟮x⟯) (x ^ .card k ^ a j) (χ (a j) t)) := by
  -- Group the norm by `j`. Each group is the `|k| ^ a j`-th power of the norm of `χ (a j) t` from
  -- `k'(x)` to its subfield with `|k| ^ deg P` elements, to which `thetaChar_eq_apply_norm_pow`
  -- applies.
  obtain ⟨x_pow, two_le⟩ := root_pow_card_pow_pred_eq_one hP hP_coeff hx
  have card_eq : Nat.card k'⟮x⟯ = (Nat.card k ^ P.natDegree) ^ s := by
    rw [← pow_mul, ← hs, finrank_mul_finrank, ← natCard_eq_pow_finrank]
  simp_rw [← frob_bij.prod_comp, map_prod, AlgHom.comp_apply, χ_frob, Fintype.prod_prod_type]
  congr! 1 with j
  -- the value `χ (a j) t`, seen in `K`, in the form of `thetaChar_eq_apply_norm_pow`
  have h_coe : ((χ (a j) (t : k' ⊗[k] L) : k'⟮x⟯) : K) =
      algebraMap k'⟮x⟯ K (t.map (χ (a j) : k' ⊗[k] L →* k'⟮x⟯)).val := rfl
  rw [h_coe, thetaChar_eq_apply_norm_pow T two_le x_pow Finite.one_lt_card card_eq rfl
    (algebraMap_pow_card_pred_eq_one _)]
  simp [prod_range, prod_pow, pow_add, pow_mul, coe_frobeniusAlgEquivOfAlgebraic,
    ← prod_pow_eq_pow_sum]

/-- Let `P` over `k` be irreducible and a label of degree `r` (`IsLabel r P`: monic, squarefree,
nonzero constant term), with a root `x` in `K`, and let `[L : k] = r`. There is a character `Φ` of
the semidirect product `GL_r(k') ⋊ Gal(k'/k)` that descends (`DescendsTo`) to `μ` times the
cuspidal function `greenCuspidal k θ_x`, where `θ_x = thetaChar T (|k| ^ r) x`. The same `Φ`
descends to `(-1) ^ r Ξ_P μ`, with `Ξ_P = labelChar T P` formed over `k'`. -/
lemma exists_isChar_descendsTo_labelChar_oai [Finite L] (hP : Irreducible P) (hP_label : IsLabel r P)
    (hx : Polynomial.aeval x P = 0) (hL_rank : finrank k L = r) :
    ∃ Φ : GalSemidirect k k' (Fin r) → ℂ,
      -- (a) a character
      IsChar Φ ∧
      -- (b) that lifts the function over `k` induced from the torus `Lˣ`
      DescendsTo Φ (greenCuspidal k (thetaChar T (Nat.card k ^ r) x)).mulMoebius ∧
      -- (c) and on `GL r k'` is, up to sign, the function with label `P` times `μ`
      DescendsTo Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMoebius) := by
  -- `exists_rankInner_labelChar_eq_finMean` gives a mean over the units of `k'(x) ^ g`. We identify
  -- `k' ⊗ L` with `k'(x) ^ g`, check that `thetaChar` of the norm `∏ τ, τ t` is the product of the
  -- characters, and conclude by `exists_torus_induced_descendsTo`.
  obtain ⟨hP_monic, -, rfl, hP_coeff⟩ :
    P.Monic ∧ Squarefree P ∧ P.natDegree = r ∧ P.coeff 0 ≠ 0 := id hP_label
  have hx_int : IsIntegral k' x := .tower_top ⟨P, hP_monic, hx⟩
  have := adjoin.finiteDimensional hx_int
  have : Finite k'⟮x⟯ := finite_of_finite k'
  have : Finite (k' ⊗[k] L) := finite_of_finite k'
  obtain ⟨g, a, roots, hg, h_avg⟩ := exists_rankInner_labelChar_eq_finMean k' T hP hx hx_int
    (hP_label.map k') dvd_rfl
  -- `s = [k'(x) : L]`, for an embedding `ψ` of `L` in `k'(x)`.
  obtain ⟨s, hs⟩ : P.natDegree ∣ finrank k k' * finrank k' k'⟮x⟯ := by
    rw [adjoin.finrank hx_int,
      ← natDegree_dvd_iff_of_common_root k' hP (irreducible hx_int) (minpoly.aeval k' x) hx]
  obtain ⟨ψ⟩ : Nonempty (L →ₐ[k] k'⟮x⟯) :=
    nonempty_algHom_of_finrank_dvd ⟨s, by rw [hL_rank, ← hs, finrank_mul_finrank]⟩
  let F : k' ≃ₐ[k] k' := frobeniusAlgEquivOfAlgebraic k k'
  let F_x : k'⟮x⟯ ≃ₐ[k] k'⟮x⟯ := frobeniusAlgEquivOfAlgebraic k k'⟮x⟯
  let n (i : Fin g × Fin s) : ℕ := a i.1 + P.natDegree * i.2
  -- On `L`, `χ m` is `ψ` followed by the inverse of `z ↦ z ^ |k| ^ m`.
  let χ (m : ℕ) : k' ⊗[k] L →ₐ[k'] k'⟮x⟯ := AlgHom.liftEquiv k k' L _ (.comp ↑(F_x ^ m)⁻¹ ψ)
  -- On `L` the map `z ↦ z ^ |k| ^ deg P` is the identity, so `n i` and `a i.1` act alike there.
  have χ_frob (i : Fin g × Fin s) (t : k' ⊗[k] L) :
      χ 0 (Algebra.TensorProduct.map (F ^ n i).toAlgHom (.id k L) t) =
        (F_x ^ n i) (χ (a i.1) t) := by
    induction t with
    | add t u ht hu => simp [ht, hu]
    | tmul c l =>
      simp [χ, n, F, F_x, Algebra.smul_def, mul_pow, ← map_pow, ← hL_rank,
        coe_frobeniusAlgEquivOfAlgebraic, pow_add, pow_mul, ← card_eq_pow_finrank, pow_card_pow,
        AlgEquiv.eq_symm_apply]
  -- Every element of `Gal(k'/k)` is `F ^ n i` for exactly one `i`.
  have frob_bij : Bijective (F ^ n ·) :=
    bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots k' hP hx roots hg hs
  -- The coordinates of `t` in the trace-dual basis are traces, which the `χ (a j) t` determine.
  let e := equivFinsuppOfBasisLeft (N := L) (finBasis k k').traceDual
  have coord (t : k' ⊗[k] L) (i : Fin (finrank k k')) :
      ψ (e t i) = ∑ τ : Gal(k'/k), χ 0 (map τ.toAlgHom (.id k L) (t * finBasis k k' i ⊗ₜ 1)) := by
    induction t with
    | add t u ht hu => simp [ht, hu, e, add_mul, sum_add_distrib]
    | tmul c l => simp [e, χ, ← sum_smul, -map_mul, ← trace_eq_sum_automorphisms]
  let π : k' ⊗[k] L →ₐ[k'] (Fin g → k'⟮x⟯) := AlgHom.pi fun j ↦ χ (a j)
  have π_inj : Injective π.toLinearMap := by
    refine fun t u htu ↦ e.injective (Finsupp.ext fun i ↦ ψ.injective ?_)
    simp_all [π, ← frob_bij.sum_comp, funext_iff]
  let E : k' ⊗[k] L ≃ₗ[k'] (Fin g → k'⟮x⟯) :=
    linearEquivOfInjective _ π_inj (by simp [*, finrank_pi_fintype])
  obtain ⟨Ψ, hΨ_char, hΨ_down, hΨ_up⟩ :=
    exists_torus_induced_descendsTo k k' (thetaChar T (.card k ^ P.natDegree) x) hL_rank
      (k'⟮x⟯.val.comp (χ 0))
  -- `E` respects multiplication, so it keeps the similarity classes of the multiplications.
  have h_cls (t : (k' ⊗[k] L)ˣ) :
      simClassOf (mulLeft k' (t : k' ⊗[k] L)) = simClassOf (mulLeft k' (π t)) :=
    simClassOf_eq_of_equiv E (map_mul π _)
  refine ⟨Ψ, hΨ_char, hΨ_down, hΨ_up _ fun B ↦ ?_⟩
  calc
    _ = (-1) ^ P.natDegree *
        rankInner P.natDegree (labelChar T (P.map (algebraMap k k'))) (mulMoebius B) := by
      simp [rankInner, mulMoebius, ← finMean_const_mul]
      ac_rfl
    _ = finMean fun u : Fin g → k'⟮x⟯ˣ ↦
          (∏ j : Fin g, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
            B (simClassOf (mulLeft k' fun j : Fin g ↦ (u j).val)) := h_avg B
    _ = finMean fun t : (k' ⊗[k] L)ˣ ↦
          conj (thetaChar T (.card k ^ P.natDegree) x
            (k'⟮x⟯.val.comp (χ 0) (∏ τ : Gal(k'/k), map τ.toAlgHom (.id k L) (t : k' ⊗[k] L)))) *
          B (simClassOf (mulLeft k' (t : k' ⊗[k] L))) := by
      -- Change variables by `E`: the weights agree by `conj_thetaChar_prod_eq_prod_conj_thetaChar`.
      refine finMean_equiv ((mapEquiv ⟨E.toEquiv, map_mul π⟩).trans .piUnits) fun t ↦ ?_
      simp only [h_cls t,
        conj_thetaChar_prod_eq_prod_conj_thetaChar k' T hP hP_coeff hx hs χ frob_bij χ_frob t]
      rfl

end New

end TorusLift
end GRHReadable
end

theorem solution.{u_1, u_2, u_3, u_4} : type_of% @GRHReadable.New.exists_isChar_descendsTo_labelChar_oai.{u_1, u_2, u_3, u_4} := @GRHReadable.New.exists_isChar_descendsTo_labelChar_oai.{u_1, u_2, u_3, u_4}
