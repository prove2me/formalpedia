-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.nonemptyFrac_twistedDivRange
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:37:30.668301+00:00
-- url     : https://prove2.me/submissions/8937778f-61fa-46e8-b7e7-dfa424abf82f

import Definitions.hex_5c.hex_33.Def_HodgeComputerFPT_NonemptyFrac_Core

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham FptCyclicHomotopy FptSymbols

namespace FptNonemptyFrac

universe u

section BasisAndFormsProof

variable (L : Type u) [Field L]

def omega4F : DeRhamAlg L (Frac4 L) :=
  ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)

/-- The 4 standard omitted-coordinate 3-forms `dx_{\hat j}` in `DeRhamAlg L (Frac4 L)`. -/
def dxHatF : Fin 4 → DeRhamAlg L (Frac4 L)
  | ⟨0, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨1, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨2, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 3)
  | ⟨3, _⟩ => ExteriorAlgebra.ι (Frac4 L) (fracBasis L 0) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 1) *
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L 2)

private lemma ι_mul_ι_anticomm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma deRhamTotalDiff_dxHatF (j : Fin 4) :
    deRhamTotalDiff L (Frac4 L) (dxHatF L j) = 0 := by
  have hd : ∀ k : Fin 4,
      deRhamTotalDiff L (Frac4 L) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L k)) = 0 := fun k => by
    rw [fracBasis_apply]; exact deRhamTotalDiff_ι_D L (Frac4 L) _
  fin_cases j <;>
    dsimp only [dxHatF] <;>
    simp only [deRhamTotalDiff_mul, hd, zero_mul, mul_zero, add_zero]

private lemma anticomm_mul_hat_aux {E : Type*} [Ring E] (e : Fin 4 → E)
    (hsq : ∀ k, e k * e k = 0) (hswap : ∀ a b, e a * e b = -(e b * e a)) (i j : Fin 4) :
    let dxHat : Fin 4 → E := fun
      | ⟨0, _⟩ => e 1 * e 2 * e 3
      | ⟨1, _⟩ => e 0 * e 2 * e 3
      | ⟨2, _⟩ => e 0 * e 1 * e 3
      | ⟨3, _⟩ => e 0 * e 1 * e 2
    e i * dxHat j = if i = j then (-1 : ℤ) ^ j.1 • (e 0 * e 1 * e 2 * e 3) else 0 := by
  intro dxHat
  have h01 : e 1 * e 0 = -(e 0 * e 1) := hswap 1 0
  have h02 : e 2 * e 0 = -(e 0 * e 2) := hswap 2 0
  have h03 : e 3 * e 0 = -(e 0 * e 3) := hswap 3 0
  have h12 : e 2 * e 1 = -(e 1 * e 2) := hswap 2 1
  have h13 : e 3 * e 1 = -(e 1 * e 3) := hswap 3 1
  have h23 : e 3 * e 2 = -(e 2 * e 3) := hswap 3 2
  have hf0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    dsimp only [dxHat] <;>
    simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
      one_zsmul, neg_one_zsmul] <;>
    simp only [hf0, hf1, hf2, hf3, ← mul_assoc, hsq, zero_mul]
  · rw [h01, neg_mul, neg_mul]
  · rw [h01, neg_mul, neg_mul, mul_assoc (e 0) (e 1) (e 1), hsq, mul_zero, zero_mul, neg_zero]
  · rw [h01, neg_mul, neg_mul, mul_assoc (e 0) (e 1) (e 1), hsq, mul_zero, zero_mul, neg_zero]
  · rw [h12, neg_mul, neg_mul, mul_assoc (e 1) (e 2) (e 2), hsq, mul_zero, zero_mul, neg_zero]
  · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 2), hsq, mul_zero, zero_mul, neg_zero]
  · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 1), h12, mul_neg, neg_mul, neg_neg,
      ← mul_assoc]
  · rw [h02, neg_mul, neg_mul, mul_assoc (e 0) (e 2) (e 1), h12, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_assoc (e 0 * e 1) (e 2) (e 2), hsq, mul_zero]
  · rw [h13, neg_mul, neg_mul, mul_assoc (e 1) (e 3) (e 2), h23, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_assoc (e 1 * e 2) (e 3) (e 3), hsq, mul_zero]
  · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 2), h23, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_assoc (e 0 * e 2) (e 3) (e 3), hsq, mul_zero]
  · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 1), h13, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_assoc (e 0 * e 1) (e 3) (e 3), hsq, mul_zero]
  · rw [h03, neg_mul, neg_mul, mul_assoc (e 0) (e 3) (e 1), h13, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_assoc (e 0 * e 1) (e 3) (e 2), h23, mul_neg, ← mul_assoc]

private lemma ι_fracBasis_mul_dxHatF (i j : Fin 4) :
    ExteriorAlgebra.ι (Frac4 L) (fracBasis L i) * ((-1 : ℤ) ^ j.1 • dxHatF L j) =
      if i = j then omega4F L else 0 := by
  let e : Fin 4 → DeRhamAlg L (Frac4 L) := fun k => ExteriorAlgebra.ι (Frac4 L) (fracBasis L k)
  have hraw : e i * dxHatF L j = if i = j then (-1 : ℤ) ^ j.1 • omega4F L else 0 :=
    anticomm_mul_hat_aux e (fun k => ExteriorAlgebra.ι_sq_zero _)
      (fun a b => ι_mul_ι_anticomm _ _) i j
  rw [mul_smul_comm]
  change (-1 : ℤ) ^ j.1 • (e i * dxHatF L j) = _
  rw [hraw]
  split_ifs with hij
  · rw [smul_smul, ← sq, show ((-1 : ℤ) ^ j.1) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      one_zsmul]
  · simp

private lemma topCoeffF_omega4F : topCoeffF L (omega4F L) = 1 := by
  have hcontr : ∀ (i j : Fin 4),
      interiorContraction ((fracBasis L).coord i) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L j)) =
        if i = j then 1 else 0 := fun i j => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (fracBasis L).repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  dsimp only [topCoeffF, omega4F]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    interiorContraction_mul, hcontr, deRhamParity_ι,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ↓reduceIte, mul_zero, one_mul, add_zero, map_one]

/-- Every triple wedge `e_{a} ∧ e_{b} ∧ e_{c}` of 4 basis vectors is a `Frac4 L`-linear
combination of `(-1)^j dx_{\hat j}`. -/
private lemma triple_in_span_dxHatF (a b c : Fin 4) :
    ∃ coeff : Fin 4 → Frac4 L,
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L a) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L b) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L c) =
      ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
  -- Helper: swapping adjacent factors negates the product; equal factors vanish.
  have hord : ∀ (x y z : Fin 4), x < y → y < z →
      ∃ coeff : Fin 4 → Frac4 L,
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L x) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L y) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L z) =
        ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    intro x y z hxy hyz
    have hcases : (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 0 ∧ y = 2 ∧ z = 3) ∨
        (x = 0 ∧ y = 1 ∧ z = 3) ∨ (x = 0 ∧ y = 1 ∧ z = 2) := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨![1, 0, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF]
    · refine ⟨![0, -1, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF]
    · refine ⟨![0, 0, 1, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF, show (-1 : ℤ) ^ 2 = 1 by norm_num]
    · refine ⟨![0, 0, 0, -1], ?_⟩
      rw [Fin.sum_univ_four]; simp [dxHatF, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  have hneg : ∀ {t : DeRhamAlg L (Frac4 L)},
      (∃ coeff : Fin 4 → Frac4 L, t = ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j)) →
      ∃ coeff : Fin 4 → Frac4 L, -t = ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    rintro t ⟨coeff, ht⟩
    refine ⟨-coeff, ?_⟩
    rw [ht, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hsort2 : ∀ (x y z : Fin 4), x < y →
      ∃ coeff : Fin 4 → Frac4 L,
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L x) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L y) *
          ExteriorAlgebra.ι (Frac4 L) (fracBasis L z) =
        ∑ j : Fin 4, coeff j • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    intro x y z hxy
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact hord x y z hxy hyz
    · refine ⟨0, ?_⟩
      rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]; simp
    · rw [mul_assoc, ι_mul_ι_anticomm (fracBasis L y) (fracBasis L z), mul_neg, ← mul_assoc]
      apply hneg
      rcases lt_trichotomy x z with hxz | rfl | hzx
      · exact hord x z y hxz hzy
      · refine ⟨0, ?_⟩
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]; simp
      · rw [ι_mul_ι_anticomm (fracBasis L x) (fracBasis L z), neg_mul]
        apply hneg
        exact hord z x y hzx hxy
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hsort2 a b c hab
  · refine ⟨0, ?_⟩
    rw [ExteriorAlgebra.ι_sq_zero, zero_mul]; simp
  · rw [ι_mul_ι_anticomm (fracBasis L a) (fracBasis L b), neg_mul]
    apply hneg
    exact hsort2 b a c hba

end BasisAndFormsProof

section TwistedDivergence

variable {L : Type u} [Field L] [CharZero L]

omit [CharZero L] in
/-- Key divergence identity in `DeRhamAlg L (Frac4 L)`: for every 3-form `η ∈ Ω³(Frac4 L)`,
`topCoeffF (∇_{1/3} η) = ∑ i, (∂_i V_i + (1/3) (H⁻¹ ∂_i H) V_i)` with `V_i = hatCoeffF i η`. -/
private lemma hhat_eval_aux (i j : Fin 4) :
    hatCoeffF L i ((-1 : ℤ) ^ j.1 • dxHatF L j) = if i = j then 1 else 0 := by
  have hcontr : ∀ (a b : Fin 4),
      interiorContraction ((fracBasis L).coord a) (ExteriorAlgebra.ι (Frac4 L) (fracBasis L b)) =
        if a = b then 1 else 0 := fun a b => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (fracBasis L).repr_self]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  fin_cases i <;> fin_cases j <;>
    dsimp only [hatCoeffF, dxHatF] <;>
    simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
      LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_neg, map_mul,
      interiorContraction_mul, hcontr, deRhamParity_ι,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
      neg_zero, map_zero, map_one]

omit [CharZero L] in
private lemma hdecomp_aux (x : DeRhamAlg L (Frac4 L))
    (hx : x ∈ ⋀[Frac4 L]^3 (KaehlerDifferential L (Frac4 L))) :
    x = ∑ j : Fin 4, hatCoeffF L j x • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
  have hspan_eq : ∀ y : DeRhamAlg L (Frac4 L),
      (∃ c : Fin 4 → Frac4 L, y = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • dxHatF L j)) →
      y = ∑ j : Fin 4, hatCoeffF L j y • ((-1 : ℤ) ^ j.1 • dxHatF L j) := by
    rintro y ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [map_sum, Finset.sum_eq_single j]
    · simp only [map_smul, hhat_eval_aux (L := L) j j, ↓reduceIte, smul_eq_mul, mul_one]
    · intro k _ hkj; simp only [map_smul, hhat_eval_aux (L := L) j k, Ne.symm hkj, ↓reduceIte, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  apply hspan_eq
  refine exteriorPower_basis_add_induction (fracBasis L) 3
    (fun t => ∃ c : Fin 4 → Frac4 L, t = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • dxHatF L j))
    ⟨0, by simp⟩
    (fun u v ⟨cu, hu⟩ ⟨cv, hv⟩ => ⟨cu + cv, by rw [hu, hv, ← Finset.sum_add_distrib]; simp [add_smul]⟩)
    (fun a idx => ?_) hx
  have hι3 : ExteriorAlgebra.ιMulti (Frac4 L) 3 (fracBasis L ∘ idx) =
      ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 0)) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 1)) *
        ExteriorAlgebra.ι (Frac4 L) (fracBasis L (idx 2)) := by
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      ← mul_assoc]
  obtain ⟨c, hc⟩ := triple_in_span_dxHatF L (idx 0) (idx 1) (idx 2)
  refine ⟨fun j => a * c j, ?_⟩
  rw [hι3, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]

omit [CharZero L] in
private lemma hD_frac_aux (b : Frac4 L) :
    KaehlerDifferential.D L (Frac4 L) b = ∑ i : Fin 4, spatialPartial L i b • fracBasis L i := by
  conv_lhs => rw [← (fracBasis L).sum_repr (KaehlerDifferential.D L (Frac4 L) b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((fracBasis L).coord i (KaehlerDifferential.D L (Frac4 L) b)) • fracBasis L i = _
  rw [fracBasis_coord_D]

omit [CharZero L] in
private lemma hd_part_aux (j : Fin 4) (V : Frac4 L) :
    deRhamTotalDiff L (Frac4 L) (V • ((-1 : ℤ) ^ j.1 • dxHatF L j)) =
      spatialPartial L j V • omega4F L := by
  have hdz0 : deRhamTotalDiff L (Frac4 L) ((-1 : ℤ) ^ j.1 • dxHatF L j) = 0 := by
    rw [map_zsmul, deRhamTotalDiff_dxHatF, smul_zero]
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hdz0, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, hD_frac_aux, map_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · simp only [map_smul, smul_mul_assoc, ι_fracBasis_mul_dxHatF, ↓reduceIte]
  · intro i _ hij
    simp only [map_smul, smul_mul_assoc, ι_fracBasis_mul_dxHatF, hij, ↓reduceIte, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

omit [CharZero L] in
private lemma hw_part_aux (H : MvPolynomial (Fin 4) L) (j : Fin 4) (V : Frac4 L) :
    ((ιFrac L H)⁻¹ • ExteriorAlgebra.ι (Frac4 L)
        (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) *
        (V • ((-1 : ℤ) ^ j.1 • dxHatF L j)) =
      (((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv j H)) * V) • omega4F L := by
  rw [hD_frac_aux, map_sum, Finset.smul_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [map_smul, spatialPartial_algebraMap, smul_smul, smul_mul_assoc,
      mul_smul_comm V, ι_fracBasis_mul_dxHatF]
    simp only [↓reduceIte, smul_smul]
  · intro i _ hij
    rw [map_smul, smul_smul, smul_mul_assoc, mul_smul_comm V,
      ι_fracBasis_mul_dxHatF]
    simp only [hij, ↓reduceIte, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

omit [CharZero L] in
private lemma hterm_aux (H : MvPolynomial (Fin 4) L) (j : Fin 4) (V : Frac4 L) :
    let dz := (-1 : ℤ) ^ j.1 • dxHatF L j
    topCoeffF L (deRhamTotalDiff L (Frac4 L) (V • dz) +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ • ExteriorAlgebra.ι (Frac4 L)
        (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * (V • dz))) =
    spatialPartial L j V +
      (3 : L)⁻¹ • ((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv j H)) * V := by
  dsimp only
  rw [hd_part_aux (L := L) j V, hw_part_aux (L := L) H j V, map_add,
    ← algebraMap_smul (Frac4 L) (3 : L)⁻¹, map_smul, map_smul, map_smul, topCoeffF_omega4F]
  simp only [smul_eq_mul, mul_one, smul_mul_assoc, ← Algebra.smul_def]

omit [CharZero L] in
theorem topCoeffF_twistedDiff_three {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (η : deRhamModule L (Frac4 L) 3) :
    let hH0 : ιFrac L H ≠ 0 := fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
    topCoeffF L (twistedDiff (hu := IsUnit.mk0 (ιFrac L H) hH0) 3 η).1 =
      ∑ i : Fin 4,
        (spatialPartial L i (hatCoeffF L i η.1) +
          (3 : L)⁻¹ • ((ιFrac L H)⁻¹ * ιFrac L (MvPolynomial.pderiv i H)) * hatCoeffF L i η.1) := by
  intro hH0
  have hη_eq := hdecomp_aux (L := L) η.1 η.2
  change topCoeffF L (deRhamTotalDiff L (Frac4 L) η.1 +
      (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * η.1)) = _
  have hinv_eq : (↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) = (ιFrac L H)⁻¹ :=
    inv_eq_of_mul_eq_one_right (IsUnit.mk0 (ιFrac L H) hH0).unit.mul_inv |> Eq.symm
  rw [hinv_eq]
  conv_lhs => rw [hη_eq]
  rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => hterm_aux (L := L) H j (hatCoeffF L j η.1)

omit [CharZero L] in
private lemma deRhamTotalDiff_inv_algebraMap (x : Frac4 L) (hx : x ≠ 0) :
    deRhamTotalDiff L (Frac4 L) (algebraMap (Frac4 L) (DeRhamAlg L (Frac4 L)) x⁻¹) =
      -(x⁻¹ ^ 2) • ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) x) := by
  rw [deRhamTotalDiff_algebraMap]
  have hD1 := congrArg (KaehlerDifferential.D L (Frac4 L)) (mul_inv_cancel₀ hx)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hD1
  have hD2 : x • KaehlerDifferential.D L (Frac4 L) x⁻¹ =
      -(x⁻¹ • KaehlerDifferential.D L (Frac4 L) x) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using hD1
  have hD3 := congrArg (x⁻¹ • ·) hD2
  simp only [smul_smul, inv_mul_cancel₀ hx, one_smul, smul_neg, ← sq] at hD3
  rw [hD3, map_neg, map_smul, ← neg_smul]

omit [CharZero L] in
private lemma deRhamTotalDiff_inv_dH (x : Frac4 L) (hx : x ≠ 0) :
    deRhamTotalDiff L (Frac4 L)
      (x⁻¹ • ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) x)) = 0 := by
  let dH := ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) x)
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_inv_algebraMap (L := L) x hx,
    show deRhamTotalDiff L (Frac4 L) dH = 0 from deRhamTotalDiff_ι_D L (Frac4 L) x,
    mul_zero, add_zero, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

private lemma smul_sq_zero_mul {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (a : R) (d x : E) (hd : d * d = 0) :
    (a • d) * ((a • d) * x) = 0 := by
  rw [← mul_assoc, smul_mul_assoc, mul_smul_comm, hd, smul_zero, smul_zero, zero_mul]

private lemma twistedDiff_kappa_alg {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (c3 c6 : R) (w x dx dwx : E)
    (hdwx : dwx = -(c6 • (w * dx)))
    (hsq : w * (w * x) = 0) :
    dwx + c3 • (w * (c6 • w * x)) = -(c6 • w * (dx + c3 • (w * x))) := by
  rw [hdwx, smul_mul_assoc, mul_smul_comm, hsq, smul_zero, smul_zero, add_zero,
    mul_add, mul_smul_comm, smul_mul_assoc c6, smul_mul_assoc c6, hsq,
    smul_zero, smul_zero, add_zero]

omit [CharZero L] in
lemma twistedDiff_kappaF_total {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (α : DeRhamAlg L (Frac4 L)) :
    (deRhamTotalDiff L (Frac4 L) (kappaF H α) +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * kappaF H α)) =
    -(kappaF H (deRhamTotalDiff L (Frac4 L) α +
      (3 : L)⁻¹ • (((ιFrac L H)⁻¹ •
        ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * α))) := by
  have hH0 : ιFrac L H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  let dH := ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))
  let w := (ιFrac L H)⁻¹ • dH
  have hd_w : deRhamTotalDiff L (Frac4 L) w = 0 := deRhamTotalDiff_inv_dH (L := L) (ιFrac L H) hH0
  have hp_w : deRhamParity L (Frac4 L) w = -w := by
    rw [map_smul, deRhamParity_ι, smul_neg]
  have hdwx : deRhamTotalDiff L (Frac4 L) ((6 : L)⁻¹ • w * α) =
      -((6 : L)⁻¹ • (w * deRhamTotalDiff L (Frac4 L) α)) := by
    rw [smul_mul_assoc, map_smul, deRhamTotalDiff_mul, hd_w, zero_mul, zero_add,
      hp_w, neg_mul, smul_neg]
  have hsq : w * (w * α) = 0 :=
    smul_sq_zero_mul (ιFrac L H)⁻¹ dH α (ExteriorAlgebra.ι_sq_zero _)
  exact twistedDiff_kappa_alg (3 : L)⁻¹ (6 : L)⁻¹ w α (deRhamTotalDiff L (Frac4 L) α)
    (deRhamTotalDiff L (Frac4 L) ((6 : L)⁻¹ • w * α)) hdwx hsq

/-- If a 3-form `α ∈ Ω³(Frac4 L)` is twisted-exact (`α = ∇_{1/3} β`), then
`H² · topCoeffF (κ_F ∧ α)` lies in `FptSymbols.twistedDivRange H`. -/
theorem topCoeffF_kappaF_mem_twistedDivRange_of_twistedExact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (α : deRhamModule L (Frac4 L) 3) (β : deRhamModule L (Frac4 L) 2)
    (hα : α = twistedDiff (hu := IsUnit.mk0 (ιFrac L H) (fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
        (h0.trans (map_zero _).symm)))) 2 β) :
    (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1) ∈ twistedDivRange H := by
  have hH0 : ιFrac L H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  have hinv_eq : (↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) = (ιFrac L H)⁻¹ :=
    inv_eq_of_mul_eq_one_right (IsUnit.mk0 (ιFrac L H) hH0).unit.mul_inv |> Eq.symm
  let η : deRhamModule L (Frac4 L) 3 :=
    ⟨-(kappaF H β.1), Submodule.neg_mem _ (kappaF_mem_exteriorPower H β)⟩
  have hκα : kappaF H α.1 = (twistedDiff (hu := IsUnit.mk0 (ιFrac L H) hH0) 3 η).1 := by
    have hanti := twistedDiff_kappaF_total hH_ne β.1
    rw [hα]
    change kappaF H (deRhamTotalDiff L (Frac4 L) β.1 +
        (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
          ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * β.1)) =
      deRhamTotalDiff L (Frac4 L) (-(kappaF H β.1)) +
        (3 : L)⁻¹ • (((↑(IsUnit.mk0 (ιFrac L H) hH0).unit⁻¹ : Frac4 L) •
          ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * (-(kappaF H β.1)))
    rw [hinv_eq, map_neg, mul_neg, smul_neg, ← neg_add, hanti, neg_neg]
  let W : Fin 4 → Frac4 L := fun i => (ιFrac L H) ^ 2 * hatCoeffF L i η.1
  refine ⟨W, ?_⟩
  change twistedDiv H W = (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1)
  rw [hκα, topCoeffF_twistedDiff_three hH_ne η, Finset.mul_sum]
  unfold twistedDiv
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [W]
  rw [(spatialPartial L i).leibniz, Derivation.leibniz_pow, spatialPartial_algebraMap]
  simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def]
  have h3 : (3 : Frac4 L) ≠ 0 := by norm_num
  have hcast3 : (algebraMap L (Frac4 L)) (3 : L)⁻¹ = (3 : Frac4 L)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [hcast3]
  field_simp [hH0, h3]
  ring

/-- Deck-projection descent on `CubicExt h` for any unit `h` in any `L`-algebra `A`:
if `u • ofBase(α) = d η` in `Ω^{p+1}(CubicExt h)`, then `α` is twisted-exact over `A`. -/
theorem exists_twisted_primitive_of_cubicExt_exact_gen
    {A : Type u} [CommRing A] [Algebra L A] {h : A} (hu : IsUnit h)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (α : deRhamModule L A (p + 1))
    (η : deRhamModule L (CubicExt h) p)
    (hη : CubicExt.uElem (h := h) •
        deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α =
      deRhamDiff L (CubicExt h) p η) :
    ∃ β : deRhamModule L A p, α = twistedDiff (K := L) hu p β := by
  let B := CubicExt h
  let deckAlg : B →ₐ[L] B := (CubicExt.deckAut (K := L) (h := h) ζ (zeta_cube hζ)).toAlgHom
  let dp : deRhamModule L B p →ₗ[L] deRhamModule L B p := deRhamMap deckAlg p
  let dp1 : deRhamModule L B (p + 1) →ₗ[L] deRhamModule L B (p + 1) := deRhamMap deckAlg (p + 1)
  have hd_cube : ∀ x : deRhamModule L B p, dp (dp (dp x)) = x := fun x =>
    Subtype.ext (deckDeRhamAlg_cube (K := L) (h := h) ζ hζ x.1)
  have hd_comm : ∀ x : deRhamModule L B p,
      deRhamDiff L B p (dp x) = dp1 (deRhamDiff L B p x) := fun x =>
    (deRhamMap_diff deckAlg p x).symm
  let ηζ : deRhamModule L B p :=
    (3 : L)⁻¹ • (η + (ζ ^ 2) • dp η + ζ • dp (dp η))
  have hηζ_eq : dp ηζ = ζ • ηζ := by
    dsimp only [ηζ]
    rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
      LinearMap.map_smul, hd_cube, smul_comm ζ (3 : L)⁻¹]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show ζ * ζ ^ 2 = 1 by rw [← pow_succ', zeta_cube hζ], one_smul, ← sq]
    abel
  have hηζ_eig : (ηζ : (deRhamComplex L B).obj (Int.ofNat p)) ∈
      eigenSubmodule (deRhamComplex L B) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
    (mem_eigenSubmodule_iff (deRhamComplex L B) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) ηζ).mpr
      hηζ_eq
  let z : deRhamModule L B (p + 1) :=
    CubicExt.uElem (h := h) •
      deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α
  have hz_eig : dp1 z = ζ • z := by
    apply Subtype.ext
    have hfix : deRhamAlgMap deckAlg
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1 =
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1 := by
      change ((deRhamAlgMap deckAlg).comp
        (deRhamAlgMap (CubicExt.ofBase (K := L) (h := h)))) α.1 = _
      rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
      rfl
    change deRhamAlgMap deckAlg (CubicExt.uElem (h := h) •
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1) =
      ζ • (CubicExt.uElem (h := h) •
        (deRhamMap (CubicExt.ofBase (K := L) (h := h)) (p + 1) α).1)
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
      show deckAlg (CubicExt.uElem (h := h)) = ζ • CubicExt.uElem (h := h) from
        CubicExt.deckAut_uElem _ _,
      hfix, smul_assoc, ← Algebra.smul_def]
  have hdη : deRhamDiff L B p η = z := hη.symm
  have hdηζ : deRhamDiff L B p ηζ = z := by
    dsimp only [ηζ]
    rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
      LinearMap.map_smul, hd_comm, hd_comm, hd_comm, hdη, hz_eig, LinearMap.map_smul, hz_eig,
      smul_smul, smul_smul, smul_smul,
      show ζ ^ 2 * ζ = 1 by rw [← pow_succ, zeta_cube hζ],
      show ζ * ζ * ζ = 1 by rw [← sq, ← pow_succ, zeta_cube hζ], one_smul]
    have h3 : (3 : L) ≠ 0 := by norm_num
    have hsum : z + z + z = (3 : L) • z := by
      have h31 : (3 : L) = 1 + 1 + 1 := by norm_num
      rw [h31, add_smul, add_smul, one_smul]
    rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]
  let β : deRhamModule L A p := (etale_twisted_equiv (K := L) hu ζ hζ p).symm ⟨ηζ, hηζ_eig⟩
  refine ⟨β, ?_⟩
  apply (etale_twisted_equiv (K := L) hu ζ hζ (p + 1)).injective
  have hcomm := LinearMap.congr_fun ((etaleTwistedChainMap (K := L) hu ζ hζ).comm (Int.ofNat p)) β
  have hβ_apply : (etale_twisted_equiv (K := L) hu ζ hζ p) β = ⟨ηζ, hηζ_eig⟩ :=
    (etale_twisted_equiv (K := L) hu ζ hζ p).apply_symm_apply ⟨ηζ, hηζ_eig⟩
  apply Subtype.ext
  have hcomm_val : deRhamDiff L B p ((etale_twisted_equiv (K := L) hu ζ hζ p) β).1 =
      ((etale_twisted_equiv (K := L) hu ζ hζ (p + 1)) (twistedDiff (K := L) hu p β)).1 :=
    congrArg Subtype.val hcomm
  rw [hβ_apply] at hcomm_val
  exact hdηζ.symm.trans hcomm_val

/-- Deck-projection descent on `CubicExt (ι_F H)`: if `u • ofBase(α) = d η` for a 2-form `η`
over `CubicExt (ι_F H)`, then `α` is twisted-exact over `Frac4 L`. -/
theorem exists_twisted_primitive_of_cubicExt_exact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : CubicExt.uElem (h := ιFrac L H) •
        deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 α =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 η) :
    ∃ β : deRhamModule L (Frac4 L) 2,
      α = twistedDiff (hu := IsUnit.mk0 (ιFrac L H) (fun h0 =>
        hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
          (h0.trans (map_zero _).symm)))) 2 β :=
  exists_twisted_primitive_of_cubicExt_exact_gen
    (IsUnit.mk0 (ιFrac L H) (fun h0 =>
      hH_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L)
        (h0.trans (map_zero _).symm))))
    ζ hζ 2 α η hη

/-- **Main Vanishing Theorem over `Frac(L[x₀, x₁, x₂, x₃])`:**
If `u • ofBase(α) = d η` in `Ω³(CubicExt (ι_F H))`, then
`H² · topCoeffF (κ_F ∧ α) ∈ FptSymbols.twistedDivRange H`. -/
theorem topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : CubicExt.uElem (h := ιFrac L H) •
        deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 α =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 η) :
    (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1) ∈ twistedDivRange H := by
  obtain ⟨β, hβ⟩ := exists_twisted_primitive_of_cubicExt_exact hH_ne ζ hζ α η hη
  exact topCoeffF_kappaF_mem_twistedDivRange_of_twistedExact hH_ne α β hβ

end TwistedDivergence

end FptNonemptyFrac

end

open HodgeComputer.CechDeRham FptCyclicHomotopy FptSymbols FptNonemptyFrac

universe u

theorem solution {L : Type u} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : SMul.smul (CubicExt.uElem (h := ιFrac L H))
        ((deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3).toFun α) =
      (deRhamDiff L (CubicExt (ιFrac L H)) 2).toFun η) :
    (ιFrac L H) ^ 2 * (topCoeffF L).toFun (kappaF H α.1) ∈ twistedDivRange H :=
  FptNonemptyFrac.topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact hH_ne ζ hζ α η hη
