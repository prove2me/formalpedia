-- Prove2me | solution 1 for NCFactorClosure607.Circuits.Aux.poly_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:56:46.430856+00:00
-- url     : https://prove2.me/submissions/72e51849-6437-48e6-9246-df1d48443edc

import Mathlib
import Definitions.hex_89.hex_42.Def_NCFactorClosure607_Circuits_Polynomials

open NCFactorClosure607.Circuits

namespace NCFactorClosure607.Circuits.BAS

variable {F : Type*} [Field F] {X : Type*}

lemma mapDomain_rev_mul (x y : MonoidAlgebra F (FreeMonoid X)) :
    MonoidAlgebra.mapDomain FreeMonoid.reverse (x * y) =
      MonoidAlgebra.mapDomain FreeMonoid.reverse y * MonoidAlgebra.mapDomain FreeMonoid.reverse x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => simp [add_mul, mul_add, MonoidAlgebra.mapDomain_add, ha, hb]
  | single m r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add a b ha hb => simp [add_mul, mul_add, MonoidAlgebra.mapDomain_add, ha, hb]
    | single m' r' =>
      simp [MonoidAlgebra.mapDomain_single, FreeMonoid.reverse_mul, mul_comm]

lemma equiv_ι (x : X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι F x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : F) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]

lemma equiv_algebraMap (r : F) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap F (FreeAlgebra F X) r) =
      MonoidAlgebra.single (1 : FreeMonoid X) r := by
  rw [AlgEquiv.commutes, MonoidAlgebra.coe_algebraMap]
  simp

lemma equiv_star (P : FreeAlgebra F X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (star P) =
      MonoidAlgebra.mapDomain FreeMonoid.reverse (FreeAlgebra.equivMonoidAlgebraFreeMonoid P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [FreeAlgebra.star_algebraMap, equiv_algebraMap, MonoidAlgebra.mapDomain_single]
    rfl
  | grade1 x =>
    rw [FreeAlgebra.star_ι, equiv_ι, MonoidAlgebra.mapDomain_single, FreeMonoid.reverse_of]
  | mul a b ha hb =>
    rw [star_mul, map_mul, map_mul, ha, hb, mapDomain_rev_mul]
  | add a b ha hb =>
    rw [star_add, map_add, map_add, ha, hb, MonoidAlgebra.mapDomain_add]

lemma rev_inj : Function.Injective (FreeMonoid.reverse : FreeMonoid X → FreeMonoid X) := by
  intro a b h
  rw [← FreeMonoid.reverse_reverse (a := a), h, FreeMonoid.reverse_reverse]

lemma coeff_star (P : FreeAlgebra F X) (w : FreeMonoid X) :
    coeff w (star P) = coeff w.reverse P := by
  unfold coeff coeffs
  rw [equiv_star, MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← FreeMonoid.reverse_reverse (a := w)]
  exact Finsupp.mapDomain_apply rev_inj _ _

lemma len_rev (w : FreeMonoid X) : w.reverse.toList.length = w.toList.length := by
  change (w.toList.reverse).length = _
  simp

lemma ncDeg_star_le (P : FreeAlgebra F X) : ncDeg (star P) ≤ ncDeg P := by
  apply Finset.sup_le
  intro w hw
  have h1 : coeff w (star P) ≠ 0 := Finsupp.mem_support_iff.1 hw
  rw [coeff_star] at h1
  have := Finset.le_sup (f := fun w : FreeMonoid X => w.toList.length)
    (Finsupp.mem_support_iff.2 h1)
  simp only [len_rev] at this
  exact this

end NCFactorClosure607.Circuits.BAS

open NCFactorClosure607.Circuits.BAS in
theorem solution {F : Type*} [Field F] {X : Type*} :
    (∀ (P : FreeAlgebra F X) (w : FreeMonoid X),
        coeff w (star P) = coeff (FreeMonoid.ofList w.toList.reverse) P) ∧
    (∀ P : FreeAlgebra F X, ncDeg (star P) = ncDeg P) ∧
    (∀ (P : FreeAlgebra F X) (D : ℕ), DegLE P D → ncDeg P ≤ D) ∧
    (∀ P : FreeAlgebra F X, ncDeg P = 0 → P = algebraMap F (FreeAlgebra F X) (coeff 1 P)) := by
  classical
  refine ⟨fun P w => coeff_star P w, fun P => ?_, fun P D hD => ?_, fun P hP => ?_⟩
  · apply le_antisymm (ncDeg_star_le P)
    have := ncDeg_star_le (star P)
    rwa [star_star] at this
  · apply Finset.sup_le
    intro w hw
    exact hD w (Finsupp.mem_support_iff.1 hw)
  · apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    rw [equiv_algebraMap]
    apply MonoidAlgebra.ext
    ext w
    rw [MonoidAlgebra.coeff_single]
    by_cases hw : w = 1
    · subst hw
      simp [coeff, coeffs]
    · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
      by_contra hne
      have hmem : w ∈ (coeffs P).support := Finsupp.mem_support_iff.2 hne
      have := Finset.le_sup (f := fun w : FreeMonoid X => w.toList.length) hmem
      change w.toList.length ≤ ncDeg P at this
      rw [hP, Nat.le_zero, List.length_eq_zero_iff] at this
      exact hw (FreeMonoid.toList.injective (by simpa using this))
