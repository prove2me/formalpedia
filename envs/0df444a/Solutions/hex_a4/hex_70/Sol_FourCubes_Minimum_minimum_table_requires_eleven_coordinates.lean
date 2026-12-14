-- Prove2me | solution 1 for FourCubes.Minimum.minimum_table_requires_eleven_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:05:01.565072+00:00
-- url     : https://prove2.me/submissions/967d8b23-efa7-43d3-a6a3-0fb681410df7

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_00.hex_d1.Thm_FourCubes_Minimum_minimum_eleven_classes_independent

set_option autoImplicit false


section

namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]

/-- Taking the linear part at the origin sends any polynomial in the inverse
coordinates into the span of their linear parts. -/
private theorem linear_part_of_polynomial_mem_span {m : ℕ}
    (atOrigin : A →ₐ[K] K) (linearPart : A →ₗ[K] V)
    (hconstant : ∀ c : K, linearPart (algebraMap K A c) = 0)
    (hmul : ∀ a b, linearPart (a * b) =
      atOrigin a • linearPart b + atOrigin b • linearPart a)
    (g : Fin m → A) (F : MvPolynomial (Fin m) K) :
    linearPart (MvPolynomial.aeval g F) ∈ Submodule.span K (Set.range (linearPart ∘ g)) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [hconstant]
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hP hQ
  | mul_X P i ih =>
    rw [map_mul, MvPolynomial.aeval_X, hmul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ _ ih)

/-- The final cotangent-space contradiction in the paper: independent linear
parts of the table functions bound the number of polynomial inverse coordinates. -/
private theorem inverse_coordinate_bound {n m : ℕ}
    (atOrigin : A →ₐ[K] K) (linearPart : A →ₗ[K] V)
    (hconstant : ∀ c : K, linearPart (algebraMap K A c) = 0)
    (hmul : ∀ a b, linearPart (a * b) =
      atOrigin a • linearPart b + atOrigin b • linearPart a)
    (table : Fin n → A) (g : Fin m → A)
    (hind : LinearIndependent K (linearPart ∘ table))
    (hfactor : ∀ j, ∃ F : MvPolynomial (Fin m) K, table j = MvPolynomial.aeval g F) :
    n ≤ m := by
  let W := Submodule.span K (Set.range (linearPart ∘ g))
  have hmem (j : Fin n) : linearPart (table j) ∈ W := by
    obtain ⟨F, hF⟩ := hfactor j
    rw [hF]
    exact linear_part_of_polynomial_mem_span atOrigin linearPart hconstant hmul g F
  let lifted (j : Fin n) : W := ⟨linearPart (table j), hmem j⟩
  have hlift : LinearIndependent K lifted :=
    LinearIndependent.of_comp W.subtype hind
  haveI : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  simpa using hlift.fintype_card_le_finrank.trans (finrank_range_le_card (linearPart ∘ g))















end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]



private theorem originLinearPart_eq (origin : A →ₐ[K] K) (a : A) :
    originLinearPart origin a =
      ((RingHom.ker origin.toRingHom) ^ 2).mkQ (a - algebraMap K A (origin a)) := rfl

private theorem originLinearPart_C (origin : A →ₐ[K] K) (c : K) :
    originLinearPart origin (algebraMap K A c) = 0 := by
  rw [originLinearPart_eq, origin.commutes]
  change ((RingHom.ker origin.toRingHom) ^ 2).mkQ
    (algebraMap K A c - algebraMap K A c) = 0
  rw [sub_self, map_zero]

private theorem originLinearPart_mul (origin : A →ₐ[K] K) (a b : A) :
    originLinearPart origin (a*b) =
      origin a • originLinearPart origin b + origin b • originLinearPart origin a := by
  let I := RingHom.ker origin.toRingHom
  let q := (I ^ 2).mkQ.restrictScalars K
  change q _ = _
  simp only [originLinearPart_eq]
  change q (a*b - algebraMap K A (origin (a*b))) =
    origin a • q (b - algebraMap K A (origin b)) +
    origin b • q (a - algebraMap K A (origin a))
  rw [← map_smul, ← map_smul, ← map_add]
  apply sub_eq_zero.mp
  rw [← map_sub]
  have ha : a - algebraMap K A (origin a) ∈ I := by
    change origin (a - algebraMap K A (origin a)) = 0
    rw [map_sub, origin.commutes]
    exact sub_self _
  have hb : b - algebraMap K A (origin b) ∈ I := by
    change origin (b - algebraMap K A (origin b)) = 0
    rw [map_sub, origin.commutes]
    exact sub_self _
  have hprod : (a - algebraMap K A (origin a)) * (b - algebraMap K A (origin b)) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  convert hprod using 1
  simp only [Algebra.smul_def, map_mul]
  ring

end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






















private theorem minimumLinePolynomial_homogeneous {K : Type*} [Field K] (ω : K) (i j : Fin 6) :
    (minimumLinePolynomial ω i j).IsWeightedHomogeneous minimumVariableWeight
      (minimumJoiningDegree i j) := by
  let slots := (Finset.univ.erase i).erase j
  have hprod (s : Finset (Fin 6)) :
      (∏ k ∈ s, (X (.inl k) : MvPolynomial TestVariable K)).IsWeightedHomogeneous
        minimumVariableWeight (∑ k ∈ s, minimumVariableWeight (.inl k)) :=
    IsWeightedHomogeneous.prod s _ _ fun k _ =>
      isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl k)
  have hgrade : ∀ i j : Fin 6, ∀ k : Fin 3,
      (∑ l ∈ (Finset.univ.erase i).erase j, minimumVariableWeight (.inl l)) +
        minimumVariableWeight (.inr (.inr k)) = minimumJoiningDegree i j := by decide
  have hgradeY (l : Fin 6) (hl : l ∈ slots) :
      (∑ m ∈ slots.erase l, minimumVariableWeight (.inl m)) +
        minimumVariableWeight (.inr (.inl l)) = minimumJoiningDegree i j := by
    have he : minimumVariableWeight (.inr (.inl l)) =
        minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by
      have h : ∀ l : Fin 6, minimumVariableWeight (.inr (.inl l)) =
          minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by decide
      exact h l
    rw [he, ← add_assoc, Finset.sum_erase_add _ _ hl]
    exact hgrade i j 0
  unfold minimumLinePolynomial
  refine IsWeightedHomogeneous.add ?_ ?_
  · let zDegree := minimumVariableWeight (.inr (.inr 0))
    rw [← hgrade i j 0]
    refine (hprod slots).mul (IsWeightedHomogeneous.sum _ _ zDegree ?_)
    intro k _
    exact (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inr k))).C_mul _
  · apply IsWeightedHomogeneous.sum
    intro l hl
    rw [← hgradeY l hl]
    exact (hprod (slots.erase l)).mul
      ((isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inl l))).C_mul _)






private theorem minimum_cotangent_table_homogeneous (hinj : Function.Injective includePoly)
    (l : Fin 6 ⊕ Fin 5) :
    ((minimumCotangentTable ω includePoly hinj l : R₀) : MvPolynomial TestVariable K)
      |>.IsWeightedHomogeneous minimumVariableWeight (minimumCotangentDegree l) := by
  cases l with
  | inl i => exact isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)
  | inr l => exact minimumLinePolynomial_homogeneous ω _ _



private theorem minimum_cotangent_table_mem_origin (hinj : Function.Injective includePoly)
    (l : Fin 6 ⊕ Fin 5) :
    minimumCotangentTable ω includePoly hinj l ∈ minimumOriginIdeal ω includePoly := by
  have hd : ∀ l, (0 : Fin 7 → ℕ) ≠ minimumCotangentDegree l := by decide
  change constantCoeff _ = 0
  rw [constantCoeff_eq]
  apply (minimum_cotangent_table_homogeneous ω includePoly hinj l).coeff_eq_zero
  simpa using hd l


/-- The concrete parameter count of Section 3. Any polynomial factorization
of the eleven table coordinates through intersection elements uses at least
eleven such elements. -/
theorem _root_.solution (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {n : ℕ} (inverse : Fin n → R₀)
    (hfactor : ∀ l, ∃ P : MvPolynomial (Fin n) K,
      minimumCotangentTable ω includePoly hinj l = MvPolynomial.aeval inverse P) : 11 ≤ n := by
  let origin : R₀ →ₐ[K] K := (MvPolynomial.aeval (fun _ : TestVariable => (0 : K))).comp
    (Subalgebra.val R₀)
  have horigin (a : R₀) : origin a = constantCoeff (a : MvPolynomial TestVariable K) := by
    exact aeval_zero _
  have hker : RingHom.ker origin.toRingHom = minimumOriginIdeal ω includePoly := by
    ext a
    change origin a = 0 ↔ constantCoeff (a : MvPolynomial TestVariable K) = 0
    rw [horigin]
  let labels := (finSumFinEquiv : Fin 6 ⊕ Fin 5 ≃ Fin 11).symm
  let table := minimumCotangentTable ω includePoly hinj
  have hclasses : LinearIndependent K (fun l => originLinearPart origin (table l)) := by
    have heq : (fun l => originLinearPart origin (table l)) =
        fun l => ((RingHom.ker origin.toRingHom) ^ 2).mkQ (table l) := by
      funext l
      rw [originLinearPart_eq, horigin]
      have hz := minimum_cotangent_table_mem_origin ω includePoly hinj l
      change constantCoeff (table l : MvPolynomial TestVariable K) = 0 at hz
      simp only [hz, map_zero, sub_zero]
    rw [heq]
    have transfer (I : Ideal R₀) (hI : I = minimumOriginIdeal ω includePoly) :
        LinearIndependent K (fun l => (I ^ 2).mkQ (table l)) := by
      subst I
      exact minimum_eleven_classes_independent ω includePoly hω hbasis hinj
    exact transfer _ hker
  exact inverse_coordinate_bound origin (originLinearPart origin) (originLinearPart_C origin)
    (originLinearPart_mul origin) (table ∘ labels) inverse
    (hclasses.comp labels labels.injective) (fun l => hfactor (labels l))

end Intersection
end FourCubes.Minimum

end
