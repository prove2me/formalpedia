-- Prove2me | solution 1 for Algebra.exists_primitive_of_etale_aeval
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:02.61517+00:00
-- url     : https://prove2.me/submissions/2db91838-5679-45a6-b919-46c4e87b400c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.exists_primitive_of_etale_aeval`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

/-- Fraction fields of étale coordinate algebras are finite separable and monogenic -/
theorem _root_.solution
    {A B K L : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A L] [IsScalarTower A B L] [Algebra K L] [IsScalarTower A K L]
    {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.aeval (R := A) t).toRingHom.Etale) :
    AlgebraicIndependent K (fun i => algebraMap B L (t i)) ∧
      ∃ α : L, (∃ Q : Polynomial (MvPolynomial (Fin d) K), Q ≠ 0 ∧
        Q.eval₂ (MvPolynomial.aeval (fun i => algebraMap B L (t i))).toRingHom α = 0) ∧
        IntermediateField.adjoin K (insert α (Set.range fun i => algebraMap B L (t i))) = ⊤ := by
  classical
  let tL : Fin d → L := fun i => algebraMap B L (t i)
  let ψ : MvPolynomial (Fin d) A →+* B := (MvPolynomial.aeval t).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) A) B := ψ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) A) B := ht
  let _ : Algebra (MvPolynomial (Fin d) A) L := ((algebraMap B L).comp ψ).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin d) A) B L := IsScalarTower.of_algebraMap_eq fun _ => rfl

  have hRB : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra h0
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
      (mem_nonZeroDivisors_of_ne_zero h0)
    have : r • (1 : B) = r • (0 : B) := by
      rw [smul_zero, Algebra.smul_def, mul_one]
      exact hr
    exact one_ne_zero (hreg this)
  have hRL : Function.Injective (algebraMap (MvPolynomial (Fin d) A) L) :=
    (IsFractionRing.injective B L).comp hRB
  have hev : ((MvPolynomial.aeval tL : MvPolynomial (Fin d) A →ₐ[A] L) : MvPolynomial (Fin d) A →+* L) =
      algebraMap (MvPolynomial (Fin d) A) L := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      show algebraMap A L a = algebraMap B L (ψ (MvPolynomial.C a))
      simp [ψ, ← IsScalarTower.algebraMap_apply]
    · intro i
      simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
      show tL i = algebraMap B L (ψ (MvPolynomial.X i))
      simp [ψ, tL]
  have hindA : AlgebraicIndependent A tL := by
    show Function.Injective (MvPolynomial.aeval tL : MvPolynomial (Fin d) A →ₐ[A] L)
    have h := hRL
    rw [← hev] at h
    exact h
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have hindK : AlgebraicIndependent K tL := hindA.extendScalars K
  refine ⟨hindK, ?_⟩

  have : FaithfulSMul (MvPolynomial (Fin d) A) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hRL
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) A)) L := FractionRing.liftAlgebra _ L
  have : IsScalarTower (MvPolynomial (Fin d) A) (FractionRing (MvPolynomial (Fin d) A)) L :=
    FractionRing.isScalarTower_liftAlgebra _ L
  have : Algebra.FormallyUnramified B L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyUnramified (MvPolynomial (Fin d) A) L :=
    Algebra.FormallyUnramified.comp (MvPolynomial (Fin d) A) B L
  have : Algebra.FormallyUnramified (FractionRing (MvPolynomial (Fin d) A)) L :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin d) A) _ L
  have : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors B)
  have : Algebra.EssFiniteType (MvPolynomial (Fin d) A) L :=
    Algebra.EssFiniteType.comp (MvPolynomial (Fin d) A) B L
  have : Algebra.EssFiniteType (FractionRing (MvPolynomial (Fin d) A)) L :=
    Algebra.EssFiniteType.of_comp (MvPolynomial (Fin d) A) _ L
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) A)) L :=
    Algebra.FormallyUnramified.isSeparable _ L
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) A)) L :=
    Algebra.FormallyUnramified.finite_of_free _ L
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing (MvPolynomial (Fin d) A)) L
  refine ⟨α, ?_, ?_⟩
  ·
    have halg : IsAlgebraic (FractionRing (MvPolynomial (Fin d) A)) α := Algebra.IsAlgebraic.isAlgebraic α
    obtain ⟨Q₀, hQ₀, hQ₀α⟩ :=
      (IsFractionRing.isAlgebraic_iff (MvPolynomial (Fin d) A) (FractionRing (MvPolynomial (Fin d) A)) L).mpr
        halg
    refine ⟨Q₀.map (MvPolynomial.map (algebraMap A K)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (MvPolynomial.map_injective _
        (IsFractionRing.injective A K))).mpr hQ₀
    · rw [Polynomial.eval₂_map]
      have hc : (MvPolynomial.aeval (R := K) fun i => algebraMap B L (t i)).toRingHom.comp
          (MvPolynomial.map (algebraMap A K)) = algebraMap (MvPolynomial (Fin d) A) L := by
        rw [← hev]
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [← IsScalarTower.algebraMap_apply]
        · intro i
          simp [tL]
      rw [hc]
      exact hQ₀α
  ·
    refine top_le_iff.mp ?_
    intro x _
    set M := IntermediateField.adjoin K (insert α (Set.range tL))
    have hpoly : ∀ p : MvPolynomial (Fin d) A, algebraMap (MvPolynomial (Fin d) A) L p ∈ M := by
      intro p
      rw [← hev]
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply A K L]
        exact M.algebraMap_mem _
      | add p q hp hq =>
        rw [map_add]
        exact M.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine M.mul_mem hp ?_
        simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
        exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hF : ∀ y : FractionRing (MvPolynomial (Fin d) A),
        algebraMap (FractionRing (MvPolynomial (Fin d) A)) L y ∈ M := by
      intro y
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) A) y
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact M.div_mem (hpoly a) (hpoly b)
    have hx : x ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin d) A)) {α} := by
      rw [hα]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin_induction _ (p := fun z _ => z ∈ M) ?_ hF ?_ ?_ ?_ hx
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
    · intro y z _ _ hy hz
      exact M.add_mem hy hz
    · intro y _ hy
      exact M.inv_mem hy
    · intro y z _ _ hy hz
      exact M.mul_mem hy hz

end
