-- Prove2me | solution 1 for KStar.Ram.mk_trace_eq_trace_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:22.106859+00:00
-- url     : https://prove2.me/submissions/1b2ef57d-6c87-4eeb-9166-113387fa4d7c

import Mathlib
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
section Helpers
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
private theorem locDiffY_trace_mk {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] (I : Ideal A) (x : B) :
    Algebra.trace (A ⧸ I) (B ⧸ I.map (algebraMap A B)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk I (Algebra.trace A B x) := by
  rw [← Algebra.trace_eq_of_algEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I),
    ← Ideal.Quotient.algebraMap_eq I, Algebra.trace_apply A x, ← LinearMap.trace_baseChange,
    Algebra.trace_apply]
  congr 1
  have : (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I) (Ideal.Quotient.mk _ x) =
      1 ⊗ₜ x := rfl
  rw [this]
  ext y
  simp
private theorem locDiffY_isLocalRing {A : Type*} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] {p : A} (hp : Prime p) (n : ℕ)
    [Nontrivial (A ⧸ Ideal.span {p ^ n})] : IsLocalRing (A ⧸ Ideal.span {p ^ n}) := by
  have key : ∀ a : A, ¬ p ∣ a → IsUnit (Ideal.Quotient.mk (Ideal.span {p ^ n}) a) := by
    intro a ha
    obtain ⟨u, v, huv⟩ := (hp.irreducible.coprime_iff_not_dvd.mpr ha).pow_left (m := n)
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ v) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {p ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact ⟨-u, by rw [← huv]; ring⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases h : p ∣ a
  · right
    have := key (1 - a) fun h' => hp.not_dvd_one (by simpa using dvd_add h' h)
    simpa using this
  · exact Or.inl (key a h)
private theorem locDiffY_trace_prod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] (I : Ideal A) [IsLocalRing (A ⧸ I)] {Q₁ Q₂ : Ideal B}
    (hc : IsCoprime Q₁ Q₂) (hP : Q₁ * Q₂ = I.map (algebraMap A B))
    [Algebra (A ⧸ I) (B ⧸ Q₁)] [IsScalarTower A (A ⧸ I) (B ⧸ Q₁)] {x : B} (hx : x ∈ Q₂) :
    Ideal.Quotient.mk I (Algebra.trace A B x) =
      Algebra.trace (A ⧸ I) (B ⧸ Q₁) (Ideal.Quotient.mk Q₁ x) := by
  let : Algebra (A ⧸ I) (B ⧸ Q₂) := Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hP]
      exact Ideal.mul_le_right)
  have : IsScalarTower A (A ⧸ I) (B ⧸ Q₂) := .of_algebraMap_eq' rfl
  have : Module.Finite (A ⧸ I) (B ⧸ Q₂) := .of_restrictScalars_finite A _ _
  have : Module.Finite (A ⧸ I) (B ⧸ Q₁) := .of_restrictScalars_finite A _ _
  let e : (B ⧸ I.map (algebraMap A B)) ≃ₐ[A ⧸ I] ((B ⧸ Q₁) × B ⧸ Q₂) :=
    { __ := (Ideal.quotEquivOfEq hP.symm).trans (Ideal.quotientMulEquivQuotientProd Q₁ Q₂ hc),
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine Prod.ext ?_ rfl
        exact IsScalarTower.algebraMap_apply A (A ⧸ I) (B ⧸ Q₁) a }
  have : Module.Free (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm.toLinearEquiv
  have : Module.Free (A ⧸ I) ((B ⧸ Q₁) × B ⧸ Q₂) := .of_equiv e.toLinearEquiv
  have : Module.Projective (A ⧸ I) (B ⧸ Q₁) :=
    .of_split (LinearMap.inl _ _ (B ⧸ Q₂)) (LinearMap.fst _ _ _) (LinearMap.fst_comp_inl _ _ _)
  have : Module.Projective (A ⧸ I) (B ⧸ Q₂) :=
    .of_split (LinearMap.inr _ (B ⧸ Q₁) _) (LinearMap.snd _ _ _) (LinearMap.snd_comp_inr _ _ _)
  have : Module.Free (A ⧸ I) (B ⧸ Q₁) := Module.free_of_flat_of_isLocalRing
  have : Module.Free (A ⧸ I) (B ⧸ Q₂) := Module.free_of_flat_of_isLocalRing
  have h2 : (e (Ideal.Quotient.mk _ x)).2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [← locDiffY_trace_mk, ← Algebra.trace_eq_of_algEquiv e, Algebra.trace_prod_apply, h2,
    map_zero, add_zero]
  rfl
end Helpers
section
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
end
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
omit [CharZero A]
namespace KStar.Ram
theorem _root_.solution {p : A} (hp : Prime p) (n : ℕ) {Q₁ Q₂ : Ideal B}
    (hc : IsCoprime Q₁ Q₂) (h : Q₁ * Q₂ = Ideal.span {algebraMap A B (p ^ n)})
    [Algebra (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁)]
    [IsScalarTower A (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁)] {x : B} (hx : x ∈ Q₂) :
    Ideal.Quotient.mk (Ideal.span {p ^ n}) (Algebra.trace A B x) =
      Algebra.trace (A ⧸ Ideal.span {p ^ n}) (B ⧸ Q₁) (Ideal.Quotient.mk Q₁ x) := by
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  rcases subsingleton_or_nontrivial (A ⧸ Ideal.span {p ^ n}) with hs | hs
  · exact Subsingleton.elim _ _
  have := locDiffY_isLocalRing hp n
  exact locDiffY_trace_prod _ hc (by rw [h, Ideal.map_span, Set.image_singleton]) hx
end KStar.Ram
