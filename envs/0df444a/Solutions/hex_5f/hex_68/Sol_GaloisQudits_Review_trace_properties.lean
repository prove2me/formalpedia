-- Prove2me | solution 1 for GaloisQudits.Review.trace_properties
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T03:53:07.618528+00:00
-- url     : https://prove2.me/submissions/1ce8f883-0ab8-4ae8-bd53-2f90fac8913a

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

open GaloisQudits.Review

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ η : F, algebraMap (ZMod 2) F (tr F η) = traceSum F η) ∧
    (∀ η₁ η₂ : F, traceSum F (η₁ + η₂) = traceSum F η₁ + traceSum F η₂) ∧
    (∀ (c : ZMod 2) (η : F), traceSum F (c • η) = c • traceSum F η) ∧
    (∀ η : F, tr F (η ^ 2) = tr F η) ∧
    Nat.card (F →ₗ[ZMod 2] ZMod 2) = Fintype.card F ∧
    (∀ f : F →ₗ[ZMod 2] ZMod 2, ∃! γ : F, ∀ η : F, f η = tr F (γ * η)) ∧
    (∀ fstar : F →ₗ[ZMod 2] ZMod 2, fstar ≠ 0 →
      ∀ g : F →ₗ[ZMod 2] ZMod 2, ∃ γ : F, ∀ η : F, g η = fstar (γ * η)) := by
  -- Eq. (9): the field trace equals the Frobenius orbit sum.
  have h1 : ∀ η : F, algebraMap (ZMod 2) F (tr F η) = traceSum F η := by
    intro η
    have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F η
    rw [Nat.card_zmod] at h
    exact h
  have hinj : Function.Injective (algebraMap (ZMod 2) F) :=
    (algebraMap (ZMod 2) F).injective
  -- The trace form is nondegenerate, giving `F ≃ Dual`.
  let e : F ≃ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
    (Algebra.traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F)
  have he : ∀ γ η : F, e γ η = tr F (γ * η) := by
    intro γ η
    simp only [e, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]
    rfl
  have h6 : ∀ f : F →ₗ[ZMod 2] ZMod 2, ∃! γ : F, ∀ η : F, f η = tr F (γ * η) := by
    intro f
    refine ⟨e.symm f, ?_, ?_⟩
    · intro η
      rw [← he, LinearEquiv.apply_symm_apply]
    · intro γ hγ
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      ext η
      rw [he, hγ η]
  refine ⟨h1, ?_, ?_, ?_, ?_, h6, ?_⟩
  · intro η₁ η₂
    rw [← h1, ← h1, ← h1, map_add, map_add]
  · intro c η
    rw [← h1, ← h1, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
  · intro η
    apply hinj
    rw [h1, h1]
    unfold traceSum
    set s := Module.finrank (ZMod 2) F
    have hcard : Fintype.card F = 2 ^ s := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have hs : η ^ (2 ^ s) = η := by rw [← hcard]; exact FiniteField.pow_card η
    have hshift : ∀ i : ℕ, (η ^ 2) ^ (2 ^ i) = η ^ (2 ^ (i + 1)) := by
      intro i
      rw [← pow_mul, pow_succ, mul_comm]
    simp_rw [hshift]
    have a := Finset.sum_range_succ (fun i => η ^ (2 ^ i)) s
    have b := Finset.sum_range_succ' (fun i => η ^ (2 ^ i)) s
    simp only [pow_zero, pow_one] at a b
    rw [hs] at a
    exact (add_right_cancel (a.symm.trans b)).symm
  · rw [Nat.card_congr e.toEquiv.symm, Fintype.card_eq_nat_card]
  · intro fstar hf g
    obtain ⟨a, ha, -⟩ := h6 fstar
    obtain ⟨b, hb, -⟩ := h6 g
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hf
      ext η
      simp [ha η, LinearMap.map_zero]
    refine ⟨b / a, fun η => ?_⟩
    rw [hb η, ha, ← mul_assoc, mul_div_cancel₀ b ha0]

