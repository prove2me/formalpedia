-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_21_binary_product_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:35:02.3551+00:00
-- url     : https://prove2.me/submissions/0b35bfdf-9010-48df-9b34-61e682d10a45

import Mathlib

set_option autoImplicit false

theorem solution {n d : ℕ} (L R : Fin d → Fin n) (hinj : Function.Injective (Sum.elim L R))
    (B : Fin d → Bool → Bool → ℂ) (K : Bool → Bool → ℂ) :
    (∀ k₁ k₂ : Fin d, k₁ ≠ k₂ → ∀ x : Fin n → Bool,
      (∑ α : Bool, ∑ β : Bool, K α β *
        ∏ k, B k (Function.update (Function.update x (R k₁) α) (R k₂) β (L k))
          (Function.update (Function.update x (R k₁) α) (R k₂) β (R k))) =
      (∑ α : Bool, ∑ β : Bool, B k₁ (x (L k₁)) α * K α β * B k₂ (x (L k₂)) β) *
        ∏ k ∈ (Finset.univ.erase k₁).erase k₂, B k (x (L k)) (x (R k))) ∧
    (∀ k₁ : Fin d, ∀ x : Fin n → Bool,
      (∑ α : Bool, ∑ β : Bool, K α β *
        ∏ k, B k (Function.update (Function.update x (L k₁) α) (R k₁) β (L k))
          (Function.update (Function.update x (L k₁) α) (R k₁) β (R k))) =
      (∑ α : Bool, ∑ β : Bool, K α β * B k₁ α β) *
        ∏ k ∈ Finset.univ.erase k₁, B k (x (L k)) (x (R k))) := by
  have hLL : ∀ k k', L k = L k' → k = k' := fun k k' h =>
    Sum.inl.inj (hinj (by simpa using h))
  have hRR : ∀ k k', R k = R k' → k = k' := fun k k' h =>
    Sum.inr.inj (hinj (by simpa using h))
  have hLR : ∀ k k', L k ≠ R k' := fun k k' h => by
    have := hinj (a₁ := Sum.inl k) (a₂ := Sum.inr k') (by simpa using h)
    cases this
  refine ⟨?_, ?_⟩
  · intro k₁ k₂ hk x
    have hk₂ : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
    have hR12 : R k₁ ≠ R k₂ := fun h => hk (hRR _ _ h)
    -- values of the overwritten string
    have vL : ∀ k (α β : Bool), Function.update (Function.update x (R k₁) α) (R k₂) β (L k) = x (L k) := by
      intro k α β
      rw [Function.update_of_ne (hLR k k₂), Function.update_of_ne (hLR k k₁)]
    have vR : ∀ k (α β : Bool), k ≠ k₁ → k ≠ k₂ →
        Function.update (Function.update x (R k₁) α) (R k₂) β (R k) = x (R k) := by
      intro k α β h1 h2
      rw [Function.update_of_ne (fun h => h2 (hRR _ _ h)), Function.update_of_ne (fun h => h1 (hRR _ _ h))]
    have vR1 : ∀ α β : Bool, Function.update (Function.update x (R k₁) α) (R k₂) β (R k₁) = α := by
      intro α β; rw [Function.update_of_ne hR12, Function.update_self]
    have vR2 : ∀ α β : Bool, Function.update (Function.update x (R k₁) α) (R k₂) β (R k₂) = β := by
      intro α β; rw [Function.update_self]
    have hprod : ∀ α β : Bool,
        (∏ k, B k (Function.update (Function.update x (R k₁) α) (R k₂) β (L k))
          (Function.update (Function.update x (R k₁) α) (R k₂) β (R k))) =
        B k₁ (x (L k₁)) α * (B k₂ (x (L k₂)) β *
          ∏ k ∈ (Finset.univ.erase k₁).erase k₂, B k (x (L k)) (x (R k))) := by
      intro α β
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁), ← Finset.mul_prod_erase _ _ hk₂,
        vL, vR1, vL, vR2]
      congr 2
      refine Finset.prod_congr rfl (fun k hk' => ?_)
      have h2 : k ≠ k₂ := (Finset.mem_erase.mp hk').1
      have h1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1
      rw [vL, vR k α β h1 h2]
    simp only [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    ring
  · intro k₁ x
    have hLR1 : L k₁ ≠ R k₁ := hLR k₁ k₁
    have vL : ∀ k (α β : Bool), k ≠ k₁ →
        Function.update (Function.update x (L k₁) α) (R k₁) β (L k) = x (L k) := by
      intro k α β h1
      rw [Function.update_of_ne (hLR k k₁), Function.update_of_ne (fun h => h1 (hLL _ _ h))]
    have vR : ∀ k (α β : Bool), k ≠ k₁ →
        Function.update (Function.update x (L k₁) α) (R k₁) β (R k) = x (R k) := by
      intro k α β h1
      rw [Function.update_of_ne (fun h => h1 (hRR _ _ h)), Function.update_of_ne (fun h => hLR k₁ k h.symm)]
    have vL1 : ∀ α β : Bool, Function.update (Function.update x (L k₁) α) (R k₁) β (L k₁) = α := by
      intro α β; rw [Function.update_of_ne hLR1, Function.update_self]
    have vR1 : ∀ α β : Bool, Function.update (Function.update x (L k₁) α) (R k₁) β (R k₁) = β := by
      intro α β; rw [Function.update_self]
    have hprod : ∀ α β : Bool,
        (∏ k, B k (Function.update (Function.update x (L k₁) α) (R k₁) β (L k))
          (Function.update (Function.update x (L k₁) α) (R k₁) β (R k))) =
        B k₁ α β * ∏ k ∈ Finset.univ.erase k₁, B k (x (L k)) (x (R k)) := by
      intro α β
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁), vL1, vR1]
      congr 1
      refine Finset.prod_congr rfl (fun k hk' => ?_)
      have h1 : k ≠ k₁ := (Finset.mem_erase.mp hk').1
      rw [vL k α β h1, vR k α β h1]
    simp only [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    ring
