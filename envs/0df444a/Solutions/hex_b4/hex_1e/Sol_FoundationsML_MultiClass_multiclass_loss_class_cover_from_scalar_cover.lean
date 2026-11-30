-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_loss_class_cover_from_scalar_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:34.61097+00:00
-- url     : https://prove2.me/submissions/72cb85d0-66a5-4f56-93ef-d627ce2f7731

import Mathlib

open Finset

theorem solution {K n : ℕ} {X : Type*} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (A γ ε : ℝ)
    (hLip : ∀ f f' : Fin K → ℝ, (∀ c, |f c| ≤ A) → (∀ c, |f' c| ≤ A) →
      ∀ δ : ℝ, (∀ k, |f k - f' k| ≤ δ) → ∀ c, |Ψ c f - Ψ c f'| ≤ γ * δ)
    (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, |h x| ≤ A)
    (xs : Fin n → X) (ys : Fin n → Fin K) (D : Finset (X → ℝ)) (hD : ↑D ⊆ H)
    (hcov : ∀ h ∈ H, ∃ d ∈ D, ∀ i, |h (xs i) - d (xs i)| ≤ ε) :
    ∃ L : Finset (Fin n → ℝ), L.card ≤ D.card ^ K ∧
      ∀ f : Fin K → X → ℝ, (∀ c, f c ∈ H) →
        ∃ l ∈ L, ∀ i, |Ψ (ys i) (fun c => f c (xs i)) - l i| ≤ γ * ε := by
  classical
  set P := Fintype.piFinset fun _ : Fin K => D
  refine ⟨P.image (fun g : Fin K → X → ℝ => fun i => Ψ (ys i) (fun c => g c (xs i))), ?_, ?_⟩
  · calc (P.image _).card ≤ P.card := card_image_le
      _ = D.card ^ K := by simp [P, Fintype.card_piFinset]
  · intro f hf
    choose d hdD hd using fun c => hcov (f c) (hf c)
    refine ⟨fun i => Ψ (ys i) (fun c => d c (xs i)), mem_image.2 ⟨d, ?_, rfl⟩, fun i => ?_⟩
    · exact Fintype.mem_piFinset.2 fun c => hdD c
    · exact hLip _ _ (fun c => hH _ (hf c) _) (fun c => hH _ (hD (hdD c)) _) ε
        (fun k => hd k i) (ys i)
