-- Prove2me | solution 1 for AutobidInapprox.revenue_soundness_param_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:46.903726+00:00
-- url     : https://prove2.me/submissions/8ca00141-5313-49b1-beb7-8ea9462fed49

import Mathlib
import Theorems.hex_51.hex_39.Thm_AutobidInapprox_revenue_soundness_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M) (hMδ : 1 + δ ≤ δLC * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ≤
      2 * δLC * L.m := by
  have hr := revenue_soundness_approx L δLC hδLC hL I ε ε' β δ edgeB incB c edgeItem incItem hG ℓ₁ ℓ₂
    hε hδ hβ m x h hgap hd₁ hd₂ hu₁ hu₂ hAND
  have hMpos : 0 < I.M := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hq : (1 + δ) / I.M ≤ δLC := by rw [div_le_iff₀ hMpos]; linarith
  have hm : (0 : ℝ) ≤ L.m := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hq hm]
