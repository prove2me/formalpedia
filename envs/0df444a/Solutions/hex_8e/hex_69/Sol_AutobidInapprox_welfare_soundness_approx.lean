-- Prove2me | solution 1 for AutobidInapprox.welfare_soundness_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:32.041155+00:00
-- url     : https://prove2.me/submissions/8b2212ef-ec19-4d9c-8d3a-95299fe03e5b

import Mathlib
import Theorems.hex_1d.hex_6b.Thm_AutobidInapprox_partial_labeling_sound
import Theorems.hex_86.hex_0f.Thm_AutobidInapprox_incumbent_welfare_sum_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ≤
      δLC * L.m + L.m * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
        (1 + ε) / I.M) := by
  obtain ⟨-, hup⟩ := incumbent_welfare_sum_approx I ε β δ edgeB incB c edgeItem incItem hG hε hβ0
    hβ hM hM2 hδ hMδ m x h
  set z₁ : Fin L.a → Fin L.s → Prop := fun u σ => (1 - β) * I.M ≤ m (ℓ₁ u σ)
  set z₂ : Fin L.b → Fin L.s → Prop := fun v σ => (1 - β) * I.M ≤ m (ℓ₂ v σ)
  have h₁ : ∀ u σ σ', z₁ u σ → z₁ u σ' → σ = σ' := by
    intro u σ σ' hσ hσ'
    by_contra hne
    have := hu₁ u σ σ' hne hσ
    simp only [z₁] at hσ'
    linarith
  have h₂ : ∀ v σ σ', z₂ v σ → z₂ v σ' → σ = σ' := by
    intro v σ σ' hσ hσ'
    by_contra hne
    have := hu₂ v σ σ' hne hσ
    simp only [z₂] at hσ'
    linarith
  have hsound := partial_labeling_sound L δLC hδLC hL z₁ z₂ h₁ h₂
  have hsub : Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ)) ⊆
      Finset.univ.filter
        (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ)) := by
    intro e he
    obtain ⟨σ, hσ⟩ := (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, ?_, ?_⟩
    · rcases hd₁ (L.edge e).1 σ with k | k
      · exact absurd (hAND e σ (Or.inl k)) (not_le.2 hσ)
      · exact k
    · rcases hd₂ (L.edge e).2 (L.proj e σ) with k | k
      · exact absurd (hAND e σ (Or.inr k)) (not_le.2 hσ)
      · exact k
  have hcard := Finset.card_le_card hsub
  have hcard' : ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) ≤
      δLC * L.m := le_trans (by exact_mod_cast hcard) hsound
  rw [Fintype.card_fin] at hup
  refine hup.trans (add_le_add_left ?_ _)
  refine le_trans (le_of_eq ?_) hcard'
  congr 2
  ext e
  simp
