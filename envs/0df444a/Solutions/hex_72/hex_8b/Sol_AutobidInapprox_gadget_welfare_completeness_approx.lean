-- Prove2me | solution 1 for AutobidInapprox.gadget_welfare_completeness_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:03:30.349701+00:00
-- url     : https://prove2.me/submissions/7b9a4f7f-b5f2-4b8c-8c66-2f7614c5c3db

import Mathlib
import Theorems.hex_de.hex_cc.Thm_AutobidInapprox_completeness_approx
import Theorems.hex_18.hex_61.Thm_AutobidInapprox_edge_item_welfare_sum_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (f₁ : Fin L.a → Fin L.s) (f₂ : Fin L.b → Fin L.s) (hsat : L.numSat f₁ f₂ = L.m)
    (I : Instance N S) (ε β : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hf₁ : ∀ u, (1 - β) * I.M ≤ m (ℓ₁ u (f₁ u)))
    (hf₂ : ∀ v, (1 - β) * I.M ≤ m (ℓ₂ v (f₂ v)))
    (hAND : ∀ e σ, (1 - β) * I.M ≤ m (ℓ₁ (L.edge e).1 σ) →
      (1 - β) * I.M ≤ m (ℓ₂ (L.edge e).2 (L.proj e σ)) → (1 - β) * I.M ≤ m (c e σ)) :
    (1 + ε) * L.m + (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) * L.m ≤
      ∑ e, (∑ i, x i (edgeItem e) * I.val i (edgeItem e) +
        ∑ i, x i (incItem e) * I.val i (incItem e)) := by
  obtain ⟨-, hw⟩ := completeness_approx L f₁ f₂ hsat I ε β edgeB incB c edgeItem incItem hG ℓ₁ ℓ₂
    hε hβ0 hβ hM hM2 m x h hf₁ hf₂ hAND
  have he := edge_item_welfare_sum_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h
  rw [Fintype.card_fin] at he
  rw [Finset.sum_add_distrib, he]
  linarith
