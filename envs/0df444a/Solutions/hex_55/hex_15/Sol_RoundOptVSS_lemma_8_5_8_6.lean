-- Prove2me | solution 1 for RoundOptVSS.lemma_8_5_8_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:16:19.683629+00:00
-- url     : https://prove2.me/submissions/28840736-1df1-40a9-94a9-4d33295675fa

import Mathlib
import Definitions.hex_8a.hex_de.Def_RoundOptVSS_Recovery
import Theorems.hex_c0.hex_c4.Thm_RoundOptVSS_lemma_8_4

section
namespace RoundOptVSS

theorem chk_lemma_8_5_8_6 {𝔼 : Type} [Field 𝔼] {n m h : ℕ} {Op : Type}
    (C : Finset (Fin n)) (dealer : Fin n) (lam : 𝔼) (Cdep : Fin n → Option (Fin m → 𝔼))
    (ρ : Fin n → Fin m → 𝔼)
    (Dm : Fin n → Fin n → (Fin n → Op) → KeyAssign 𝔼 n m → Option (Fin m → 𝔼))
    (Srch : Fin n → Fin n → (Fin n → Op) → Finset (Fin n) → KeyAssign 𝔼 n m → SearchMode →
      Option (KeyAssign 𝔼 n m))
    (τ : Fin n → Fin n → Op)
    (D0 : Fin n → (Fin n → Op) → KeyAssign 𝔼 n m → Option (Fin h → 𝔼)) (τ0 : Fin n → Op)
    (ρ0 x : Fin h → 𝔼)
    (hS : ∀ i a τa Z c b,
      (∀ k, Srch i a τa Z c b = some k →
        k ∈ KSet Cdep Z c ∧ (Dm i a τa k = none ↔ b = SearchMode.rej)) ∧
      (Srch i a τa Z c b = none →
        ∀ k ∈ KSet Cdep Z c, ¬ (Dm i a τa k = none ↔ b = SearchMode.rej)))
    (ha : ∀ a (k : KeyAssign 𝔼 n m), (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      (∀ i, i ∉ C → Dm i a (τ a) k = none) ∨ (∀ i, i ∉ C → Dm i a (τ a) k = some (ρ a)))
    (hcorr : ∀ a, a ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
        ∀ i, i ∉ C → Dm i a (τ a) k = some (ρ a))
    (hb : ∀ a i, i ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      ∀ τ₁ τ₂ : Fin n → Op, (∀ j, j ∉ C → τ₁ j = τ a j) → (∀ j, j ∉ C → τ₂ j = τ a j) →
        (Dm i a τ₁ k = none ↔ Dm i a τ₂ k = none))
    (ha0 : ∀ k : KeyAssign 𝔼 n m, (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      (∀ i, i ∉ C → D0 i τ0 k = none) ∨ (∀ i, i ∉ C → D0 i τ0 k = some ρ0))
    (hcorr0 : dealer ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) → ∀ i, i ∉ C → D0 i τ0 k = some x)
    (hb0 : ∀ i, i ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      ∀ τ₁ τ₂ : Fin n → Op, (∀ j, j ∉ C → τ₁ j = τ0 j) → (∀ j, j ∉ C → τ₂ j = τ0 j) →
        (D0 i τ₁ k = none ↔ D0 i τ₂ k = none)) :
    let c : KeyAssign 𝔼 n m := fun j => keyOf lam (Cdep j) (some (ρ j))
    ∃ Z0 : Finset (Fin n), Z0 ⊆ C ∧
      (∀ i0, i0 ∉ C → ∀ τ' : Fin n → Fin n → Op, (∀ a j, j ∉ C → τ' a j = τ a j) →
        IsLeastFixedPoint (Phi Cdep c (fun a => Dm i0 a (τ' a))) Z0) ∧
      ∃ sStar : Option (Fin h → 𝔼), (sStar = none ∨ sStar = some ρ0) ∧
        (∀ i0, i0 ∉ C → ∀ τ0' : Fin n → Op, (∀ j, j ∉ C → τ0' j = τ0 j) →
          (sStar = none ↔ D0 i0 τ0' (starOf Z0 c) = none)) ∧
        (∀ i, i ∉ C → ∀ Rhat : Fin n → Option (Fin m → 𝔼), (∀ j, j ∉ C → Rhat j = some (ρ j)) →
          D0 i τ0 (protocol9Assign lam Cdep (fun a => Dm i a (τ a)) (fun a => Srch i a (τ a)) Rhat) =
            sStar) ∧
        (dealer ∉ C → sStar = some x) := by
  intro c
  have h84 := lemma_8_4 C lam Cdep ρ Dm Srch τ hS ha hcorr hb
  obtain ⟨Z0, hZ0, hlfp, hstar, hp9⟩ := h84
  have hk : ∀ j, j ∉ C → starOf Z0 c j = keyOf lam (Cdep j) (some (ρ j)) := hstar
  by_cases P : ∃ i0, i0 ∉ C ∧ D0 i0 τ0 (starOf Z0 c) = none
  · have hall : ∀ i, i ∉ C → D0 i τ0 (starOf Z0 c) = none := by
      obtain ⟨i0, hi0, h0⟩ := P
      rcases ha0 _ hk with h | h
      · exact h
      · have := h i0 hi0; rw [h0] at this; cases this
    refine ⟨Z0, hZ0, hlfp, none, Or.inl rfl, ?_, ?_, ?_⟩
    · intro i0 hi0 τ0' hτ
      have := (hb0 i0 hi0 _ hk τ0 τ0' (fun _ _ => rfl) hτ)
      exact ⟨fun _ => this.1 (hall i0 hi0), fun _ => rfl⟩
    · intro i hi Rhat hR
      rw [hp9 i hi Rhat hR]; exact hall i hi
    · intro hd
      exfalso
      have h1 := hcorr0 hd _ hk
      obtain ⟨i0, hi0, h0⟩ := P
      rw [h1 i0 hi0] at h0; cases h0
  · have hall : ∀ i, i ∉ C → D0 i τ0 (starOf Z0 c) = some ρ0 := by
      intro i hi
      rcases ha0 _ hk with h | h
      · exact absurd ⟨i, hi, h i hi⟩ P
      · exact h i hi
    refine ⟨Z0, hZ0, hlfp, some ρ0, Or.inr rfl, ?_, ?_, ?_⟩
    · intro i0 hi0 τ0' hτ
      have := (hb0 i0 hi0 _ hk τ0 τ0' (fun _ _ => rfl) hτ)
      constructor
      · intro h; cases h
      · intro h
        have := this.2 h
        rw [hall i0 hi0] at this; cases this
    · intro i hi Rhat hR
      rw [hp9 i hi Rhat hR]; exact hall i hi
    · intro hd
      have h1 := hcorr0 hd _ hk dealer hd
      rw [hall dealer hd] at h1
      cases h1; rfl

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.chk_lemma_8_5_8_6 := @RoundOptVSS.chk_lemma_8_5_8_6
