-- Prove2me | solution 1 for WeightedUnionClosed.layerSum_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:40:21.268349+00:00
-- url     : https://prove2.me/submissions/a0cd0318-9fea-4a50-8166-608752c3d702

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE
import Theorems.hex_0e.hex_1e.Thm_WeightedUnionClosed_layerSum_eq_zero_of_lt
import Theorems.hex_0b.hex_6a.Thm_WeightedUnionClosed_strictChain_lt_all

open WeightedUnionClosed

theorem solution (prev : Nat) (levels : List Nat) (x : Nat)
    (hc : StrictChain prev levels) (hx : x = prev ∨ x ∈ levels) :
    layerSum prev levels x = x - prev := by
  induction levels generalizing prev with
  | nil =>
    cases hx with
    | inl h => rw [h]; simp [layerSum]
    | inr h => cases h
  | cons t ts ih =>
    rcases hc with ⟨hpt, hts⟩
    cases hx with
    | inl h =>
      rw [h]
      have hlt : ∀ s ∈ (t :: ts), prev < s := strictChain_lt_all prev (t :: ts) ⟨hpt, hts⟩
      rw [layerSum_eq_zero_of_lt prev (t :: ts) prev hlt]; omega
    | inr hmem =>
      unfold layerSum
      cases hmem with
      | head =>
        have hlt : ∀ s ∈ ts, x < s := strictChain_lt_all x ts hts
        rw [layerSum_eq_zero_of_lt x ts x hlt]
        simp only [Nat.le_refl, ↓reduceIte, Nat.add_zero]
      | tail _ htail =>
        have htx : t < x := strictChain_lt_all t ts hts x htail
        have hle : t ≤ x := Nat.le_of_lt htx
        rw [ih t hts (Or.inr htail)]
        simp only [hle, ↓reduceIte]
        omega
