-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCountableImageV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:45:58.548912+00:00
-- url     : https://prove2.me/submissions/5bc9d91d-ff70-4004-a05a-cce96414b923

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) :
    (∀ A : Set (NNReal × E), A.Countable → ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable) ∧
    ((fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅) ∧
    (∀ a : NNReal × E, (fun b : NNReal × E => (b.1 - s, b.2)) '' {a} = {(a.1 - s, a.2)}) ∧
    (∀ a : NNReal × E, s ≤ a.1 → ((a.1 - s, a.2) : NNReal × E).1 + s = a.1) := by
  have hcount : ∀ A : Set (NNReal × E), A.Countable →
      ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable := by
    intro A hA
    have himg := hA.image (fun a : NNReal × E => (a.1 - s, a.2))
    exact himg
  have hempty : (fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅ := by
    have h0 : (∅ : Set (NNReal × E)).Countable := Set.countable_empty
    have him := hcount ∅ h0
    have heq : (fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅ :=
      Set.image_empty _
    exact heq
  have hsingle : ∀ a : NNReal × E,
      (fun b : NNReal × E => (b.1 - s, b.2)) '' {a} = {(a.1 - s, a.2)} := by
    intro a
    have h1 : (fun b : NNReal × E => (b.1 - s, b.2)) '' ({a} : Set (NNReal × E)) =
        {(a.1 - s, a.2)} := Set.image_singleton
    have hfin : ({a} : Set (NNReal × E)).Countable := Set.countable_singleton a
    have _him := hcount {a} hfin
    exact h1
  have hsub : ∀ a : NNReal × E, s ≤ a.1 → (a.1 - s) + s = a.1 := by
    intro a ha
    have hcan : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le ha
    have hle : a.1 - s ≤ a.1 := tsub_le_self
    have _hz : (0 : NNReal) ≤ a.1 - s := bot_le
    exact hcan
  have hrest : ∀ a : NNReal × E, s ≤ a.1 →
      ((a.1 - s, a.2) : NNReal × E).1 + s = a.1 := by
    intro a ha
    have hcan := hsub a ha
    have hfst : ((a.1 - s, a.2) : NNReal × E).1 = a.1 - s := rfl
    rw [hfst]
    exact hcan
  exact ⟨hcount, hempty, hsingle, hrest⟩
