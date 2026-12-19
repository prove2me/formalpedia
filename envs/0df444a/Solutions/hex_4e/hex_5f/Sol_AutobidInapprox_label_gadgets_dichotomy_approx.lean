-- Prove2me | solution 1 for AutobidInapprox.label_gadgets_dichotomy_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:20:21.61853+00:00
-- url     : https://prove2.me/submissions/a1cb3146-2ab7-4db9-80e4-15022b95f9d6

import Mathlib
import Theorems.hex_fe.hex_de.Thm_AutobidInapprox_label_gadgets_restrict_approx
import Theorems.hex_6a.hex_28.Thm_AutobidInapprox_label_gadget_dichotomy_approx

open AutobidInapprox in
theorem solution (d : ℕ) {L : Type} [Fintype L] (η M K β ε' : ℝ)
    (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (hK1 : M * Fintype.card L + K ≤ (1 - β) ^ 2 * (Fintype.card L + K) * (1 + ε'))
    (hK2 : M * Fintype.card L + K ≤ (1 - β) * K * (1 + ε'))
    (m : Fin d × L → ℝ) (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) :
    (∀ u σ, m (u, σ) ≤ 1 + ε' ∨ (1 - β) * M ≤ m (u, σ)) ∧
      (1 + ε' < (1 - β) * M → ∀ u σ σ', σ ≠ σ' → (1 - β) * M ≤ m (u, σ) → m (u, σ') ≤ 1 + ε') := by
  have key := fun u : Fin d =>
    label_gadget_dichotomy_approx η M K β ε' hη hM hK hβ0 hβ hL hK1 hK2 (fun σ => m (u, σ))
      (fun σ j => x (u, σ) (u, j)) (label_gadgets_restrict_approx d η M K β hη hM hK hβ m x h u)
  exact ⟨fun u σ => (key u).1 σ, fun hgap u σ σ' hne hσ => (key u).2 hgap σ σ' hne hσ⟩
