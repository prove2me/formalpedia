-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.unique_highest_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:48:41.335204+00:00
-- url     : https://prove2.me/submissions/51128f60-dfc4-4b6a-ae33-c68d0b4b1c7b

import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

set_option autoImplicit false

theorem solution {V : Type} (par : V → V) (ρ : V) (dep : V → ℕ)
    (hdep : ∀ v, v ≠ ρ → dep (par v) < dep v) (X : Set V) (hρ : ρ ∉ X) :
    -- every vertex of X has a highest ancestor in X, whose parent lies outside X
    (∀ v ∈ X, ∃ k : ℕ, (∀ i ≤ k, par^[i] v ∈ X) ∧ par^[k + 1] v ∉ X) ∧
    -- this highest ancestor is unique
    (∀ v : V, ∀ k k' : ℕ,
      ((∀ i ≤ k, par^[i] v ∈ X) ∧ par^[k + 1] v ∉ X) →
      ((∀ i ≤ k', par^[i] v ∈ X) ∧ par^[k' + 1] v ∉ X) → k = k') ∧
    -- a guide edge par w → w inside X joins vertices with the same highest ancestor
    (∀ w : V, w ∈ X → par w ∈ X → ∀ k : ℕ,
      ((∀ i ≤ k, par^[i] (par w) ∈ X) ∧ par^[k + 1] (par w) ∉ X) →
      ((∀ i ≤ k + 1, par^[i] w ∈ X) ∧ par^[k + 1 + 1] w ∉ X) ∧
        par^[k + 1] w = par^[k] (par w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    induction h : dep v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      intro hv
      by_cases hp : par v ∈ X
      · have hvρ : v ≠ ρ := fun e => hρ (e ▸ hv)
        obtain ⟨k, hk, hk'⟩ := ih (dep (par v)) (h ▸ hdep v hvρ) (par v) rfl hp
        refine ⟨k + 1, fun i hi => ?_, ?_⟩
        · rcases i with _ | i
          · simpa using hv
          · rw [Function.iterate_succ_apply]; exact hk i (by omega)
        · rw [Function.iterate_succ_apply]; exact hk'
      · exact ⟨0, fun i hi => by
          have : i = 0 := by omega
          subst this; simpa using hv, by simpa using hp⟩
  · intro v k k' ⟨h1, h2⟩ ⟨h1', h2'⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h2 (h1' (k + 1) (by omega))
    · exact h2' (h1 (k' + 1) (by omega))
  · intro w hw _ k ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
    · rcases i with _ | i
      · simpa using hw
      · rw [Function.iterate_succ_apply]; exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]; exact h2
    · rw [Function.iterate_succ_apply]
