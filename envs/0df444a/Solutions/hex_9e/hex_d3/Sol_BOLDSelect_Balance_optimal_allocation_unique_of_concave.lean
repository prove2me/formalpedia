-- Prove2me | solution 1 for BOLDSelect.Balance.optimal_allocation_unique_of_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:56:25.374162+00:00
-- url     : https://prove2.me/submissions/24e65680-89ea-4e41-a6a7-da2f3e31a715

import Mathlib
import Theorems.hex_a8.hex_20.Thm_BOLDSelect_Balance_optimal_individual_balance_of_strictMono

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (G : (Fin M → ℝ) → Fin M → ℝ)
    (xstar : Fin M)
    (hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w)
    (hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w)
    (hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w))
    (hmid : ∀ α β : Fin M → ℝ, (∀ z, 0 < α z) → (∀ z, 0 < β z) → ∀ w, w ≠ xstar →
      (G α w + G β w) / 2 ≤ G (fun z => (α z + β z) / 2) w ∧
      ((G α w + G β w) / 2 = G (fun z => (α z + β z) / 2) w → α w * β xstar = β w * α xstar))
    (α β : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (hoptα : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G γ y ≤ G α x)
    (hoptβ : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G γ y ≤ G β x) :
    α = β := by
  -- a non-best alternative exists
  obtain ⟨x0, hx0, -⟩ := hoptα α hα hα1
  -- all pairwise rates of `α` (resp. `β`) are equal
  have hbalα := optimal_individual_balance_of_strictMono G xstar α hα hα1 hloc hmono hcont hoptα
  have hbalβ := optimal_individual_balance_of_strictMono G xstar β hβ hβ1 hloc hmono hcont hoptβ
  set m := G α x0 with hm
  have hαm : ∀ x, x ≠ xstar → G α x = m := fun x hx => hbalα x x0 hx hx0
  -- `β` has the same value
  have hβm : ∀ x, x ≠ xstar → G β x = m := by
    intro x hx
    obtain ⟨y1, hy1, h1⟩ := hoptα β hβ hβ1
    obtain ⟨y2, hy2, h2⟩ := hoptβ α hα hα1
    have a1 := h1 x0 hx0
    have a2 := h2 x hx
    rw [hbalβ y1 x hy1 hx] at a1
    rw [hαm y2 hy2] at a2
    linarith
  -- the midpoint
  set γ : Fin M → ℝ := fun z => (α z + β z) / 2 with hγ
  have hγpos : ∀ z, 0 < γ z := fun z => by simp only [hγ]; linarith [hα z, hβ z]
  have hγ1 : ∑ z, γ z = 1 := by
    simp only [hγ]; rw [← sum_div, sum_add_distrib, hα1, hβ1]; norm_num
  have hγge : ∀ x, x ≠ xstar → m ≤ G γ x := fun x hx => by
    have := (hmid α β hα hβ x hx).1
    rw [hαm x hx, hβm x hx] at this; linarith
  have hoptγ : ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G δ y ≤ G γ x := by
    intro δ hδ hδ1
    obtain ⟨y, hy, h⟩ := hoptα δ hδ hδ1
    exact ⟨y, hy, fun x hx => (h x0 hx0).trans (hγge x hx)⟩
  have hbalγ := optimal_individual_balance_of_strictMono G xstar γ hγpos hγ1 hloc hmono hcont hoptγ
  obtain ⟨y, hy, hyle⟩ := hoptα γ hγpos hγ1
  have hγy : G γ y = m := le_antisymm (hyle x0 hx0) (hγge y hy)
  -- equality in the concavity inequality for every pair
  have hratio : ∀ x, x ≠ xstar → α x * β xstar = β x * α xstar := by
    intro x hx
    apply (hmid α β hα hβ x hx).2
    rw [hαm x hx, hβm x hx, hbalγ x y hx hy, hγy]; ring
  -- `α` is a multiple of `β`, and both have mass one
  have hmul : ∀ x, α x = (α xstar / β xstar) * β x := by
    intro x
    by_cases hx : x = xstar
    · subst hx; field_simp [(hβ x).ne']
    · have := hratio x hx
      field_simp [(hβ xstar).ne']
      linarith
  have hc : α xstar / β xstar = 1 := by
    have : ∑ x, α x = (α xstar / β xstar) * ∑ x, β x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => hmul x
    rw [hα1, hβ1, mul_one] at this; exact this.symm
  funext x
  rw [hmul x, hc, one_mul]


