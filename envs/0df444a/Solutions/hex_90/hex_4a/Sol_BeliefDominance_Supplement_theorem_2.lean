-- Prove2me | solution 1 for BeliefDominance.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:50:12.894117+00:00
-- url     : https://prove2.me/submissions/f8011a8a-0822-4262-9955-9f3d6ba6db54

import Mathlib
import Definitions.hex_b0.hex_fd.Def_BeliefDominance_DecisionSpace
import Definitions.hex_99.hex_7e.Def_BeliefDominance_Supplement_StronglyConsistent

open BeliefDominance
open BeliefDominance.Supplement

/-- Theorem 2: for complete preorders the two definitions of dynamic consistency are equivalent
(Ekholm–Baker, *Multiple Beliefs, Dominance and Dynamic Consistency*, Management Science,
doi:10.1287/mnsc.2020.3908, §3.3, p.6 (PDF p.7); proof on the same page).

**Formalization Note** "Complete preorders" is read for both periods, as the printed proof uses
completeness of `≼_{x̃₁,y}` when it rewrites `x̂₂ ⊀_{x̃₁,y} x̃₂(y)` as `x̂₂ ≽_{x̃₁,y} x̃₂(y)`:
`le` is reflexive, transitive and total on the strategy set `X`, and for every `x₁ ∈ X₁` and
every signal `y`, `le₂ x₁ y` is reflexive, transitive and total on `X_{2,x₁,y}`. -/
theorem solution {A₁ A₂ Y : Type*} (D : DecisionSpace A₁ A₂ Y)
    (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop)
    (hrefl : ∀ x ∈ D.strategies, le x x)
    (htrans : ∀ x ∈ D.strategies, ∀ x' ∈ D.strategies, ∀ x'' ∈ D.strategies,
      le x x' → le x' x'' → le x x'')
    (htotal : ∀ x ∈ D.strategies, ∀ x' ∈ D.strategies, le x x' ∨ le x' x)
    (hrefl₂ : ∀ x₁ ∈ D.X₁, ∀ y : Y, ∀ a ∈ D.X₂ x₁ y, le₂ x₁ y a a)
    (htrans₂ : ∀ x₁ ∈ D.X₁, ∀ y : Y, ∀ a ∈ D.X₂ x₁ y, ∀ b ∈ D.X₂ x₁ y, ∀ c ∈ D.X₂ x₁ y,
      le₂ x₁ y a b → le₂ x₁ y b c → le₂ x₁ y a c)
    (htotal₂ : ∀ x₁ ∈ D.X₁, ∀ y : Y, ∀ a ∈ D.X₂ x₁ y, ∀ b ∈ D.X₂ x₁ y,
      le₂ x₁ y a b ∨ le₂ x₁ y b a) :
    StronglyConsistent D le le₂ ↔ WeaklyConsistent D le le₂ := by
      constructor
      · intro hS x hx x' hx' y h1 hoff
        have hy : x.2 y ∈ D.X₂ x.1 y := hx.2 y
        have hy' : x'.2 y ∈ D.X₂ x.1 y := h1 ▸ hx'.2 y
        have hi : strictPart (le₂ x.1 y) (x.2 y) (x'.2 y) → strictPart le x x' := by
          intro hs
          exact ((hS x hx x hx y x' hx' h1.symm (fun y' h => (hoff y' h).symm)).2.1 (hrefl x hx)) hs
        refine ⟨hi, ?_⟩
        intro hle
        by_cases hb : le₂ x.1 y (x'.2 y) (x.2 y)
        · exact ((hS x hx x hx y x' hx' h1.symm (fun y' h => (hoff y' h).symm)).2.2 ⟨hrefl x hx, hrefl x hx⟩ ⟨hb, hle⟩).1
        · exact (hi ⟨hle, hb⟩).1
      · intro hW x hx xt hxt y xh hxh h1 hoff
        have hoff' : ∀ y' : Y, y' ≠ y → xt.2 y' = xh.2 y' := fun y' h => (hoff y' h).symm
        have W1 := hW xh hxh xt hxt y h1 hoff
        have W2 := hW xt hxt xh hxh y h1.symm hoff'
        rw [h1] at W1
        have hmt : xt.2 y ∈ D.X₂ xt.1 y := hxt.2 y
        have hmh : xh.2 y ∈ D.X₂ xt.1 y := h1 ▸ hxh.2 y
        refine ⟨?_, ?_, ?_⟩
        · intro hn hn2
          have a1 : le x xt := by
            rcases htotal x hx xt hxt with h | h
            · exact h
            · by_contra hc; exact hn ⟨h, hc⟩
          have a2 : le₂ xt.1 y (xt.2 y) (xh.2 y) := by
            rcases htotal₂ xt.1 hxt.1 y _ hmt _ hmh with h | h
            · exact h
            · by_contra hc; exact hn2 ⟨h, hc⟩
          have a3 : le xt xh := W2.2 a2
          intro hs
          exact hs.2 (htrans x hx xt hxt xh hxh a1 a3)
        · intro a1 hs2
          have a3 := W2.1 hs2
          refine ⟨htrans x hx xt hxt xh hxh a1 a3.1, ?_⟩
          intro hc
          exact a3.2 (htrans xh hxh x hx xt hxt hc a1)
        · rintro ⟨a1, a1'⟩ ⟨b1, b2⟩
          have c1 := W1.2 b1
          have c2 := W2.2 b2
          exact ⟨htrans x hx xt hxt xh hxh a1 c2, htrans xh hxh xt hxt x hx c1 a1'⟩
