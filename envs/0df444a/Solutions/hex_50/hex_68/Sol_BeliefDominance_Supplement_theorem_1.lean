-- Prove2me | solution 1 for BeliefDominance.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T15:35:14.231409+00:00
-- url     : https://prove2.me/submissions/e4759970-04ff-4add-bc90-7b20ea3dfddc

import Mathlib
import Definitions.hex_b0.hex_fd.Def_BeliefDominance_DecisionSpace
import Definitions.hex_99.hex_7e.Def_BeliefDominance_Supplement_StronglyConsistent

open BeliefDominance BeliefDominance.Supplement

namespace P2MHole01_37f742e4
universe u_3 u_2 u_1
theorem solution {A₁ : Type u_1} {A₂ : Type u_2} {Y : Type u_3} (D : DecisionSpace A₁ A₂ Y)
  (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop) (hrefl : ∀ x ∈ D.strategies, le x x)
  (h : StronglyConsistent D le le₂) (x x' : A₁ × (Y → A₂)) (hmx : x ∈ D.strategies) (hmx' : x' ∈ D.strategies) (y : Y)
  (h1 : x.1 = x'.1) (hoff : ∀ (y' : Y), y' ≠ y → x.2 y' = x'.2 y') (hs : strictPart (le₂ x.1 y) (x.2 y) (x'.2 y)) :
  strictPart le x x' := by
  have hsc := h x hmx x hmx y x' hmx' h1.symm (fun y' hy' => (hoff y' hy').symm)
  exact hsc.2.1 (hrefl x hmx) hs
end P2MHole01_37f742e4

-- riskiest
/-- strong-consistency clause (b) with `x̂ = x` and reflexivity: when the two strategies agree
off `y` and `x` is first-period `x'`'s predecessor, a strict second-period preference of `x'` over
`x` at `y` forces `x ≺ x'` in the first period. -/
theorem sc_strict_step {A₁ A₂ Y : Type*} (D : DecisionSpace A₁ A₂ Y)
    (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop)
    (hrefl : ∀ x ∈ D.strategies, le x x)
    (h : StronglyConsistent D le le₂)
    (x x' : A₁ × (Y → A₂)) (hmx : x ∈ D.strategies) (hmx' : x' ∈ D.strategies)
    (y : Y) (h1 : x.1 = x'.1) (hoff : ∀ y' : Y, y' ≠ y → x.2 y' = x'.2 y')
    (hs : strictPart (le₂ x.1 y) (x.2 y) (x'.2 y)) : strictPart le x x' := by (first | exact P2MHole01_37f742e4.solution D le le₂ hrefl h x x' hmx hmx' y h1 hoff hs | (apply P2MHole01_37f742e4.solution <;> assumption))

namespace P2MHole02_c2b00138
universe u_3 u_2 u_1
theorem solution {A₁ : Type u_1} {A₂ : Type u_2} {Y : Type u_3} (D : DecisionSpace A₁ A₂ Y)
  (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop) (hrefl : ∀ x ∈ D.strategies, le x x)
  (h : StronglyConsistent D le le₂) (x x' : A₁ × (Y → A₂)) (hmx : x ∈ D.strategies) (hmx' : x' ∈ D.strategies) (y : Y)
  (h1 : x.1 = x'.1) (hoff : ∀ (y' : Y), y' ≠ y → x.2 y' = x'.2 y') (hl : le₂ x.1 y (x.2 y) (x'.2 y))
  (hn : ¬strictPart (le₂ x.1 y) (x.2 y) (x'.2 y)) : le x x' := by
  have hsc : le x x ∧ le x x → le₂ x.1 y (x'.2 y) (x.2 y) ∧ le₂ x.1 y (x.2 y) (x'.2 y) →
      le x x' ∧ le x' x := by
    have h1' : x'.1 = x.1 := h1.symm
    have hoff' : ∀ y' : Y, y' ≠ y → x'.2 y' = x.2 y' := fun y' hy' => (hoff y' hy').symm
    exact (h x hmx x hmx y x' hmx' h1' hoff').2.2
  have hlexx : le x x := hrefl x hmx
  have h_opp : le₂ x.1 y (x'.2 y) (x.2 y) := by
    by_contra h_no
    exact hn ⟨hl, h_no⟩
  exact (hsc ⟨hlexx, hlexx⟩ ⟨h_opp, hl⟩).1
end P2MHole02_c2b00138

/-- strong-consistency clause (c) with `x̂ = x`, both periods at `x` (by reflexivity) and both
second-period directions (one given, the other recovered from the absence of a strict part): a
non-strict second-period preference of `x'` over `x` at `y` forces `x ≼ x'` in the first period. -/
theorem sc_nonstrict_step {A₁ A₂ Y : Type*} (D : DecisionSpace A₁ A₂ Y)
    (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop)
    (hrefl : ∀ x ∈ D.strategies, le x x)
    (h : StronglyConsistent D le le₂)
    (x x' : A₁ × (Y → A₂)) (hmx : x ∈ D.strategies) (hmx' : x' ∈ D.strategies)
    (y : Y) (h1 : x.1 = x'.1) (hoff : ∀ y' : Y, y' ≠ y → x.2 y' = x'.2 y')
    (hl : le₂ x.1 y (x.2 y) (x'.2 y)) (hn : ¬ strictPart (le₂ x.1 y) (x.2 y) (x'.2 y)) :
    le x x' := by (first | exact P2MHole02_c2b00138.solution D le le₂ hrefl h x x' hmx hmx' y h1 hoff hl hn | (apply P2MHole02_c2b00138.solution <;> assumption))

/-- Theorem 1: strong consistency implies weak consistency (Ekholm–Baker, *Multiple Beliefs,
Dominance and Dynamic Consistency*, Management Science, doi:10.1287/mnsc.2020.3908, §3.3, p.6
(PDF p.7); proof p.6 and Appendix B, p.11 (PDF pp.7, 12)).

**Formalization Note** The standing assumption of §3.2 (p.5, PDF p.6) that `≼` is a preorder is
stated on the strategy set `X` only: `le x x` and transitivity for strategies of `X`. The
second-period relations `le₂` are arbitrary, as in the paper. -/
theorem solution {A₁ A₂ Y : Type*} (D : DecisionSpace A₁ A₂ Y)
    (le : A₁ × (Y → A₂) → A₁ × (Y → A₂) → Prop) (le₂ : A₁ → Y → A₂ → A₂ → Prop)
    (hrefl : ∀ x ∈ D.strategies, le x x)
    (htrans : ∀ x ∈ D.strategies, ∀ x' ∈ D.strategies, ∀ x'' ∈ D.strategies,
      le x x' → le x' x'' → le x x'')
    (h : StronglyConsistent D le le₂) : WeaklyConsistent D le le₂ := by
  intro x hmx x' hmx' y h1 hoff
  refine ⟨?_, ?_⟩
  · intro hs
    exact sc_strict_step D le le₂ hrefl h x x' hmx hmx' y h1 hoff hs
  · intro hl
    by_cases hs : strictPart (le₂ x.1 y) (x.2 y) (x'.2 y)
    · exact (sc_strict_step D le le₂ hrefl h x x' hmx hmx' y h1 hoff hs).1
    · exact sc_nonstrict_step D le le₂ hrefl h x x' hmx hmx' y h1 hoff hl hs
