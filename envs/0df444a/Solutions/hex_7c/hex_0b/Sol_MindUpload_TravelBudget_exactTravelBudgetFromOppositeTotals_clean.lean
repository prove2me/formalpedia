-- Prove2me | solution 1 for MindUpload.TravelBudget.exactTravelBudgetFromOppositeTotals_clean
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T11:43:55.587603+00:00
-- url     : https://prove2.me/submissions/5be1fdce-8bd7-442b-b7c0-73e0b8d856b6

import Mathlib
import Definitions.hex_04.hex_c0.Def_MindUpload_TravelBudget_defs

open MindUpload.TravelBudget

theorem solution (cap ticks rise fall : ℕ) (hc : 0 < cap) :
    (∃ u d : ℕ, u+d ≤ ticks ∧ Travel cap u d rise fall) ↔
      slots rise cap + slots fall cap ≤ ticks := by
  have bounds : ∀ u d p q, Travel cap u d p q → p ≤ u * cap ∧ q ≤ d * cap := by
    intro u d p q h
    induction h with
    | nil => simp
    | up hx _ ih => constructor <;> nlinarith [ih.1, ih.2]
    | down hx _ ih => constructor <;> nlinarith [ih.1, ih.2]
  have upOnly : ∀ u p : ℕ, p ≤ u * cap → Travel cap u 0 p 0 := by
    intro u
    induction u with
    | zero =>
      intro p hp
      have : p = 0 := by simpa using hp
      subst this
      exact Travel.nil
    | succ u ih =>
      intro p hp
      have hx : min p cap ≤ cap := min_le_right _ _
      have hrest : p - min p cap ≤ u * cap := by
        rcases le_total p cap with h | h
        · rw [min_eq_left h]; simp
        · rw [min_eq_right h]
          have e : (u+1)*cap = u*cap + cap := by ring
          omega
      have := Travel.up (cap := cap) hx (ih _ hrest)
      have hp' : p - min p cap + min p cap = p := Nat.sub_add_cancel (min_le_left _ _)
      rw [hp'] at this
      exact this
  have downExt : ∀ d u p q : ℕ, Travel cap u 0 p 0 → q ≤ d * cap → Travel cap u d p q := by
    intro d
    induction d with
    | zero =>
      intro u p q h hq
      have : q = 0 := by simpa using hq
      subst this
      exact h
    | succ d ih =>
      intro u p q h hq
      have hx : min q cap ≤ cap := min_le_right _ _
      have hrest : q - min q cap ≤ d * cap := by
        rcases le_total q cap with h' | h'
        · rw [min_eq_left h']; simp
        · rw [min_eq_right h']
          have e : (d+1)*cap = d*cap + cap := by ring
          omega
      have := Travel.down (cap := cap) hx (ih u p _ h hrest)
      have hq' : q - min q cap + min q cap = q := Nat.sub_add_cancel (min_le_left _ _)
      rw [hq'] at this
      exact this
  have slotsIff : ∀ a u : ℕ, slots a cap ≤ u ↔ a ≤ u * cap := by
    intro a u
    unfold slots
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hc]
    have e : (u+1)*cap = u*cap + cap := by ring
    rw [Nat.succ_eq_add_one, e]
    omega
  constructor
  · rintro ⟨u, d, hud, h⟩
    obtain ⟨h1, h2⟩ := bounds _ _ _ _ h
    have a1 : slots rise cap ≤ u := (slotsIff rise u).2 h1
    have a2 : slots fall cap ≤ d := (slotsIff fall d).2 h2
    omega
  · intro h
    refine ⟨slots rise cap, slots fall cap, h, ?_⟩
    have h1 : rise ≤ slots rise cap * cap := (slotsIff rise _).1 le_rfl
    have h2 : fall ≤ slots fall cap * cap := (slotsIff fall _).1 le_rfl
    exact downExt _ _ _ _ (upOnly _ _ h1) h2
