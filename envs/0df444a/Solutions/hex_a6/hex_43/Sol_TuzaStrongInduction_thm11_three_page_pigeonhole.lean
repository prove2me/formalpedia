-- Prove2me | solution 1 for TuzaStrongInduction.thm11_three_page_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:32:33.521271+00:00
-- url     : https://prove2.me/submissions/d180411b-fe98-4207-96b2-1fd64647924c

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution {α : Type}
    (e1 e2 : α) (P1 P2 P3 : α → Prop)
    (hd12 : ∀ e, P1 e → ¬ P2 e)
    (hd13 : ∀ e, P1 e → ¬ P3 e)
    (hd23 : ∀ e, P2 e → ¬ P3 e)
    (h1 : P1 e1 ∨ P1 e2)
    (h2 : P2 e1 ∨ P2 e2)
    (h3 : P3 e1 ∨ P3 e2) : False := by
  cases h1 with
  | inl h11 =>
    have hn21 : ¬ P2 e1 := hd12 e1 h11
    have hn31 : ¬ P3 e1 := hd13 e1 h11
    cases h2 with
    | inl h21 => exact hn21 h21
    | inr h22 =>
      cases h3 with
      | inl h31 => exact hn31 h31
      | inr h32 => exact hd23 e2 h22 h32
  | inr h12 =>
    have hn22 : ¬ P2 e2 := hd12 e2 h12
    have hn32 : ¬ P3 e2 := hd13 e2 h12
    cases h2 with
    | inl h21 =>
      cases h3 with
      | inl h31 => exact hd23 e1 h21 h31
      | inr h32 => exact hn32 h32
    | inr h22 => exact hn22 h22
