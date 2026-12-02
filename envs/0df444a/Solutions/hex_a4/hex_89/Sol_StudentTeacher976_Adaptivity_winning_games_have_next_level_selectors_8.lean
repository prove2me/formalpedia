-- Prove2me | solution 8 for StudentTeacher976.Adaptivity.winning_games_have_next_level_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:20:30.290979+00:00
-- url     : https://prove2.me/submissions/94d76c5b-95c0-41a6-85e1-b43e4827590f

import Theorems.hex_d4.hex_63.Thm_StudentTeacher976_Adaptivity_uniform_simulation_selects_on_every_locally_winning_input
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (r q : ℕ → ℕ)
    (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hgame : R∈ST i r q) :
    ∃ F : Word → Word,InFP (i+1) F ∧ ∀ x,R x (F x) := by
  obtain ⟨P,f,hf,_hshape,hwin⟩ := hgame
  obtain ⟨S,hS,hSs⟩ := uniform_simulation_selects_on_every_locally_winning_input i P r q hr hq f hf
  exact ⟨S,hS,fun x => hSs x (hwin x)⟩
