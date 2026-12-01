-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.history_bounded_existential_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:15:54.858139+00:00
-- url     : https://prove2.me/submissions/048b3ec5-d0a2-46c6-84f5-a634a32e2495

import Theorems.hex_a2.hex_10.Thm_StudentTeacher976_Adaptivity_sigma_history_bounded_existential_closure
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem solution (i : ℕ) (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) (V : Word → Word → Prop)
    (hV : {s | ∃ x y,s=tup [x,y] ∧ V x y}∈Delta i) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      V x (tup (H.map tup))}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by
  obtain ⟨O,M,p,hO,ht,he⟩ := hV
  have h := clocked_oracle_language_in_next_level i O hO M p
  have heq : {s | ∃ x y,s=tup [x,y] ∧ V x y}=
      {s | M.result O s (p.eval s.length)=some true} := Set.ext he
  have hSigma : {s | ∃ x y,s=tup [x,y] ∧ V x y}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by
    rwa [←heq] at h
  exact sigma_history_bounded_existential_closure i r q hr hq c V hSigma
