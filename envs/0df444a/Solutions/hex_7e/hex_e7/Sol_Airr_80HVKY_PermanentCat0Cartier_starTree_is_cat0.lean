-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.starTree_is_cat0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:55:38.31797+00:00
-- url     : https://prove2.me/submissions/6f6ded91-8dfd-4470-89db-cca78e1af327

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution (k : Nat) :
    (∀ x : StarNode k, starDist2 x x = 0) ∧
    (∀ x y : StarNode k, starDist2 x y = starDist2 y x) ∧
    (∀ a b c d : StarNode k,
      starDist2 a c + starDist2 b d ≤ starDist2 a b + starDist2 b c + starDist2 c d + starDist2 d a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; cases x <;> simp [starDist2]
  · intro x y
    cases x with
    | hub => cases y <;> rfl
    | leaf i =>
      cases y with
      | hub => rfl
      | leaf j =>
        simp only [starDist2]
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h; simp [h, h']
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp only [starDist2]
    all_goals try omega
    -- Remaining cases involve leaf equalities; split cleanly via decidable equality!
    all_goals (
      repeat (first
        | split
        | omega
        | (exfalso; subst_vars; contradiction)))
