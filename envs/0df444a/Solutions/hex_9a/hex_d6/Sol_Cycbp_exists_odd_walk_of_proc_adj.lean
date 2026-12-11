-- Prove2me | solution 1 for Cycbp.exists_odd_walk_of_proc_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:24:06.804128+00:00
-- url     : https://prove2.me/submissions/6654db80-5283-4acb-88cb-f5d0b8f1fc10

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open Cycbp SimpleGraph

universe u

theorem solution {V : Type u} {k : ℕ} (heven : Even k) (G : SimpleGraph V)
    (i : ℕ) (x y : V) (h : (proc k G i).Adj x y) : ∃ w : G.Walk x y, Odd w.length := by
  have lift : ∀ (H : SimpleGraph V), (∀ a b, H.Adj a b → ∃ w : G.Walk a b, Odd w.length) →
      ∀ {a b : V} (p : H.Walk a b), ∃ w : G.Walk a b, w.length % 2 = p.length % 2 := by
    intro H hH a b p
    induction p with
    | nil => exact ⟨Walk.nil, rfl⟩
    | cons hab q ih =>
      obtain ⟨w1, hw1⟩ := hH _ _ hab
      obtain ⟨w2, hw2⟩ := ih
      refine ⟨w1.append w2, ?_⟩
      simp only [Walk.length_append, Walk.length_cons]
      rcases hw1 with ⟨m, hm⟩
      omega
  induction i generalizing x y with
  | zero => exact ⟨(show G.Adj x y from h).toWalk, by simp⟩
  | succ n ih =>
    have h' : (step k (proc k G n)).Adj x y := by
      have : proc k G (n+1) = step k (proc k G n) := by
        simp only [proc, Function.iterate_succ_apply']
      rwa [this] at h
    rcases h' with h1 | ⟨_, p, hp, hl⟩
    · exact ih x y h1
    · obtain ⟨w, hw⟩ := lift _ ih p
      refine ⟨w, ?_⟩
      rw [Nat.odd_iff, hw]
      obtain ⟨m, hm⟩ := heven
      omega
