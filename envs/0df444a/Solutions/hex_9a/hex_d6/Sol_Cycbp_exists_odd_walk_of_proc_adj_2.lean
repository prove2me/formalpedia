-- Prove2me | solution 2 for Cycbp.exists_odd_walk_of_proc_adj
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:33:15.674493+00:00
-- url     : https://prove2.me/submissions/0843a4ea-7656-40b0-ae4f-8fe983552666

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Mathlib.Data.Finset.Card

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

/-- Walks of `G_i` have, up to parity, the same lengths as walks of `G`. -/
theorem walk_parity_of_adj {V : Type u} {G H : SimpleGraph V}
    (hH : ∀ a b, H.Adj a b → ∃ w : G.Walk a b, Odd w.length) :
    ∀ {a b : V} (p : H.Walk a b), ∃ w : G.Walk a b, w.length % 2 = p.length % 2 := by
  intro a b p
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨w1, hw1⟩ := hH _ _ h
    obtain ⟨w2, hw2⟩ := ih
    refine ⟨w1.append w2, ?_⟩
    rw [Walk.length_append, Walk.length_cons]
    obtain ⟨m, hm⟩ := hw1
    omega

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- For even `k`, two vertices adjacent after `i` rounds of the `C_k`-process are joined in `G` by
a walk with an odd number of edges. -/
theorem solution {V : Type u} {k : ℕ} (heven : Even k) (G : SimpleGraph V)
    (i : ℕ) (x y : V) (h : (proc k G i).Adj x y) : ∃ w : G.Walk x y, Odd w.length := by
  induction i generalizing x y with
  | zero => exact ⟨Walk.cons (show G.Adj x y from h) Walk.nil, by simp⟩
  | succ i ih =>
    rw [proc_succ] at h
    rcases h with h | ⟨-, p, -, hl⟩
    · exact ih x y h
    · obtain ⟨w, hw⟩ := walk_parity_of_adj ih p
      refine ⟨w, ?_⟩
      rw [Nat.odd_iff, hw]
      obtain ⟨m, hm⟩ := heven
      omega
