-- Prove2me | solution 1 for Cycbp.proc_coloring
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:52:06.082897+00:00
-- url     : https://prove2.me/submissions/8aa537fe-e8cd-43b6-8714-147600971df7

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

universe u

/-- Along a walk in a graph properly coloured by `f : V → Bool`, the ends have the same colour
iff the walk has even length. -/
theorem walk_bool_color {V : Type u} {H : SimpleGraph V} (f : V → Bool)
    (hf : ∀ x y, H.Adj x y → f x ≠ f y) :
    ∀ {x y : V} (p : H.Walk x y), (f x = f y ↔ Even p.length)
  | _, _, .nil => by simp
  | _, _, .cons h p => by
      have ih := walk_bool_color f hf p
      have hne := hf _ _ h
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
      revert hne
      generalize f _ = a
      generalize f _ = b
      generalize f _ = d
      cases a <;> cases b <;> cases d <;> simp

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {k : ℕ} (heven : Even k) {G : SimpleGraph V}
    (c : G.Coloring Bool) : ∀ (i : ℕ) (x y : V), (proc k G i).Adj x y → c x ≠ c y := by
  intro i
  induction i with
  | zero => intro x y h; exact c.valid h
  | succ i ih =>
    intro x y h
    rw [proc_succ] at h
    rcases h with h | ⟨_, p, _, hl⟩
    · exact ih x y h
    · intro hxy
      have hev := (walk_bool_color (fun v => c v) ih p).1 hxy
      rw [← hl] at heven
      exact (Nat.even_add_one.1 heven) hev
