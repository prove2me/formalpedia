-- Prove2me | solution 1 for Cycbp.exists_odd_walkFn
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:47:37.131635+00:00
-- url     : https://prove2.me/submissions/a1ce081b-c476-471c-bc4f-7e1161bced96

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

private theorem oddWalk_walkFn_of_walk {V : Type u} {G : SimpleGraph V} {x y : V} (W : G.Walk x y) :
    WalkFn G W.length (fun p => W.getVert p) ∧ W.getVert 0 = x ∧ W.getVert W.length = y :=
  ⟨fun _ hp => W.adj_getVert_succ hp, W.getVert_zero, W.getVert_length⟩

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) :
    ∃ (L : ℕ) (u : ℕ → V), Odd L ∧ WalkFn G L u ∧ u 0 = x ∧ u L = y := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnb
  push Not at hnb
  obtain ⟨z, w, hw⟩ := hnb
  rw [Nat.not_even_iff_odd] at hw
  obtain ⟨b⟩ := hconn.preconnected x y
  by_cases hb : Odd b.length
  · obtain ⟨h1, h2, h3⟩ := oddWalk_walkFn_of_walk b
    exact ⟨_, _, hb, h1, h2, h3⟩
  · rw [Nat.not_odd_iff_even] at hb
    obtain ⟨a⟩ := hconn.preconnected x z
    let W := a.append (w.append (a.reverse.append b))
    have hW : Odd W.length := by
      simp only [W, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      obtain ⟨k, hk⟩ := hw
      obtain ⟨m, hm⟩ := hb
      exact ⟨a.length + k + m, by omega⟩
    obtain ⟨h1, h2, h3⟩ := oddWalk_walkFn_of_walk W
    exact ⟨_, _, hW, h1, h2, h3⟩
