-- Prove2me | solution 1 for RSGPaper.prop_2_7_eig_vertex_transitive
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T00:39:06.651514+00:00
-- url     : https://prove2.me/submissions/267d0e9e-f7fd-4865-8cd7-f3d36fecfc73

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

/-- An edge witness at `s(x, y)` maps `x` to `y`. -/
lemma eig_adj_step {V : Type} (G : SimpleGraph V) (hG : IsEIG G) {x y : V} (h : G.Adj x y) :
    ∃ f : GraphAut G, f.val x = y := by
  obtain ⟨f, -, -, hf⟩ := hG ⟨s(x, y), h⟩
  exact ⟨f, (hf x y rfl).1⟩

/-- Along a walk from `u` to `v`, a product of edge witnesses maps `u` to `v`. -/
lemma eig_walk_transport {V : Type} (G : SimpleGraph V) (hG : IsEIG G) :
    ∀ {u v : V}, G.Walk u v → ∃ f : GraphAut G, f.val u = v
  | _, _, .nil => ⟨1, rfl⟩
  | _, _, .cons h p => by
    obtain ⟨g, hg⟩ := eig_adj_step G hG h
    obtain ⟨f, hf⟩ := eig_walk_transport G hG p
    exact ⟨f * g, by simp [hg, hf]⟩

end RSGPaper

open RSGPaper in
theorem solution {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hG : IsEIG G) : IsVertexTransitive G := by
  intro u v
  obtain ⟨p⟩ := hconn.preconnected u v
  exact eig_walk_transport G hG p
