-- Prove2me | solution 1 for Cycbp.hasKPath_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:56:51.77371+00:00
-- url     : https://prove2.me/submissions/74e74d7a-9a3f-46fe-9f2c-c8ee9f27ddae

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- A walk of `G.map f` that starts at `f x` is the image of a walk of `G` that starts at `x`. -/
theorem walk_pullback (f : V ↪ W) (G : SimpleGraph V) {a w : W} (p : (G.map f).Walk a w) :
    ∀ x : V, a = f x → ∃ (y : V) (q : G.Walk x y), w = f y ∧ q.support.map f = p.support := by
  induction p with
  | nil => intro x hx; exact ⟨x, .nil, hx, by simp [hx]⟩
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.map_adj] at h
    obtain ⟨a', b, hab, ha, hb⟩ := h
    obtain rfl : a' = x := f.injective (ha.trans hx)
    obtain ⟨y, q, hy, hq⟩ := ih b hb.symm
    exact ⟨y, .cons hab q, hy, by simp [hq, hx]⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u v
variable {V : Type u} {W : Type v}

theorem solution (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) (x y : V) :
    HasKPath (G.map f) k (f x) (f y) ↔ HasKPath G k x y := by
  constructor
  · rintro ⟨p, hp, hl⟩
    obtain ⟨y', q, hy, hq⟩ := walk_pullback f G p x rfl
    obtain rfl := f.injective hy.symm
    refine ⟨q, ?_, ?_⟩
    · rw [Walk.isPath_def]
      have := hp.support_nodup
      rw [← hq] at this
      exact this.of_map f
    · have := congrArg List.length hq
      simp only [List.length_map, Walk.length_support] at this
      omega
  · rintro ⟨p, hp, hl⟩
    let φ : G →g G.map f := (SimpleGraph.Embedding.map f G).toHom
    refine ⟨p.map φ, hp.map (f := φ) f.injective, ?_⟩
    exact (congrArg (· + 1) (Walk.length_map φ p)).trans hl
