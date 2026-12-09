-- Prove2me | solution 1 for Cycbp.step_map
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:57:14.896946+00:00
-- url     : https://prove2.me/submissions/3aba1677-7264-4df5-a1b9-89f9deb29faf

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_4f.hex_c0.Thm_Cycbp_hasKPath_map_iff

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

theorem solution (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    step k (G.map f) = (step k G).map f := by
  ext a b
  rw [SimpleGraph.map_adj]
  constructor
  · rintro (h | ⟨hne, p, hp, hl⟩)
    · rw [SimpleGraph.map_adj] at h
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      exact ⟨x, y, Or.inl hxy, rfl, rfl⟩
    · have ha : ∃ x, f x = a := by
        cases p with
        | nil => exact absurd rfl hne
        | cons h _ =>
          rw [SimpleGraph.map_adj] at h
          obtain ⟨x, _, _, hx, _⟩ := h
          exact ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, -, rfl, -⟩ := walk_pullback f G p x rfl
      exact ⟨x, y, Or.inr ⟨fun e => hne (by rw [e]),
        (hasKPath_map_iff f G k x y).mp ⟨p, hp, hl⟩⟩, rfl, rfl⟩
  · rintro ⟨x, y, h | ⟨hne, hp⟩, rfl, rfl⟩
    · exact Or.inl ((SimpleGraph.map_adj f G _ _).mpr ⟨x, y, h, rfl, rfl⟩)
    · exact Or.inr ⟨f.injective.ne hne, (hasKPath_map_iff f G k x y).mpr hp⟩
