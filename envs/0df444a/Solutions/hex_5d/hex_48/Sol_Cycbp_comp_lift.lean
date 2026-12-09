-- Prove2me | solution 1 for Cycbp.comp_lift
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:35:47.394109+00:00
-- url     : https://prove2.me/submissions/42305eb0-48b1-446f-a02f-9e9d2d0e18d0

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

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

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

/-- **(Comp), part 1.** The process never joins two components. -/
theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w

theorem pathFn_reach {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {n : ℕ}
    {f : ℕ → V} {x y : V} (hf : IsPathFn H n f x y) : ∀ t, t < n → G.Reachable x (f t) := by
  intro t
  induction t with
  | zero => intro _; rw [hf.start]
  | succ t ih => intro ht; exact (ih (by omega)).trans (hH _ _ (hf.adj t (by omega)))

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
universe u
variable {V : Type u} {k : ℕ}

/-- **(Comp), part 2.** For a set `S` closed under reachability, the process on `G` restricted to
`S` is contained in the process on `G[S]`. -/
theorem solution (G : SimpleGraph V) (S : V → Prop) (hS : ∀ a b, S a → G.Reachable a b → S b) :
    ∀ i (a b : Subtype S), (proc k G i).Adj a b →
      (proc k (G.comap (Function.Embedding.subtype S)) i).Adj a b := by
  intro i
  induction i with
  | zero => intro a b h; exact h
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h ⊢
    rcases h with h | ⟨hne, hp⟩
    · exact Or.inl (ih a b h)
    obtain ⟨f, hf⟩ := hp.exists_isPathFn
    have hfS : ∀ t, t < k → S (f t) := fun t ht =>
      hS _ _ a.2 (pathFn_reach (reach_proc G i) hf t ht)
    classical
    let f' : ℕ → Subtype S := fun t => if h : S (f t) then ⟨f t, h⟩ else a
    have ef : ∀ t, t < k → (f' t).val = f t := fun t ht => by simp only [f', dif_pos (hfS t ht)]
    have hk := hf.pos
    refine Or.inr ⟨fun e => hne (congrArg Subtype.val e), IsPathFn.hasKPath (f := f') ⟨hk, ?_, ?_, ?_, ?_⟩⟩
    · exact Subtype.ext (by rw [ef 0 hk, hf.start])
    · exact Subtype.ext (by rw [ef _ (by omega), hf.stop])
    · intro t ht
      apply ih
      rw [ef t (by omega), ef (t + 1) ht]
      exact hf.adj t ht
    · intro t₁ t₂ h₁ h₂ e
      exact hf.inj _ _ h₁ h₂ (by rw [← ef _ h₁, ← ef _ h₂, e])
