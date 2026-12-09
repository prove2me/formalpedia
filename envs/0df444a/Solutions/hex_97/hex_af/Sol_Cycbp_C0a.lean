-- Prove2me | solution 1 for Cycbp.C0a
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:05:59.286167+00:00
-- url     : https://prove2.me/submissions/5042d814-e272-4f9b-aba3-0cce8ed1fc3d

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior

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

/-- On exactly `k` vertices a `k`-vertex path visits every vertex. -/
theorem IsPathFn.surj [Fintype V] {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y)
    (hV : Fintype.card V = k) (v : V) : ∃ i, i < k ∧ f i = v := by
  let g : Fin k → V := fun i => f i
  have hg : Function.Injective g := fun i j e => Fin.ext (h.inj _ _ i.2 j.2 e)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [hV]⟩
  obtain ⟨i, hi⟩ := hb.2 v
  exact ⟨i, i.2, hi⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Lemma C0(a).** On exactly `k ≥ 4` vertices, if `v` is adjacent to `a` and `b` and to nothing
else, and `a`, `b` are not adjacent, then they are not adjacent one round later. -/
theorem solution [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (hV : Fintype.card V = k)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hab : ¬ G.Adj a b) : ¬ (step k G).Adj a b := by
  rintro (h | ⟨-, hp⟩)
  · exact hab h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  obtain ⟨i, hi, rfl⟩ := hf.surj hV v
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact G.ne_of_adj hva hf.start
  have hik : i ≠ k - 1 := by
    rintro rfl
    exact G.ne_of_adj hvb hf.stop
  rcases hf.interior (by omega) (by omega) hN with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- f (i-1) = a = f 0 and f (i+1) = b = f (k-1): then i = 1 and k = 3
    have h1 := hf.inj _ _ (by omega) (by omega) (e1.trans hf.start.symm)
    have h2 := hf.inj _ _ (by omega) (by omega) (e2.trans hf.stop.symm)
    omega
  · -- f (i-1) = b = f (k-1): impossible since i - 1 < k - 1
    have h1 := hf.inj _ _ (by omega) (by omega) (e1.trans hf.stop.symm)
    omega
