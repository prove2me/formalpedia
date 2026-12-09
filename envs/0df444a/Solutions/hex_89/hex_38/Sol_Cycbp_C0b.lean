-- Prove2me | solution 1 for Cycbp.C0b
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:06:32.554667+00:00
-- url     : https://prove2.me/submissions/d23f257a-dea3-45ce-94c2-a3a33edc5a03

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

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- Auxiliary for C0(b): a `k`-path from `v` whose second vertex is `b` cannot also pass through the
other neighbour `a` of `v`, if `a` has only one neighbour besides `v`. -/
theorem C0b_aux [Fintype V] {G : SimpleGraph V} {k : ℕ} (hV : Fintype.card V = k)
    {v a b a' w : V} {f : ℕ → V} (hf : IsPathFn G k f v w) (h1 : f 1 = b) (hab : a ≠ b)
    (hav : a ≠ v) (haw : a ≠ w) (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') : False := by
  obtain ⟨j, hj, rfl⟩ := hf.surj hV a
  have hj0 : j ≠ 0 := by rintro rfl; exact hav hf.start
  have hjk : j ≠ k - 1 := by rintro rfl; exact haw hf.stop
  rcases hf.interior (by omega) (by omega) hNa with ⟨e1, -⟩ | ⟨-, e2⟩
  · -- f (j-1) = v = f 0, so j = 1 and a = f 1 = b
    have := hf.inj _ _ (by omega) (by have := hf.pos; omega) (e1.trans hf.start.symm)
    exact hab (by rw [show j = 1 by omega]; exact h1)
  · -- f (j+1) = v = f 0: impossible
    have := hf.inj _ _ (by omega) (by have := hf.pos; omega) (e2.trans hf.start.symm)
    omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Lemma C0(b).** On exactly `k ≥ 3` vertices, if `v` has exactly the neighbours `a ≠ b`, and `a`
and `b` each have exactly one neighbour besides `v`, then `v` gains no neighbour in one round. -/
theorem solution [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = k)
    {v a b a' b' : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') (hNb : ∀ u, G.Adj b u → u = v ∨ u = b') :
    ∀ w, (step k G).Adj v w → w = a ∨ w = b := by
  intro w hw
  by_cases hG : G.Adj v w
  · exact hN w hG
  rcases hw with h | ⟨-, hp⟩
  · exact absurd h hG
  by_contra hwab
  push Not at hwab
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  have hf1 : G.Adj v (f 1) := by
    have := hf.adj 0 (by omega)
    rwa [hf.start] at this
  rcases hN _ hf1 with e | e
  · exact C0b_aux hV hf e hab.symm (G.ne_of_adj hvb).symm hwab.2.symm hNb
  · exact C0b_aux hV hf e hab (G.ne_of_adj hva).symm hwab.1.symm hNa
