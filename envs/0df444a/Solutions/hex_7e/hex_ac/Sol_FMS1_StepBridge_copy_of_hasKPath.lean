-- Prove2me | solution 1 for FMS1.StepBridge.copy_of_hasKPath
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:11:14.410529+00:00
-- url     : https://prove2.me/submissions/8d015b30-3f1c-4281-9a0a-a190f800ea0e

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge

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

namespace FMS1

open SimpleGraph

namespace StepBridge

lemma mod_eq_one_iff {k a b : ℕ} (hk : 3 ≤ k) (ha : a < k) (hb : b < k) :
    (k - b + a) % k = 1 ↔ a = b + 1 ∨ (a = 0 ∧ b + 1 = k) := by
  by_cases hab : b ≤ a
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma cycleGraph_adj_iff {k : ℕ} (hk : 3 ≤ k) (u v : Fin k) :
    (cycleGraph k).Adj u v ↔ CAdj k u.val v.val := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, mod_eq_one_iff hk u.2 v.2,
    mod_eq_one_iff hk v.2 u.2, CAdj]
  omega

variable {V : Type*}

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1

namespace FMS1.StepBridge
end FMS1.StepBridge
open FMS1 FMS1.StepBridge
open SimpleGraph
variable {V : Type*}

/-- A `k`-vertex path from `x` to `y` in `G` plus the edge `xy` is a copy of `C_k` in
`G ⊔ fromEdgeSet {s(x, y)}`. -/
theorem solution {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V} {x y : V}
    (hp : Cycbp.HasKPath G k x y) :
    ∃ S : (G ⊔ fromEdgeSet {s(x, y)}).Subgraph, Nonempty (cycleGraph k ≃g S.coe) ∧ S.Adj x y := by
  obtain ⟨g, hg⟩ := hp.exists_isPathFn
  have hxy : x ≠ y := fun h => by
    have := hg.inj 0 (k - 1) (by omega) (by omega) (by rw [hg.start, hg.stop, h])
    omega
  let f : cycleGraph k →g (G ⊔ fromEdgeSet {s(x, y)}) :=
    { toFun := fun i => g i.val
      map_rel' := fun {i j} h => by
        rw [cycleGraph_adj_iff hk] at h
        simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
        rcases h with h | h | h | h
        · exact Or.inl (by rw [← h]; exact hg.adj _ (by omega))
        · exact Or.inl (by rw [← h]; exact (hg.adj _ (by omega)).symm)
        · right
          rw [h.1, show j.val = k - 1 by omega, hg.start, hg.stop]
          exact ⟨rfl, hxy⟩
        · right
          rw [h.1, show i.val = k - 1 by omega, hg.start, hg.stop]
          exact ⟨Sym2.eq_swap, hxy.symm⟩ }
  have hf : Function.Injective f := fun i j h => Fin.ext (hg.inj _ _ i.2 j.2 h)
  let c : Copy (cycleGraph k) (G ⊔ fromEdgeSet {s(x, y)}) := ⟨f, hf⟩
  refine ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩, ?_⟩
  simp only [Copy.toSubgraph, Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
  refine ⟨⟨0, by omega⟩, ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
  · rw [cycleGraph_adj_iff hk]
    show CAdj k 0 (k - 1)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩))
  · exact hg.start
  · exact hg.stop
