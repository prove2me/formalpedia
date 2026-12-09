-- Prove2me | solution 1 for FMS1.StepBridge.hasKPath_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:10:41.481633+00:00
-- url     : https://prove2.me/submissions/60b0978b-379f-44a9-b92b-ef0d4bb625be

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Theorems.hex_97.hex_9b.Thm_FMS1_StepBridge_pathAround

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

/-- A copy of `C_k` in `G'` that uses the edge `xy` (all other edges of `G'` being edges of `G`)
yields a `k`-vertex path from `x` to `y` in `G`. -/
theorem solution {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} {x y : V} (S : G'.Subgraph)
    (e : cycleGraph k ≃g S.coe) (hS : S.Adj x y)
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    Cycbp.HasKPath G k x y := by
  classical
  have hx : x ∈ S.verts := S.edge_vert hS
  have hy : y ∈ S.verts := S.edge_vert hS.symm
  let c : ℕ → V := fun n => if h : n < k then (e ⟨n, h⟩).val else x
  have hc : ∀ (i : Fin k), c i.val = (e i).val := fun i => by simp [c, i.2]
  let a := e.symm ⟨x, hx⟩
  let b := e.symm ⟨y, hy⟩
  have hca : c a.val = x := by rw [hc]; simp [a]
  have hcb : c b.val = y := by rw [hc]; simp [b]
  have hinj : ∀ i j, i < k → j < k → c i = c j → i = j := fun i j hi hj h => by
    have h1 := hc ⟨i, hi⟩
    have h2 := hc ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2] at h
    have := e.injective (Subtype.ext h)
    simpa using this
  have hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j) := fun i j hi hj h => by
    have h1 := hc ⟨i, hi⟩
    have h2 := hc ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2]
    have hC : (cycleGraph k).Adj ⟨i, hi⟩ ⟨j, hj⟩ := (cycleGraph_adj_iff hk _ _).2 h
    exact S.adj_sub ((e.map_adj_iff).2 hC)
  have hab : CAdj k a.val b.val := by
    rw [← cycleGraph_adj_iff hk]
    exact (e.symm.map_adj_iff).2 hS
  rw [← hca, ← hcb] at hnew ⊢
  rcases hab with h | h | h | h
  · exact (pathAround hk c hinj hadj a.2 b.2 (Or.inl h.symm) hnew).symm
  · exact pathAround hk c hinj hadj b.2 a.2 (Or.inl h.symm)
      (fun u v h1 h2 => (hnew u v h1 h2).symm)
  · exact pathAround hk c hinj hadj b.2 a.2 (Or.inr ⟨h.1, h.2⟩)
      (fun u v h1 h2 => (hnew u v h1 h2).symm)
  · exact (pathAround hk c hinj hadj a.2 b.2 (Or.inr ⟨h.1, h.2⟩) hnew).symm
