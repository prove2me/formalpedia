-- Prove2me | solution 1 for Cycbp.k3_path_adj_le
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:15:52.742381+00:00
-- url     : https://prove2.me/submissions/d226b298-be68-4c86-a2fe-ff4bb79ec1d4

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Mathlib

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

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

open Cycbp
open SimpleGraph

/-- Edges of `G_i` on the path join vertices at distance `≤ 2^i`. -/
theorem solution (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), (proc 3 (pathGraph n) i).Adj x y →
    x.val ≤ y.val + 2 ^ i ∧ y.val ≤ x.val + 2 ^ i := by
  intro i
  induction i with
  | zero =>
    intro x y h
    rw [proc_zero, pathGraph_adj] at h
    simp only [pow_zero]
    omega
  | succ i ih =>
    intro x y h
    rw [proc_succ] at h
    rcases h with h | ⟨-, hp⟩
    · have := ih x y h
      have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · obtain ⟨f, hf⟩ := hp.exists_isPathFn
      have h1 := ih (f 0) (f 1) (hf.adj 0 (by omega))
      have h2 := ih (f 1) (f 2) (hf.adj 1 (by omega))
      have hs : f 0 = x := hf.start
      have ht : f 2 = y := hf.stop
      rw [hs] at h1
      rw [ht] at h2
      rw [pow_succ]
      omega
