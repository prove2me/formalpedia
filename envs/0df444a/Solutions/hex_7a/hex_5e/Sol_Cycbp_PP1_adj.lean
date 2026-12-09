-- Prove2me | solution 1 for Cycbp.PP1_adj
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:58:24.450556+00:00
-- url     : https://prove2.me/submissions/943a4b3f-d9c1-4b6d-9826-6ce141996cbb

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_07.hex_ea.Thm_Cycbp_pathGraph_kpath_ends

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

/-- A `k`-path given by vertex positions `g 0, …, g (k−1)` (all `< n`). -/
theorem hasKPath_of_vals {n k : ℕ} {G : SimpleGraph (Fin n)} (g : ℕ → ℕ) (hk : 0 < k)
    (hlt : ∀ t, t < k → g t < n)
    (hadj : ∀ t (h : t + 1 < k), G.Adj ⟨g t, hlt t (by omega)⟩ ⟨g (t + 1), hlt _ h⟩)
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath G k x y := by
  let f : ℕ → Fin n := fun t => if h : t < k then ⟨g t, hlt t h⟩ else x
  refine IsPathFn.hasKPath (f := f) ⟨hk, ?_, ?_, ?_, ?_⟩
  · simp only [f, hk, dite_true]; ext; exact hx
  · simp only [f, show k - 1 < k by omega, dite_true]; ext; exact hy
  · intro t ht
    simp only [f, show t < k by omega, ht, dite_true]
    exact hadj t ht
  · intro t₁ t₂ h₁ h₂ e
    simp only [f, h₁, h₂, dite_true] at e
    exact hinj t₁ t₂ h₁ h₂ (congrArg Fin.val e)

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lemma "round 1".** The edges of `P_n^1` are exactly the pairs at difference `1` or `b = k−1`. -/
theorem solution {k n : ℕ} (hk : 3 ≤ k) {x y : Fin n} :
    (PP k n 1).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ x.val + (k - 1) = y.val ∨ y.val + (k - 1) = x.val) := by
  rw [PP, proc_succ, proc_zero]
  constructor
  · rintro (h | ⟨-, hp⟩)
    · rw [pathGraph_adj] at h; omega
    · have := pathGraph_kpath_ends (by omega) hp; omega
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl (pathGraph_adj.mpr (Or.inl h))
    · exact Or.inl (pathGraph_adj.mpr (Or.inr h))
    · refine Or.inr ⟨fun e => by rw [e] at h; omega, ?_⟩
      exact hasKPath_of_vals (fun t => x.val + t) (by omega) (fun t ht => by omega)
        (fun t ht => pathGraph_adj.mpr (Or.inl (by simp only; omega))) (fun _ _ _ _ e => by omega)
        x y rfl (by omega)
    · refine Or.inr ⟨fun e => by rw [e] at h; omega, ?_⟩
      exact hasKPath_of_vals (fun t => x.val - t) (by omega) (fun t ht => by omega)
        (fun t ht => pathGraph_adj.mpr (Or.inr (by simp only; omega))) (fun _ _ _ _ e => by omega)
        x y rfl (by omega)
