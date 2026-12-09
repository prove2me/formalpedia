-- Prove2me | solution 1 for Cycbp.k3_path_adj_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:21:35.701325+00:00
-- url     : https://prove2.me/submissions/889fc011-958a-4ff2-a911-32c43b297b8c

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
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

/-- All pairs at distance `≤ 2^i` are edges of `G_i`. -/
theorem solution (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), x ≠ y →
    x.val ≤ y.val + 2 ^ i → y.val ≤ x.val + 2 ^ i → (proc 3 (pathGraph n) i).Adj x y := by
  intro i
  induction i with
  | zero =>
    intro x y hne h1 h2
    have : x.val ≠ y.val := fun e => hne (Fin.ext e)
    rw [proc_zero, pathGraph_adj]
    simp only [pow_zero] at h1 h2
    omega
  | succ i ih =>
    have key : ∀ x y : Fin n, x.val < y.val → y.val ≤ x.val + 2 ^ (i + 1) →
        (proc 3 (pathGraph n) (i + 1)).Adj x y := by
      intro x y hlt hle
      rw [proc_succ]
      by_cases hd : y.val ≤ x.val + 2 ^ i
      · exact Or.inl (ih x y (fun e => by rw [e] at hlt; omega) (by omega) hd)
      · right
        refine ⟨fun e => by rw [e] at hlt; omega, ?_⟩
        have hpos : 0 < 2 ^ i := by positivity
        rw [pow_succ] at hle
        have hz : x.val + 2 ^ i < n := by omega
        let z : Fin n := ⟨x.val + 2 ^ i, hz⟩
        have hxz := ih x z (fun e => by
          have := congrArg Fin.val e; simp only [z] at this; omega)
          (by simp only [z]; omega) (by simp only [z]; omega)
        have hzy := ih z y (fun e => by
          have := congrArg Fin.val e; simp only [z] at this; omega)
          (by simp only [z]; omega) (by simp only [z]; omega)
        let g : ℕ → ℕ := fun t => if t = 0 then x.val else if t = 1 then x.val + 2 ^ i else y.val
        refine hasKPath_of_vals g (by norm_num) (fun t ht => by
            simp only [g]; split_ifs <;> omega) ?_ ?_ x y (by simp [g]) (by simp [g])
        · intro t ht
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · simpa [g] using hxz
          · simpa [g] using hzy
        · intro t₁ t₂ h₁ h₂ e
          simp only [g] at e
          split_ifs at e <;> omega
    intro x y hne h1 h2
    have : x.val ≠ y.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne this with h | h
    · exact key x y h h2
    · exact (key y x h h1).symm
