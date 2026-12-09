-- Prove2me | solution 1 for Cycbp.path_S0_I
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:00:48.222401+00:00
-- url     : https://prove2.me/submissions/3c56d419-3075-4cf7-9b1f-465f60c1eaa8

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj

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

/-- A `k`-path of `P_n^1` given by positions whose consecutive differences are `±1` or `±b`. -/
theorem PP1_kpath {k n : ℕ} (hk : 3 ≤ k) (g : ℕ → ℕ) (hlt : ∀ t, t < k → g t < n)
    (hstep : ∀ t, t + 1 < k → (g t + 1 = g (t + 1) ∨ g (t + 1) + 1 = g t ∨
      g t + (k - 1) = g (t + 1) ∨ g (t + 1) + (k - 1) = g t))
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath (PP k n 1) k x y :=
  hasKPath_of_vals g (by omega) hlt (fun t h => (PP1_adj hk).mpr (hstep t h)) hinj x y hx hy

end Cycbp

open Cycbp
open SimpleGraph

/-- **Round 2, case (S_0)(I).** `s = 0`, `q ≥ 1` (so `e = p − q`, `p + q = b`); room `x ≥ q − 1` on the
left and `x + b + 1 ≤ n − 1` on the right: `x‥x−(q−1), then +b, up to x+b+1, then −b, up to x+e`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t < q then x.val - t else if t ≤ 2 * q then x.val + (k - 1) + 1 + t - 2 * q
    else x.val + t - 2 * q
  have g1 : ∀ t, t < q → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, q ≤ t → t ≤ 2 * q → g t = x.val + (k - 1) + 1 + t - 2 * q := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, 2 * q < t → g t = x.val + t - 2 * q := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 hq) ?_
  · intro t ht
    rcases (by omega : t < q ∨ (q ≤ t ∧ t ≤ 2 * q) ∨ 2 * q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 < q ∨ t + 1 = q ∨ (q ≤ t ∧ t + 1 ≤ 2 * q) ∨ t = 2 * q ∨ 2 * q < t)
      with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ < q ∨ (q ≤ t₁ ∧ t₁ ≤ 2 * q) ∨ 2 * q < t₁) with a | a | a <;>
    rcases (by omega : t₂ < q ∨ (q ≤ t₂ ∧ t₂ ≤ 2 * q) ∨ 2 * q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega
