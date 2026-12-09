-- Prove2me | solution 1 for Cycbp.path_up
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:00:15.443813+00:00
-- url     : https://prove2.me/submissions/cc8f760e-3093-4a4f-9d54-f9fc3274206b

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

/-- **Round 2, the upward witness** (cases (S_{≥2}) and (S_1) with room on the right).
For `s ≥ 1`, `p + q + s = b`, `y = x + s·b + p − q` and room `x + p + b ≤ n − 1`:
`x‥x+p, x+p+b‥x+p+b−q, then s−1 steps +b`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by
  have hb : 4 ≤ k - 1 := by omega
  have hy := y.isLt
  have hS : (s - 1) * (k - 1) + (k - 1) = s * (k - 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  let g : ℕ → ℕ := fun t =>
    if t ≤ p then x.val + t
    else if t ≤ p + 1 + q then x.val + 2 * p + (k - 1) + 1 - t
    else x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1)
  have g1 : ∀ t, t ≤ p → g t = x.val + t := fun t h => by simp [g, h]
  have g2 : ∀ t, p < t → t ≤ p + 1 + q → g t = x.val + 2 * p + (k - 1) + 1 - t := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, p + 1 + q < t → g t = x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1) :=
    fun t h => by simp only [g]; split_ifs <;> omega
  -- the product facts
  have m1 : ∀ t, p + 1 + q < t → k - 1 ≤ (t - p - 1 - q) * (k - 1) := fun t h =>
    Nat.le_mul_of_pos_left _ (by omega)
  have m2 : ∀ t, t < k → (t - p - 1 - q) * (k - 1) ≤ (s - 1) * (k - 1) := fun t h =>
    Nat.mul_le_mul_right _ (by omega)
  have m3 : ∀ t₁ t₂, (t₁ - p - 1 - q) * (k - 1) = (t₂ - p - 1 - q) * (k - 1) →
      t₁ - p - 1 - q = t₂ - p - 1 - q := fun t₁ t₂ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have m4 : ∀ t, p + 1 + q ≤ t →
      (t + 1 - p - 1 - q) * (k - 1) = (t - p - 1 - q) * (k - 1) + (k - 1) := fun t h => by
    rw [show t + 1 - p - 1 - q = (t - p - 1 - q) + 1 by omega, Nat.succ_mul]
  have m0 : (p + 1 + q - p - 1 - q) * (k - 1) = 0 := by
    rw [show p + 1 + q - p - 1 - q = 0 by omega, Nat.zero_mul]
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ p ∨ (p < t ∧ t ≤ p + 1 + q) ∨ p + 1 + q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; have := m2 t ht; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ p ∨ t = p ∨ (p < t ∧ t + 1 ≤ p + 1 + q) ∨ t = p + 1 + q ∨
        p + 1 + q < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]
      have := m4 t (by omega); rw [h] at this ⊢; rw [m0] at this; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; have := m4 t (by omega); omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ p ∨ (p < t₁ ∧ t₁ ≤ p + 1 + q) ∨ p + 1 + q < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ p ∨ (p < t₂ ∧ t₂ ≤ p + 1 + q) ∨ p + 1 + q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; have := m3 t₁ t₂ (by omega); omega
  · rcases (by omega : s = 1 ∨ 2 ≤ s) with h | h
    · subst h; rw [g2 (k - 1) (by omega) (by omega)]; omega
    · rw [g3 (k - 1) (by omega), show k - 1 - p - 1 - q = s - 1 by omega]; omega
