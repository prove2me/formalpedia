-- Prove2me | solution 1 for Cycbp.step_top_of_square
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:09:10.706721+00:00
-- url     : https://prove2.me/submissions/3bb6e4e9-1b87-4747-a59f-ca9206fe9877

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Cycle

variable {k : ℕ}

theorem rot_val (hk : 0 < k) (s : ℕ) : (rot hk s).val = s % k := rfl

theorem rot_add_k (hk : 0 < k) (s : ℕ) : rot hk (s + k) = rot hk s := by
  ext; simp [rot_val]

theorem rot_inj (hk : 0 < k) {j e₁ e₂ : ℕ} (h₁ : e₁ < k) (h₂ : e₂ < k)
    (h : rot hk (j + e₁) = rot hk (j + e₂)) : e₁ = e₂ := by
  have h' : (j + e₁) % k = (j + e₂) % k := congrArg Fin.val h
  have := Nat.ModEq.add_left_cancel' j h'
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at this

/-- Consecutive offsets of a path through the cycle vertices `j + e t`: a step of ±1, or ±2 along a
chord that is present. -/
theorem adj_of_offset {hk : 0 < k} {G : SimpleGraph (Fin k)} (hc : Cyc hk G) {j a b : ℕ}
    (h : b = a + 1 ∨ a = b + 1 ∨ (b = a + 2 ∧ Chord hk G (j + a)) ∨ (a = b + 2 ∧ Chord hk G (j + b))) :
    G.Adj (rot hk (j + a)) (rot hk (j + b)) := by
  rcases h with rfl | rfl | ⟨rfl, hch⟩ | ⟨rfl, hch⟩
  · exact hc (j + a)
  · exact (hc (j + b)).symm
  · exact hch
  · exact hch.symm

/-- A path through the cycle vertices `rot (j + e 0), …, rot (j + e (k-1))`, given offsets `e`. -/
theorem isPathFn_offsets {hk : 0 < k} {G : SimpleGraph (Fin k)} (j : ℕ) (e : ℕ → ℕ)
    (hlt : ∀ t, t < k → e t < k) (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → e t₁ = e t₂ → t₁ = t₂)
    (hadj : ∀ t, t + 1 < k → G.Adj (rot hk (j + e t)) (rot hk (j + e (t + 1)))) :
    IsPathFn G k (fun t => rot hk (j + e t)) (rot hk (j + e 0)) (rot hk (j + e (k - 1))) where
  pos := hk
  start := rfl
  stop := rfl
  adj := hadj
  inj t₁ t₂ h₁ h₂ h := hinj t₁ t₂ h₁ h₂ (rot_inj hk (hlt _ h₁) (hlt _ h₂) h)

end Cycle

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}
variable {k : ℕ}

/-- **Step (2) of the percolation proof.** If `G` contains the square of the cycle, the next graph is
complete: for `3 ≤ d ≤ k-3` the zig-zag `c_0, …, c_{d-1}, c_{d+1}, c_{d+3}, …, …, c_{d+2}, c_d` is a
Hamiltonian path from `c_0` to `c_d` (consecutive offsets differ by 1 or 2). -/
theorem solution (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G)
    (hsq : ∀ s, Chord (by omega) G s) : step k G = ⊤ := by
  have hk : 0 < k := by omega
  ext x y
  simp only [top_adj]
  constructor
  · intro h; exact (step k G).ne_of_adj h
  intro hxy
  -- y = x + d (mod k) with 1 ≤ d ≤ k - 1
  obtain ⟨d, hd⟩ : ∃ d, d = (y.val + k - x.val) % k := ⟨_, rfl⟩
  have hdk : d < k := hd ▸ Nat.mod_lt _ hk
  have hx : rot hk (x.val + 0) = x := by ext; rw [rot_val, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  have hy : rot hk (x.val + d) = y := by
    ext; rw [rot_val, hd, Nat.add_mod_mod, show x.val + (y.val + k - x.val) = y.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  have hd0 : d ≠ 0 := by
    intro h0; apply hxy; rw [← hx, ← hy, h0]
  -- pairs at cyclic distance 1, 2, k-1, k-2 are already edges
  by_cases hsmall : d = 1 ∨ d = 2 ∨ d = k - 1 ∨ d = k - 2
  · apply le_step k G
    rw [← hx, ← hy]
    rcases hsmall with h | h | h | h
    · rw [h]; exact adj_of_offset hc (Or.inl rfl)
    · rw [h]; exact adj_of_offset hc (Or.inr (Or.inr (Or.inl ⟨rfl, hsq _⟩)))
    · -- y + 1 = x (mod k)
      have : rot hk (x.val + 0) = rot hk (x.val + d + 1) := by
        rw [show x.val + d + 1 = x.val + 0 + k by omega, rot_add_k]
      rw [this]; exact (hc _).symm
    · have : rot hk (x.val + 0) = rot hk (x.val + d + 2) := by
        rw [show x.val + d + 2 = x.val + 0 + k by omega, rot_add_k]
      rw [this]; exact (hsq _).symm
  push Not at hsmall
  -- the zig-zag path, by offsets from x
  obtain ⟨D, hD⟩ : ∃ D, D = k - 1 - d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (D + 1) / 2 := ⟨_, rfl⟩
  let e : ℕ → ℕ := fun t =>
    if t < d then t else if t < d + q then d + 2 * (t - d) + 1 else d + 2 * (D / 2 - (t - d - q))
  have hD2 : 2 ≤ D := by omega
  have hq1 : 1 ≤ q := by omega
  have he1 : ∀ t, t < d → e t = t := fun t h => by simp [e, h]
  have he2 : ∀ t, d ≤ t → t < d + q → e t = d + 2 * (t - d) + 1 := fun t h h' => by
    simp only [e]; split_ifs <;> omega
  have he3 : ∀ t, d + q ≤ t → e t = d + 2 * (D / 2 - (t - d - q)) := fun t h => by
    simp only [e]; split_ifs <;> omega
  have hp := isPathFn_offsets (hk := hk) (G := G) x.val e
    (fun t ht => by simp only [e]; split_ifs <;> omega)
    (fun t₁ t₂ h₁ h₂ h => by simp only [e] at h; split_ifs at h <;> omega)
    (fun t ht => by
      apply adj_of_offset hc
      rcases (by omega : t + 1 < d ∨ t + 1 = d ∨ (d ≤ t ∧ t + 1 < d + q) ∨ t + 1 = d + q ∨
          d + q ≤ t) with h | h | h | h | h
      · rw [he1 t (by omega), he1 (t + 1) h]; left; rfl
      · rw [he1 t (by omega), he2 (t + 1) (by omega) (by omega)]
        right; right; left; exact ⟨by omega, hsq _⟩
      · rw [he2 t h.1 (by omega), he2 (t + 1) (by omega) h.2]
        right; right; left; exact ⟨by omega, hsq _⟩
      · rw [he2 t (by omega) (by omega), he3 (t + 1) (by omega)]
        rcases Nat.even_or_odd D with ⟨r, hr⟩ | ⟨r, hr⟩
        · left; omega
        · right; left; omega
      · rw [he3 t h, he3 (t + 1) (by omega)]
        right; right; right; exact ⟨by omega, hsq _⟩)
  have h0 : e 0 = 0 := by simp only [e]; split_ifs <;> omega
  have hl : e (k - 1) = d := by simp only [e]; split_ifs <;> omega
  rw [h0, hl, hx, hy] at hp
  exact Or.inr ⟨hxy, hp.hasKPath⟩
