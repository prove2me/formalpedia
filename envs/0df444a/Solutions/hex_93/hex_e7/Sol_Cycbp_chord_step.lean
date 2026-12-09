-- Prove2me | solution 1 for Cycbp.chord_step
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:08:47.482984+00:00
-- url     : https://prove2.me/submissions/528a2063-7fb4-422c-9609-3d841b9b5220

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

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

/-- **Step (1) of the percolation proof.** A cycle with the chord `j, j+2` gains the chord
`j+1, j+3` one round later, through the Hamiltonian path
`c_{j+1}, c_{j+2}, c_j, c_{j-1}, …, c_{j+3}`. -/
theorem solution (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G) {j : ℕ}
    (hch : Chord (by omega) G j) : Chord (by omega) (step k G) (j + 1) := by
  have hk : 0 < k := by omega
  -- offsets from j: 1, 2, 0, k-1, k-2, …, 3
  let e : ℕ → ℕ := fun t => if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 0 else k + 2 - t
  have e0 : e 0 = 1 := rfl
  have e1 : e 1 = 2 := rfl
  have e2 : e 2 = 0 := rfl
  have e3 : ∀ t, 3 ≤ t → e t = k + 2 - t := fun t ht => by
    simp only [e]; split_ifs <;> omega
  have hp := isPathFn_offsets (hk := hk) (G := G) j e
    (fun t ht => by simp only [e]; split_ifs <;> omega)
    (fun t₁ t₂ h₁ h₂ h => by simp only [e] at h; split_ifs at h <;> omega)
    (fun t ht => by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
      · rw [e0, e1]; exact adj_of_offset hc (Or.inl rfl)
      · rw [e1, e2]
        exact adj_of_offset hc (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [Nat.add_zero]; exact hch⟩)))
      · -- 0 → k-1 wraps around the cycle
        rw [e2, e3 3 le_rfl, show j + 0 = j + (k + 2 - 3) + 1 - k by omega]
        have : rot hk (j + (k + 2 - 3) + 1 - k) = rot hk (j + (k + 2 - 3) + 1) := by
          rw [show j + (k + 2 - 3) + 1 = (j + (k + 2 - 3) + 1 - k) + k by omega, rot_add_k]
          congr 1
          omega
        rw [this]
        exact (hc _).symm
      · rw [e3 t h3, e3 (t + 1) (by omega)]
        exact adj_of_offset hc (Or.inr (Or.inl (by omega))))
  have hlast : e (k - 1) = 3 := by rw [e3 _ (by omega)]; omega
  rw [e0, hlast, show j + 3 = j + 1 + 2 by omega] at hp
  refine Or.inr ⟨?_, hp.hasKPath⟩
  intro h
  have := rot_inj hk (j := j) (e₁ := 1) (e₂ := 3) (by omega) (by omega)
    (by rw [show j + 3 = j + 1 + 2 by omega]; exact h)
  omega
