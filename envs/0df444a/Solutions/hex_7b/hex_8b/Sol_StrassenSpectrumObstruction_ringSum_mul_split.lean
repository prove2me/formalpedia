-- Prove2me | solution 1 for StrassenSpectrumObstruction.ringSum_mul_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:44:42.902175+00:00
-- url     : https://prove2.me/submissions/b14c794a-d4f7-43ff-846b-6d41ebf928ce

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_1f.hex_d0.Thm_StrassenSpectrumObstruction_mul_ringSum
import Theorems.hex_a5.hex_78.Thm_StrassenSpectrumObstruction_ringSum_add_split
import Theorems.hex_c4.hex_28.Thm_StrassenSpectrumObstruction_ringSum_ext

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) (b : Nat) (hb : 0 < b) :
    ∀ (a : Nat) (f : Fin a → K) (g : Fin b → K),
      R.mul (ringSum R a f) (ringSum R b g) =
        ringSum R (a * b) (fun idx =>
          R.mul (f ⟨idx.val / b, div_lt_of_lt_mul_right idx.isLt⟩)
                (g ⟨idx.val % b, Nat.mod_lt _ hb⟩))
  | 0, _, _ => by
      have h0 : 0 * b = 0 := Nat.zero_mul b
      have hrew : ∀ (m : Nat) (hm : m = 0) (φ : Fin m → K), ringSum R m φ = R.zero := by
        intro m hm; subst hm; intro _; rfl
      rw [hrew (0 * b) h0 _]
      simp only [ringSum]
      exact R.zero_mul _
  | k + 1, f, g => by
      simp only [ringSum]
      rw [R.mul_comm, R.left_distrib, R.mul_comm (ringSum R b g), R.mul_comm (ringSum R b g)]
      rw [solution R b hb k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) g]
      have hsplit := ringSum_add_split R (k * b) b
        (fun idx : Fin (k * b + b) =>
          R.mul (f ⟨idx.val / b, div_lt_of_lt_mul_right (by rw [Nat.succ_mul]; exact idx.isLt)⟩)
                (g ⟨idx.val % b, Nat.mod_lt _ hb⟩))
      have htail : ringSum R b (fun j : Fin b =>
          R.mul (f ⟨(k * b + j.val) / b, div_lt_of_lt_mul_right (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt (k * b))⟩)
                (g ⟨(k * b + j.val) % b, Nat.mod_lt _ hb⟩)) =
          ringSum R b (fun j => R.mul (f ⟨k, Nat.lt_succ_self k⟩) (g j)) := by
        apply ringSum_ext R b
        intro j
        have hdiv : (k * b + j.val) / b = k := by
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (k * b + j.val) % b = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [hdiv, hmod]
      have hrew : ∀ (m : Nat) (hm : m = k * b + b) (φ : Fin m → K) (ψ : Fin (k * b + b) → K),
          (∀ (x : Nat) (hx1 : x < m) (hx2 : x < k * b + b), φ ⟨x, hx1⟩ = ψ ⟨x, hx2⟩) →
          ringSum R m φ = ringSum R (k * b + b) ψ := by
        intro m hm; subst hm; intro φ ψ h; exact ringSum_ext R _ φ ψ (fun i => h i.val i.isLt i.isLt)
      have htr : ringSum R ((k + 1) * b) (fun idx =>
          R.mul (f ⟨idx.val / b, div_lt_of_lt_mul_right idx.isLt⟩)
                (g ⟨idx.val % b, Nat.mod_lt _ hb⟩)) =
          ringSum R (k * b + b) (fun idx =>
          R.mul (f ⟨idx.val / b, div_lt_of_lt_mul_right (by rw [Nat.succ_mul]; exact idx.isLt)⟩)
                (g ⟨idx.val % b, Nat.mod_lt _ hb⟩)) :=
        hrew ((k + 1) * b) (Nat.succ_mul k b) _ _ (fun _ _ _ => rfl)
      rw [htr, hsplit, htail, ← mul_ringSum R (f ⟨k, Nat.lt_succ_self k⟩) b g]
