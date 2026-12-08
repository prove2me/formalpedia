-- Prove2me | solution 1 for GaloisQudits.Review.ccz_conj
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:12:07.273277+00:00
-- url     : https://prove2.me/submissions/b260adf0-ec10-4fde-aec7-f22d5590f6b1

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli
import Definitions.hex_0d.hex_7b.Def_GaloisQudits_Review_Gates

open GaloisQudits.Review

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] (γ : F) (hγ : γ ≠ 0) :
    ccz γ = mulGateAt (0 : Fin 3) γ⁻¹ * ccz (1 : F) * mulGateAt (0 : Fin 3) γ := by
  ext w' w
  set u : Fin 3 → F := Function.update w 0 (γ * w 0) with hu
  have hu0 : u 0 = γ * w 0 := by simp [hu]
  have hu1 : u 1 = w 1 := by simp [hu]
  have hu2 : u 2 = w 2 := by simp [hu]
  have hback : Function.update u 0 (γ⁻¹ * u 0) = w := by
    rw [hu0, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul, hu, Function.update_idem,
      Function.update_eq_self]
  have h1 : ∀ a, (ccz (1 : F) * mulGateAt (0 : Fin 3) γ) a w =
      if a = u then chi F (1 * u 0 * u 1 * u 2) else 0 := by
    intro a
    simp only [ccz, Matrix.diagonal_mul, mulGateAt]
    split_ifs with h
    · rw [hu0, hu1, hu2]; simp [h]
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single u]
  · rw [h1, if_pos rfl]
    simp only [ccz, Matrix.diagonal_apply, mulGateAt, hback]
    rw [hu0, hu1, hu2]
    split_ifs with hw
    · subst hw; ring_nf
    · rw [zero_mul]
  · intro a _ hau
    rw [h1, if_neg hau, mul_zero]
  · intro h; exact absurd (Finset.mem_univ u) h
