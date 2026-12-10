-- Prove2me | solution 2 for GlobalTheory.KZ.ES.CoprimeDescent.mem_gamma_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:41:40.52276+00:00
-- url     : https://prove2.me/submissions/b69e5368-944b-4068-bd1e-ff18b20a9a4c

import Mathlib
open scoped MatrixGroups
open Matrix

theorem solution {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ CongruenceSubgroup.Gamma M ↔ ∀ i j, (M : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [CongruenceSubgroup.Gamma_mem']
  constructor
  · intro h i j
    have := congrArg (fun g : SL(2, ZMod M) => (g : Matrix (Fin 2) (Fin 2) (ZMod M)) i j) h
    simp only [SpecialLinearGroup.coe_matrix_coe, Int.coe_castRingHom, map_apply, SpecialLinearGroup.coe_one] at this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Matrix.sub_apply, Int.cast_sub]
    have h2 : ((γ i j : ℤ) : ZMod M) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) := by
      simpa [Matrix.one_apply] using this
    rw [h2]; simp
  · intro h
    ext i j
    have := h i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simp only [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    simpa [Matrix.one_apply] using this
