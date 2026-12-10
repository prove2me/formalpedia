-- Prove2me | solution 1 for GlobalTheory.KZ.ES.CoprimeDescent.mem_gamma_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:40:13.856645+00:00
-- url     : https://prove2.me/submissions/c70b495d-45d9-4ea3-a0d4-2f451a027b38

import Mathlib
open scoped MatrixGroups
open Matrix

theorem solution {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ CongruenceSubgroup.Gamma M ↔ ∀ i j, (M : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [CongruenceSubgroup.Gamma_mem']
  have key : ∀ i j, (M : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ↔
      ((γ i j : ℤ) : ZMod M) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) := by
    intro i j
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [key]
  constructor
  · intro h i j
    have := congrArg (fun m => m i j) h
    simpa [Matrix.one_apply] using (by simpa [Matrix.one_apply, Matrix.map_apply] using this : ((γ i j : ℤ) : ZMod M) = (if i = j then 1 else 0))
  · intro h
    ext i j
    have := h i j
    simpa [Matrix.one_apply, Matrix.map_apply] using this
