-- Prove2me | solution 1 for GlobalTheory.KZ.ES.CoprimeDescent.gamma_inf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:40:35.905629+00:00
-- url     : https://prove2.me/submissions/93eb52b1-b33e-4680-8c4a-6a49de94b736

import Mathlib
open scoped MatrixGroups
open Matrix

theorem solution {M N : ℕ} (h : Nat.Coprime M N) {γ : SL(2, ℤ)} (h1 : γ ∈ CongruenceSubgroup.Gamma M)
    (h2 : γ ∈ CongruenceSubgroup.Gamma N) : γ ∈ CongruenceSubgroup.Gamma (M * N) := by
  have key : ∀ {K : ℕ}, γ ∈ CongruenceSubgroup.Gamma K ↔
      ∀ i j, (K : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro K
    rw [CongruenceSubgroup.Gamma_mem']
    have key : ∀ i j, (K : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ↔
        ((γ i j : ℤ) : ZMod K) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) := by
      intro i j
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [key]
    constructor
    · intro h i j
      have := congrArg (fun m => m i j) h
      simpa [Matrix.one_apply] using (by simpa [Matrix.one_apply, Matrix.map_apply] using this : ((γ i j : ℤ) : ZMod K) = (if i = j then 1 else 0))
    · intro h
      ext i j
      have := h i j
      simpa [Matrix.one_apply, Matrix.map_apply] using this
  rw [key] at h1 h2 ⊢
  intro i j
  have hc : IsCoprime (M : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  push_cast
  exact hc.mul_dvd (h1 i j) (h2 i j)
