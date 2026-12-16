-- Prove2me | solution 1 for WernerTwoCopy.ppt_undistillable
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:41:56.174642+00:00
-- url     : https://prove2.me/submissions/e9c72b00-124e-457f-b11c-3c218158a1ad

import Mathlib
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder
open WernerTwoCopy

theorem solution {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hppt : (partialTransposeB ρ).PosSemidef) :
    (∀ n : ℕ, (kronPow (partialTransposeB ρ) n).PosSemidef) ∧
    (∀ (n : ℕ) (ψ : (Fin n → A × B) → ℂ), 0 ≤ star ψ ⬝ᵥ (kronPow (partialTransposeB ρ) n *ᵥ ψ)) ∧
    (∀ n : ℕ, ¬ NCopyDistillable ρ n) ∧
    ¬ TwoCopyDistillable ρ := by
  classical
  have hp (n : ℕ) : (kronPow (partialTransposeB ρ) n).PosSemidef := by
    induction n with
    | zero =>
      let x : (Fin 0 → A × B) → ℂ := fun _ => 1
      have e : kronPow (partialTransposeB ρ) 0 = vecMulVec x (star x) := by
        ext i j
        simp [kronPow, x, vecMulVec_apply]
      rw [e]
      exact posSemidef_vecMulVec_self_star x
    | succ n ih =>
      let split (i : Fin (n+1) → A × B) : (A × B) × (Fin n → A × B) :=
        (i 0, fun k => i k.succ)
      have e : kronPow (partialTransposeB ρ) (n+1) =
          (kroneckerMap (· * ·) (partialTransposeB ρ)
            (kronPow (partialTransposeB ρ) n)).submatrix split split := by
        ext i j
        exact Fin.prod_univ_succ _
      rw [e]
      exact (hppt.kronecker ih).submatrix split
  have hn (n : ℕ) : ¬ NCopyDistillable ρ n := by
    rintro ⟨ψ, _, h⟩
    exact h.not_ge (Complex.nonneg_iff.mp ((hp n).dotProduct_mulVec_nonneg ψ)).1
  exact ⟨hp, fun n ψ => (hp n).dotProduct_mulVec_nonneg ψ, hn, hn 2⟩
