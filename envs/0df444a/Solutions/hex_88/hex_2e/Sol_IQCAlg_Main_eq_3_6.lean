-- Prove2me | solution 1 for IQCAlg.Main.eq_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:18.69032+00:00
-- url     : https://prove2.me/submissions/6a927cc1-6f43-48f1-b575-0de3fbea1d20

import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting

set_option autoImplicit false
open Matrix IQCAlg.Main

theorem solution {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz) (ζs : Fin nζ → ℝ)
    (ξ : ℕ → Fin nξ → ℝ) (u : ℕ → Fin d → ℝ)
    (hξ : ∀ k, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ u k) :
    ∀ k,
      Sum.elim (ξ (k + 1)) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u (k + 1)) =
          Ahat A C Ψ *ᵥ Sum.elim (ξ k) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u k) +
            Bhat B Ψ *ᵥ u k ∧
        psiOut Ψ ζs (fun j => C *ᵥ ξ j) u k =
          Chat C Ψ *ᵥ Sum.elim (ξ k) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u k) +
            Dhat Ψ *ᵥ u k := by
  intro k
  constructor
  · ext i
    cases i with
    | inl i =>
      simp [Ahat, Bhat, Matrix.fromBlocks_mulVec, hξ k, Function.comp_def]
    | inr i =>
      simp [Ahat, Bhat, Matrix.fromBlocks_mulVec, psiState, Function.comp_def,
        Matrix.mulVec_mulVec, add_comm, add_left_comm, add_assoc]
  · simp [psiOut, Chat, Dhat, Matrix.fromCols_mulVec_sumElim,
      Matrix.mulVec_mulVec, add_comm, add_left_comm, add_assoc]
