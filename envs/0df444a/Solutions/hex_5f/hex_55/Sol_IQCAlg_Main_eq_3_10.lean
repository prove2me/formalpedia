-- Prove2me | solution 1 for IQCAlg.Main.eq_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:03.427641+00:00
-- url     : https://prove2.me/submissions/556e2f6c-78f1-42f7-a568-1ade448c5a55

import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel

set_option autoImplicit false
open Matrix IQCAlg.Main

private theorem prob_qf_add {ι : Type*} [Fintype ι]
    (P Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (P + Q) v = qf P v + qf Q v := by
  simp only [qf, Matrix.add_mulVec, dotProduct_add]

private theorem prob_qf_sub {ι : Type*} [Fintype ι]
    (P Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (P - Q) v = qf P v - qf Q v := by
  simp only [qf, Matrix.sub_mulVec, dotProduct_sub]

private theorem prob_qf_smul {ι : Type*} [Fintype ι]
    (a : ℝ) (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (a • P) v = a * qf P v := by
  simp only [qf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem prob_qf_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (H : Matrix ι κ ℝ) (v : κ → ℝ) :
    qf (Hᵀ * P * H) v = qf P (H *ᵥ v) := by
  simp only [qf, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem prob_qf_initial {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) (w : κ → ℝ) :
    qf (Matrix.fromBlocks P 0 0 (0 : Matrix κ κ ℝ)) (Sum.elim v w) = qf P v := by
  simp [qf, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Function.comp_def]

theorem solution {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz)
    (M : Matrix (Fin nz) (Fin nz) ℝ)
    (P : Matrix (Fin nξ ⊕ Fin nζ) (Fin nξ ⊕ Fin nζ) ℝ) (lam ρ : ℝ)
    (hLMI : (-(lmiMat A B C Ψ M P lam ρ)).PosSemidef)
    (xs : Fin nξ ⊕ Fin nζ → ℝ) (us : Fin d → ℝ) (zs : Fin nz → ℝ)
    (hxs : xs = Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us)
    (hzs : zs = Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us)
    (x : Fin nξ ⊕ Fin nζ → ℝ) (u : Fin d → ℝ) :
    qf P (Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs) - ρ ^ 2 * qf P (x - xs) +
        lam * qf M (Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs) ≤ 0 := by
  have hxlin : Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs =
      Ahat A C Ψ *ᵥ (x - xs) + Bhat B Ψ *ᵥ (u - us) := by
    calc
      _ = Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u -
          (Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us) := by rw [← hxs]
      _ = _ := by simp only [Matrix.mulVec_sub]; abel
  have hzlin : Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs =
      Chat C Ψ *ᵥ (x - xs) + Dhat Ψ *ᵥ (u - us) := by
    calc
      _ = Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u -
          (Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us) := by rw [← hzs]
      _ = _ := by simp only [Matrix.mulVec_sub]; abel
  have hl : lmiMat A B C Ψ M P lam ρ =
      (Matrix.fromCols (Ahat A C Ψ) (Bhat B Ψ))ᵀ * P *
        Matrix.fromCols (Ahat A C Ψ) (Bhat B Ψ) -
      ρ ^ 2 • Matrix.fromBlocks P 0 0 (0 : Matrix (Fin d) (Fin d) ℝ) +
      lam • ((Matrix.fromCols (Chat C Ψ) (Dhat Ψ))ᵀ * M *
        Matrix.fromCols (Chat C Ψ) (Dhat Ψ)) := by
    simp only [lmiMat, Matrix.transpose_fromCols, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    ext i j
    cases i <;> cases j <;> simp
  have hm : qf (lmiMat A B C Ψ M P lam ρ) (Sum.elim (x - xs) (u - us)) ≤ 0 := by
    simpa only [qf, star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
      using hLMI.dotProduct_mulVec_nonneg (Sum.elim (x - xs) (u - us))
  rw [hl, prob_qf_add, prob_qf_sub, prob_qf_smul, prob_qf_smul,
    prob_qf_congruence, prob_qf_congruence, prob_qf_initial] at hm
  rw [hxlin, hzlin]
  simpa only [Matrix.fromCols_mulVec_sumElim] using hm
