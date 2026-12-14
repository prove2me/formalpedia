-- Prove2me | solution 1 for FBConverseQC.corollary_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:00.21365+00:00
-- url     : https://prove2.me/submissions/6d9c5898-ee15-480b-8b4c-adf62b3fc27b

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix FBConverseQC
open scoped ComplexOrder Kronecker

private lemma kernel_single {a b : Type} [Fintype a] [DecidableEq a]
    (K : a → a → Matrix b b ℂ) (i j : a) (z : ℂ) :
    ofKernel K (Matrix.single i j z) = z • K i j := by
  simp [ofKernel, LinearMap.sum_apply, Matrix.single_apply, ite_and, ite_smul,
    Finset.sum_ite_irrel]

private lemma tensor_block {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (N : QMap a b) (X : Matrix (r × a) (r × a) ℂ) (i j : r) :
    (idTensor r N X).submatrix (Prod.mk i) (Prod.mk j) =
      N (X.submatrix (Prod.mk i) (Prod.mk j)) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp only [map_add, submatrix_add, Pi.add_apply, hX, hY]
  | h_std_basis p q z =>
    obtain ⟨p, u⟩ := p
    obtain ⟨q, v⟩ := q
    have hblock : (Matrix.single (p, u) (q, v) z).submatrix (Prod.mk i) (Prod.mk j) =
        if p = i ∧ q = j then z • Matrix.single u v (1 : ℂ) else 0 := by
      ext s t
      by_cases hp : p = i <;> by_cases hq : q = j <;>
        simp [hp, hq, Matrix.single_apply]
    rw [hblock, idTensor, tensorMap, kernel_single]
    ext s t
    by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq, -Matrix.smul_single]

private lemma cp_comp {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {N : QMap a b} {M : QMap b c} (hN : IsCP N) (hM : IsCP M) :
    IsCP (M ∘ₗ N) := by
  intro k X hX
  have hcomp : idTensor (Fin k) (M ∘ₗ N) X =
      idTensor (Fin k) M (idTensor (Fin k) N X) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    change ((idTensor (Fin k) (M ∘ₗ N) X).submatrix (Prod.mk i) (Prod.mk j)) u v =
      ((idTensor (Fin k) M (idTensor (Fin k) N X)).submatrix (Prod.mk i) (Prod.mk j)) u v
    rw [tensor_block, tensor_block, tensor_block, LinearMap.comp_apply]
  rw [hcomp]
  exact hM k _ (hN k X hX)

private lemma beta_preprocess {x y x' y' : Type}
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    {Ω : OpClass} (hΩ : ClosedUnderComp Ω) {N : QMap (x × y) (x' × y')} (hN : IsOp Ω N)
    (ϵ : ℝ) (τ0 τ1 : Matrix (x × y) (x × y) ℂ) :
    betaOmega Ω ϵ τ0 τ1 ≤ betaOmega Ω ϵ (N τ0) (N τ1) := by
  unfold betaOmega
  refine le_iInf fun m => le_iInf fun k => le_iInf fun M => le_iInf fun hM => ?_
  have hMN : IsMop Ω (M ∘ₗ N) :=
    ⟨⟨⟨cp_comp hN.1.1 hM.1.1.1, fun X => (hM.1.1.2 (N X)).trans (hN.1.2 X)⟩,
      hΩ x y x' y' (Fin m) (Fin k) N M hN.2 hM.1.2⟩, fun X => hM.2 (N X)⟩
  exact iInf_le_of_le m (iInf_le_of_le k (iInf_le_of_le (M ∘ₗ N) (iInf_le _ hMN)))

theorem solution {x y x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    (Ω : OpClass) (hΩ : ClosedUnderComp Ω) (N : QMap (x × y) (x' × y')) (hN : IsOp Ω N)
    (N' : QMap (x' × y') (x × y)) (hN' : IsOp Ω N')
    (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) (τ0 τ1 : Matrix (x × y) (x × y) ℂ)
    (h0 : IsState τ0) (h1 : IsState τ1) (hr0 : N' (N τ0) = τ0) (hr1 : N' (N τ1) = τ1) :
    betaOmega Ω ϵ (N τ0) (N τ1) = betaOmega Ω ϵ τ0 τ1 := by
  -- The two infimum comparisons work for arbitrary matrices and thresholds.
  clear hϵ0 hϵ1 h0 h1
  refine le_antisymm ?_ (beta_preprocess hΩ hN ϵ τ0 τ1)
  simpa only [hr0, hr1] using beta_preprocess hΩ hN' ϵ (N τ0) (N τ1)
