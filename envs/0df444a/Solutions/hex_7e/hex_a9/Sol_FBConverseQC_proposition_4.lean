-- Prove2me | solution 1 for FBConverseQC.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:14.582391+00:00
-- url     : https://prove2.me/submissions/a302a49d-7af6-405a-9eee-6985809f1198

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix FBConverseQC
open scoped ComplexOrder Kronecker

section

variable {a b c r : Type} [Fintype a] [DecidableEq a]

private lemma kernel_single (K : a → a → Matrix b b ℂ) (i j : a) (z : ℂ) :
    ofKernel K (Matrix.single i j z) = z • K i j := by
  simp [ofKernel, LinearMap.sum_apply, Matrix.single_apply, ite_and, ite_smul,
    Finset.sum_ite_irrel]

variable [Fintype r] [DecidableEq r]

private lemma tensor_block (N : QMap a b) (i j : r) (Y : Matrix a a ℂ) :
    idTensor r N (Matrix.single i j 1 ⊗ₖ Y) = Matrix.single i j 1 ⊗ₖ N Y := by
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add Y Z hY hZ => rw [kronecker_add, map_add, hY, hZ, map_add, kronecker_add]
  | h_std_basis u v z =>
    rw [single_kronecker_single, one_mul, idTensor, tensorMap, kernel_single]
    have hz : Matrix.single u v z = z • Matrix.single u v (1 : ℂ) := by simp
    rw [hz, map_smul, kronecker_smul]
    rfl

private lemma tensor_comp [Fintype b] [DecidableEq b]
    (N : QMap a b) (M : QMap b c) (X : Matrix (r × a) (r × a) ℂ) :
    idTensor r (M ∘ₗ N) X = idTensor r M (idTensor r N X) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp only [map_add, hX, hY]
  | h_std_basis p q z =>
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    have h : Matrix.single (i, u) (j, v) z =
        Matrix.single i j 1 ⊗ₖ Matrix.single u v z := by
      rw [single_kronecker_single, one_mul]
    rw [h, tensor_block, tensor_block, tensor_block, LinearMap.comp_apply]

end

theorem solution {x y x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    (Ω : OpClass) (hΩ : ClosedUnderComp Ω) (N : QMap (x × y) (x' × y')) (hN : IsOp Ω N)
    (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) (τ0 τ1 : Matrix (x × y) (x × y) ℂ)
    (h0 : IsState τ0) (h1 : IsState τ1) :
    betaOmega Ω ϵ τ0 τ1 ≤ betaOmega Ω ϵ (N τ0) (N τ1) := by
  -- The comparison only uses equality of the two pairs of outcome distributions.
  unfold betaOmega
  refine le_iInf fun m => le_iInf fun k => le_iInf fun M => le_iInf fun hM => ?_
  have hMN : IsMop Ω (M ∘ₗ N) := by
    refine ⟨⟨⟨?_, ?_⟩, hΩ x y x' y' (Fin m) (Fin k) N M hN.2 hM.1.2⟩, ?_⟩
    · intro d X hX
      rw [tensor_comp]
      exact hM.1.1.1 d _ (hN.1.1 d X hX)
    · intro X
      exact (hM.1.1.2 (N X)).trans (hN.1.2 X)
    · intro X o o' hne
      exact hM.2 (N X) o o' hne
  exact iInf_le_of_le m (iInf_le_of_le k (iInf_le_of_le (M ∘ₗ N) (iInf_le _ hMN)))
