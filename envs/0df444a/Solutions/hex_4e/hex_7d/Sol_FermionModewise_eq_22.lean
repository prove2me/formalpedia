-- Prove2me | solution 1 for FermionModewise.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:49:35.353078+00:00
-- url     : https://prove2.me/submissions/ebfdd6c9-792c-4033-a644-2ead8f7f0b3d

import Mathlib
import Definitions.hex_b6.hex_c7.Def_FermionModewise_williamson

open Matrix

open FermionModewise

namespace P2M_4e7d81ac

variable {γ : Type} [Fintype γ] [DecidableEq γ]

omit [Fintype γ] in
lemma williamson_const (c : ℝ) :
    williamson (fun _ : γ => c) = c • williamson (fun _ : γ => (1 : ℝ)) := by
  ext p q
  simp [williamson]

/-- `J_{2g}² = -1`. -/
lemma J_mul_J :
    williamson (fun _ : γ => (1 : ℝ)) * williamson (fun _ : γ => (1 : ℝ)) = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, williamson, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_zero, one_mul, Fin.sum_univ_two, ite_add_ite, add_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp [J2]
  · simp [hij]

/-- The matrix `β = ⊕ [[0,1],[1,0]]`. -/
def bet (γ : Type) [DecidableEq γ] : Matrix (γ × Fin 2) (γ × Fin 2) ℝ := Matrix.of fun p q =>
  if p.1 = q.1 then (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2 else 0

lemma bet_mul_bet : bet γ * bet γ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, bet, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_zero, Fin.sum_univ_two, ite_add_ite, add_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · simp [hij]

omit [Fintype γ] in
lemma bet_transpose : (bet γ)ᵀ = bet γ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, bet, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · simp [hij, Ne.symm hij]

lemma bet_mul_J :
    bet γ * williamson (fun _ : γ => (1 : ℝ)) = -(williamson (fun _ : γ => (1 : ℝ)) * bet γ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, Matrix.mul_apply, bet, williamson, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, Fin.sum_univ_two,
    ite_add_ite, add_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp [J2]
  · simp [hij]

end P2M_4e7d81ac

open P2M_4e7d81ac in
theorem solution {γ : Type} [Fintype γ] [DecidableEq γ]
    (lam lam0 : ℝ) (hlam : 0 ≤ lam) (hlam0 : 0 ≤ lam0) (hne : lam ≠ lam0)
    (K : Matrix (γ × Fin 2) (γ × Fin 2) ℝ)
    (h : Matrix.fromBlocks (williamson fun _ : γ => lam) K (-Kᵀ) (williamson fun _ : γ => lam) *
        Matrix.fromBlocks (williamson fun _ : γ => lam) K (-Kᵀ) (williamson fun _ : γ => lam) =
      (-(lam0 ^ 2)) • (1 : Matrix ((γ × Fin 2) ⊕ (γ × Fin 2)) ((γ × Fin 2) ⊕ (γ × Fin 2)) ℝ)) :
    let kap : ℝ := Real.sqrt (lam0 ^ 2 - lam ^ 2)
    let β : Matrix (γ × Fin 2) (γ × Fin 2) ℝ := Matrix.of fun p q =>
      if p.1 = q.1 then (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2 else 0
    let Q : Matrix (γ × Fin 2) (γ × Fin 2) ℝ := kap⁻¹ • (K * β)
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
      (lam ≠ 0 →
        Q * williamson (fun _ : γ => (1 : ℝ)) = williamson (fun _ : γ => (1 : ℝ)) * Q) := by
  intro kap β Q
  set J := williamson (fun _ : γ => (1 : ℝ)) with hJ
  have hW : williamson (fun _ : γ => lam) = lam • J := williamson_const lam
  have hJJ : J * J = -1 := J_mul_J
  have hββ : β * β = 1 := bet_mul_bet
  have hβT : βᵀ = β := bet_transpose
  have hβJ : β * J = -(J * β) := bet_mul_J
  -- the four block equations of `M̃_λ² = -λ₀²`
  rw [hW, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_zero] at h1 h2 h4
  have hKKt : K * Kᵀ = (lam0 ^ 2 - lam ^ 2) • (1 : Matrix (γ × Fin 2) (γ × Fin 2) ℝ) := by
    linear_combination (norm := module) -h1
  have hKtK : Kᵀ * K = (lam0 ^ 2 - lam ^ 2) • (1 : Matrix (γ × Fin 2) (γ × Fin 2) ℝ) := by
    linear_combination (norm := module) -h4
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `λ < λ₀`: `κ² = λ₀² - λ² > 0`
    have hc : 0 < lam0 ^ 2 - lam ^ 2 := by nlinarith
    have hkk : kap * kap = lam0 ^ 2 - lam ^ 2 := Real.mul_self_sqrt hc.le
    have hk0 : kap ≠ 0 := by
      intro h0
      rw [h0] at hkk
      linarith
    have hkap : kap⁻¹ * kap⁻¹ * (lam0 ^ 2 - lam ^ 2) = 1 := by
      rw [← hkk]
      field_simp
    refine ⟨?_, ?_, ?_⟩
    · show (kap⁻¹ • (K * β)) * (kap⁻¹ • (K * β))ᵀ = 1
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hβT, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc β β, hββ, Matrix.one_mul, hKKt,
        smul_smul, hkap, one_smul]
    · show (kap⁻¹ • (K * β))ᵀ * (kap⁻¹ • (K * β)) = 1
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hβT, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ K β, hKtK, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, hββ, smul_smul, hkap, one_smul]
    · intro hlam'
      have hJK : J * K = -(K * J) := by
        rw [← smul_add] at h2
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_left hlam')
      show (kap⁻¹ • (K * β)) * J = J * (kap⁻¹ • (K * β))
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      rw [Matrix.mul_assoc, hβJ, ← Matrix.mul_assoc J K β, hJK]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · -- `λ > λ₀`: then `K Kᵀ = (λ₀² - λ²) • 1` with negative scalar, impossible unless the
    -- index type is empty, in which case all matrix identities are trivial
    have hc : lam0 ^ 2 - lam ^ 2 < 0 := by nlinarith
    have hfalse : ∀ p : γ × Fin 2, False := by
      intro p
      have e := congrFun (congrFun hKKt p) p
      rw [Matrix.mul_apply] at e
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at e
      have : 0 ≤ ∑ q, K p q * K p q := Finset.sum_nonneg (fun q _ => mul_self_nonneg _)
      linarith
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> ext p q <;> exact (hfalse p).elim

