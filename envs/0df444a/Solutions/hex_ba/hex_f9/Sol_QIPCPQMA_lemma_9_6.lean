-- Prove2me | solution 1 for QIPCPQMA.lemma_9_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:54:21.627975+00:00
-- url     : https://prove2.me/submissions/d8164015-fd1d-4ba2-a41a-2af5cc0dc184

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace Sol
open Classical
open Matrix QIPCPQMA

lemma sgn_norm (b : ZMod 2) : ‖sgn b‖ = 1 := by
  unfold sgn; split_ifs <;> simp

theorem l96 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ {la : ℕ} (f : F2Vec C.B → ZMod 2)
      (h : F2Vec C.M → ZMod 2), (∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x))) →
      ∀ α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ, nsq α = 1 →
      nsq (phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la => q.2.1) *ᵥ α -
          phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la =>
            f (C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m r q.2.2.1 q.1.2)))) *ᵥ α) ≤
        K₀ * ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) := by
  refine ⟨4, by norm_num, ?_⟩
  intro C W P _ _ m r hm hM la f h hh α hα
  unfold nsq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro q _
  have hpm : partialMix m r q.2.2.1 q.1.2 = q.2.2.1 := by
    funext j
    unfold partialMix mixSel
    have hlt : j.val / m < r := by
      have hj : j.val < m * r := by
        have := j.2; rw [mul_comm]; exact lt_of_lt_of_eq this hM
      exact Nat.div_lt_of_lt_mul hj
    have : ¬ (r ≤ j.val / m) := not_le.2 hlt
    simp [this]
  simp only [Pi.sub_apply, phaseOp, Matrix.mulVec_diagonal, hpm, ← hh]
  by_cases hg : h q.2.2.1 = q.2.1
  · rw [if_neg (not_not.2 hg), hg]; simp
  · rw [if_pos hg]
    have h1 : ‖sgn q.2.1 * α q - sgn (h q.2.2.1) * α q‖ ≤ 2 * ‖α q‖ := by
      calc ‖sgn q.2.1 * α q - sgn (h q.2.2.1) * α q‖
          ≤ ‖sgn q.2.1 * α q‖ + ‖sgn (h q.2.2.1) * α q‖ := norm_sub_le _ _
        _ = 2 * ‖α q‖ := by rw [norm_mul, norm_mul, sgn_norm, sgn_norm]; ring
    nlinarith [norm_nonneg (α q), norm_nonneg (sgn q.2.1 * α q - sgn (h q.2.2.1) * α q)]

end Sol

open Classical Matrix QIPCPQMA in
theorem solution :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ {la : ℕ} (f : F2Vec C.B → ZMod 2)
      (h : F2Vec C.M → ZMod 2), (∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x))) →
      ∀ α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ, nsq α = 1 →
      nsq (phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la => q.2.1) *ᵥ α -
          phaseOp (fun q : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la =>
            f (C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m r q.2.2.1 q.1.2)))) *ᵥ α) ≤
        K₀ * ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) := Sol.l96
