-- Prove2me | solution 1 for StructEstMDP.FiniteTime.optQ_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:01:59.160922+00:00
-- url     : https://prove2.me/submissions/7ebf0792-9066-4880-9700-b424cdde7007

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_optQ_fixedPoint

theorem lse_le {S A : Type*} [Fintype A] [Nonempty A] (Q Q' : S → A → ℝ) (s : S) (δ : ℝ)
    (h : ∀ b, Q s b ≤ Q' s b + δ) : logSumExp Q s ≤ logSumExp Q' s + δ := by
  unfold logSumExp
  have hpos' : 0 < ∑ b, Real.exp (Q' s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos : 0 < ∑ b, Real.exp (Q s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∑ b, Real.exp (Q s b) ≤ Real.exp δ * ∑ b, Real.exp (Q' s b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h b])
  calc Real.log (∑ b, Real.exp (Q s b)) ≤ Real.log (Real.exp δ * ∑ b, Real.exp (Q' s b)) :=
        Real.log_le_log hpos hle
    _ = Real.log (∑ b, Real.exp (Q' s b)) + δ := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp]; ring

theorem lse_lip {S A : Type*} [Fintype A] [Nonempty A] (Q Q' : S → A → ℝ) (s : S) (δ : ℝ)
    (h : ∀ b, |Q s b - Q' s b| ≤ δ) : |logSumExp Q s - logSumExp Q' s| ≤ δ := by
  rw [abs_le]
  constructor
  · have := lse_le Q' Q s δ (fun b => by have := abs_le.mp (h b); linarith)
    linarith
  · have := lse_le Q Q' s δ (fun b => by have := abs_le.mp (h b); linarith)
    linarith

theorem bellman_dist {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ) (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (Q Q' : S → A → ℝ) :
    dist (softBellman P γ r θ Q) (softBellman P γ r θ Q') ≤ γ * dist Q Q' := by
  have hd : ∀ s b, |Q s b - Q' s b| ≤ dist Q Q' := by
    intro s b
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (Q s) (Q' s) b).trans (dist_le_pi_dist Q Q' s)
  refine (dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)).mpr fun s => ?_
  refine (dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)).mpr fun a => ?_
  rw [Real.dist_eq]
  simp only [softBellman]
  have e : r s a θ + γ * ∑ s', P s a s' * logSumExp Q s' -
      (r s a θ + γ * ∑ s', P s a s' * logSumExp Q' s') =
      γ * ∑ s', P s a s' * (logSumExp Q s' - logSumExp Q' s') := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s', |P s a s' * (logSumExp Q s' - logSumExp Q' s')|
      ≤ ∑ s', P s a s' * dist Q Q' := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
        exact mul_le_mul_of_nonneg_left (lse_lip Q Q' s' _ (hd s')) ((hP s a).1 s')
    _ = dist Q Q' := by rw [← Finset.sum_mul, (hP s a).2, one_mul]

end Aux_optQ_fixedPoint

open Aux_optQ_fixedPoint in
theorem solution {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    softBellman P γ r θ (optQ P γ r θ) = optQ P γ r θ ∧
      ∀ Q : S → A → ℝ, softBellman P γ r θ Q = Q → Q = optQ P γ r θ := by
  set T := softBellman P γ r θ with hT
  have hcon : ContractingWith ⟨γ, hγ0⟩ T := by
    refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
    exact bellman_dist P γ hP hγ0 r θ Q Q'
  have hex : ∃ Q, T Q = Q := ⟨_, hcon.fixedPoint_isFixedPt⟩
  have hspec : T (optQ P γ r θ) = optQ P γ r θ := Classical.epsilon_spec hex
  have huniq : ∀ Q Q', T Q = Q → T Q' = Q' → Q = Q' := by
    intro Q Q' hQ hQ'
    have h := bellman_dist P γ hP hγ0 r θ Q Q'
    rw [← hT, hQ, hQ'] at h
    have h0 : dist Q Q' ≤ 0 := by nlinarith [dist_nonneg (x := Q) (y := Q')]
    exact dist_le_zero.mp h0
  exact ⟨hspec, fun Q hQ => huniq Q _ hQ hspec⟩
