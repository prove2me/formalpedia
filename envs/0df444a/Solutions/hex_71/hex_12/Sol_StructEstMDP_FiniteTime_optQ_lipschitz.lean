-- Prove2me | solution 1 for StructEstMDP.FiniteTime.optQ_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:04:05.821703+00:00
-- url     : https://prove2.me/submissions/4492f50f-408c-4c22-8c6d-a212dcc5061b

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_optQ_lipschitz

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

theorem reward_lip {S A : Type*} {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ)
    (Lr Lg : ℝ) (h3 : Assumption3 r Lr Lg) (θ θ' : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |r s a θ - r s a θ'| ≤ Lr * ‖θ - θ'‖ := by
  obtain ⟨hdiff, hgb, -⟩ := h3.2.2 s a
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := r s a) (s := Set.univ)
    (fun x _ => hdiff x)
    (fun x _ => by rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hgb x)
    convex_univ (Set.mem_univ θ') (Set.mem_univ θ)
  rwa [Real.norm_eq_abs] at this

end Aux_optQ_lipschitz

open Aux_optQ_lipschitz in
theorem solution {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg) (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |optQ P γ r θ₁ s a - optQ P γ r θ₂ s a| ≤ Lr / (1 - γ) * ‖θ₁ - θ₂‖ := by
  set Q1 := optQ P γ r θ₁
  set Q2 := optQ P γ r θ₂
  have hf1 : softBellman P γ r θ₁ Q1 = Q1 := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ₁).1
  have hf2 : softBellman P γ r θ₂ Q2 = Q2 := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ₂).1
  set δ := dist Q1 Q2 with hδ
  have hd : ∀ s b, |Q1 s b - Q2 s b| ≤ δ := by
    intro s b
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (Q1 s) (Q2 s) b).trans (dist_le_pi_dist Q1 Q2 s)
  have hpt : ∀ s a, |Q1 s a - Q2 s a| ≤ Lr * ‖θ₁ - θ₂‖ + γ * δ := by
    intro s a
    rw [show Q1 s a = softBellman P γ r θ₁ Q1 s a from (congrFun (congrFun hf1 s) a).symm,
      show Q2 s a = softBellman P γ r θ₂ Q2 s a from (congrFun (congrFun hf2 s) a).symm]
    simp only [softBellman]
    have e : r s a θ₁ + γ * ∑ s', P s a s' * logSumExp Q1 s' -
        (r s a θ₂ + γ * ∑ s', P s a s' * logSumExp Q2 s') =
        (r s a θ₁ - r s a θ₂) + γ * ∑ s', P s a s' * (logSumExp Q1 s' - logSumExp Q2 s') := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (reward_lip r Lr Lg h3 θ₁ θ₂ s a) ?_)
    rw [abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |P s a s' * (logSumExp Q1 s' - logSumExp Q2 s')|
        ≤ ∑ s', P s a s' * δ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((hP s a).1 s')]
          exact mul_le_mul_of_nonneg_left (lse_lip Q1 Q2 s' _ (hd s')) ((hP s a).1 s')
      _ = δ := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
  have hδle : δ ≤ Lr * ‖θ₁ - θ₂‖ + γ * δ := by
    have h0 : 0 ≤ Lr * ‖θ₁ - θ₂‖ + γ * δ :=
      le_trans (abs_nonneg _) (hpt (Classical.arbitrary S) (Classical.arbitrary A))
    refine (dist_pi_le_iff h0).mpr fun s => (dist_pi_le_iff h0).mpr fun a => ?_
    rw [Real.dist_eq]; exact hpt s a
  have h1γ : 0 < 1 - γ := by linarith
  have hδ' : δ ≤ Lr / (1 - γ) * ‖θ₁ - θ₂‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]; nlinarith
  exact (hd s a).trans hδ'
