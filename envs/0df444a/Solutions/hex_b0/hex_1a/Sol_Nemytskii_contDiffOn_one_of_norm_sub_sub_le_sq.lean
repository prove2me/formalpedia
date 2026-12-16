-- Prove2me | solution 1 for Nemytskii.contDiffOn_one_of_norm_sub_sub_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:35:16.23156+00:00
-- url     : https://prove2.me/submissions/a898bbe4-364a-4fe3-95bc-d090f62521b7

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Metric Set Filter Topology
open scoped ContDiff

theorem solution {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} (hU : IsOpen U)
    (T : X → Z) (D : X → X →L[ℝ] Z)
    (h : ∀ x₀ ∈ U, ∃ δ > 0, ∃ M : ℝ, ∀ x ∈ ball x₀ δ, ∀ v : X, x + v ∈ ball x₀ δ →
      ‖T (x + v) - T x - D x v‖ ≤ M * ‖v‖ ^ 2) :
    ContDiffOn ℝ 1 T U := by

  have hD (x : X) (hx : x ∈ U) : HasFDerivAt T (D x) x := by
    obtain ⟨δ, hδ, M, hM⟩ := h x hx
    let N := |M| + 1
    have hN : 0 < N := by unfold N; positivity
    have hMN : M ≤ N := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : X) (lt_min hδ (div_pos hc hN))] with v hv
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hv
    have hxv : x + v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv.1
    calc
      ‖T (x + v) - T x - D x v‖ ≤ M * ‖v‖ ^ 2 :=
        hM x (mem_ball_self hδ) v hxv
      _ ≤ N * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hMN (sq_nonneg _)
      _ ≤ c * ‖v‖ := by
        rw [sq, ← mul_assoc, mul_comm N]
        exact mul_le_mul_of_nonneg_right (le_of_lt ((lt_div_iff₀ hN).mp hv.2)) (norm_nonneg _)
  have hC : ContinuousOn D U := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, M, hM⟩ := h x hx
    let N := |M| + 1
    have hN : 0 < N := by unfold N; positivity
    have hMN : M ≤ N := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
    let r := min (δ / 3) (ε / (8 * N))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hrδ : 2 * r < δ := by
      have hr' : r ≤ δ / 3 := min_le_left _ _
      linarith
    have hrε : 6 * N * r < ε := by
      have hr' : r ≤ ε / (8 * N) := min_le_right _ _
      have hl := (le_div_iff₀ (by positivity : 0 < 8 * N)).mp hr'
      linarith
    refine ⟨r, hr, ?_⟩
    intro y _hy hy
    have hxb : x ∈ ball x δ := mem_ball_self hδ
    have hyb : y ∈ ball x δ := mem_ball.mpr (by linarith)
    let R (a b : X) := T b - T a - D a (b - a)
    have hR (a b : X) (ha : a ∈ ball x δ) (hb : b ∈ ball x δ) :
        ‖R a b‖ ≤ N * dist b a ^ 2 := by
      have hv := hM a ha (b - a) (by simpa only [add_sub_cancel] using hb)
      rw [add_sub_cancel] at hv
      rw [dist_eq_norm]
      exact hv.trans (mul_le_mul_of_nonneg_right hMN (sq_nonneg _))
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_) hrε
    intro u hu
    let v := r • u
    have hv : ‖v‖ = r := by
      rw [show v = r • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
    have hvy : dist (y + v) y = r := by rw [dist_eq_norm, add_sub_cancel_left, hv]
    have hvx : dist (y + v) x ≤ 2 * r := by
      have ht := dist_triangle (y + v) y x
      linarith
    have hvb : y + v ∈ ball x δ := mem_ball.mpr (lt_of_le_of_lt hvx hrδ)
    have hp : (D y - D x) v = R x (y + v) - R x y - R y (y + v) := by
      simp only [R, sub_apply, map_sub, map_add]
      abel
    have hbound : ‖(D y - D x) v‖ ≤ r * (6 * N * r) := by
      rw [hp]
      calc
        _ ≤ (‖R x (y + v)‖ + ‖R x y‖) + ‖R y (y + v)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ (N * (2 * r) ^ 2 + N * r ^ 2) + N * r ^ 2 := by
          apply add_le_add
          · apply add_le_add
            · exact (hR x _ hxb hvb).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hvx _) hN.le)
            · exact (hR x _ hxb hyb).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy.le _) hN.le)
          · exact hvy ▸ hR y (y + v) hyb hvb
        _ = _ := by ring
    rw [show v = r • u from rfl, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hbound
    exact (mul_le_mul_iff_right₀ hr).mp hbound
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr ?_
  refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr (hC.congr (fun x hx => (hD x hx).fderiv))
