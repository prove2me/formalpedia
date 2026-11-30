-- Prove2me | solution 1 for diagSum_holA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:18.108787+00:00
-- url     : https://prove2.me/submissions/5a0f8f78-9846-4aa9-a12d-f8cf67692415

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_bb.hex_ab.Thm_continuousOn_quad
public import Theorems.hex_91.hex_b4.Thm_jac_nonneg
public import Theorems.hex_fd.hex_74.Thm_re_inner_holA


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (v : Fin n → L2N) :
    diagSum (holA G k r) v = ENNReal.ofReal
      (∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2) := by
  have hint : ∀ i, IntervalIntegrable (fun θ => jac G r θ * ‖holW G k r θ (v i) 0‖ ^ 2)
      volume 0 (2 * π) := fun i =>
    (continuousOn_quad k hG hr (v i)).intervalIntegrable_of_Icc (by positivity)
  have hnn : ∀ i, 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ (v i) 0‖ ^ 2 :=
    fun i => intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
      mul_nonneg (jac_nonneg hr.1 θ) (by positivity)
  unfold diagSum
  simp only [re_inner_holA k hG hr]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i,
    ← intervalIntegral.integral_finset_sum fun i _ => hint i]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Finset.mul_sum]
