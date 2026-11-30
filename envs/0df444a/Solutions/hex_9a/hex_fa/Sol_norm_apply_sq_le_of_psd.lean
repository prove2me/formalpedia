-- Prove2me | solution 1 for norm_apply_sq_le_of_psd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:48.944621+00:00
-- url     : https://prove2.me/submissions/3c14bc7f-5668-43cb-b778-ca325267fd76

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_fe.hex_11.Thm_inner_apply_sq_le_of_psd

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]
theorem _root_.solution {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x : H) : ‖T x‖ ^ 2 ≤ ‖T‖ * ⟪T x, x⟫_ℝ := by
  have h1 := inner_apply_sq_le_of_psd hs hp x (T x)
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ⟪T (T x), T x⟫_ℝ ≤ ‖T‖ * ‖T x‖ ^ 2 := by
    calc ⟪T (T x), T x⟫_ℝ ≤ ‖T (T x)‖ * ‖T x‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖T x‖ * ‖T x‖ := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ * ‖T x‖ ^ 2 := by ring
  have h0 := hp x
  by_cases hz : ‖T x‖ = 0
  · rw [hz, sq, zero_mul]; exact mul_nonneg (norm_nonneg _) h0
  have hpos : 0 < ‖T x‖ ^ 2 := by positivity
  have : (‖T x‖ ^ 2) ^ 2 ≤ ⟪T x, x⟫_ℝ * (‖T‖ * ‖T x‖ ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 h0)
  nlinarith
