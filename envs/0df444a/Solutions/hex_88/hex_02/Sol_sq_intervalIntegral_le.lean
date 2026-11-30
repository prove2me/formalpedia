-- Prove2me | solution 1 for sq_intervalIntegral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:21.85995+00:00
-- url     : https://prove2.me/submissions/86857325-5ab1-433e-8b3a-4313fc2a9bf5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..b, g t) ^ 2 ≤ b * ∫ t in (0 : ℝ)..b, g t ^ 2 := by
  set A := ∫ t in (0 : ℝ)..b, g t
  set B := ∫ t in (0 : ℝ)..b, g t ^ 2
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..b, (g t - A / b) ^ 2 :=
    intervalIntegral.integral_nonneg hb.le (fun _ _ => sq_nonneg _)
  have hfun : (fun t => (g t - A / b) ^ 2) =
      fun t => (g t ^ 2 - (2 * (A / b)) * g t) + (A / b) ^ 2 := by
    funext t; ring
  have hi1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 b :=
    (hg.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => (2 * (A / b)) * g t) volume 0 b :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hexp : ∫ t in (0 : ℝ)..b, (g t - A / b) ^ 2 = B - 2 * (A / b) * A + (A / b) ^ 2 * b := by
    rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have h2 : B - 2 * (A / b) * A + (A / b) ^ 2 * b = B - A ^ 2 / b := by
    field_simp; ring
  rw [h2, sub_nonneg, div_le_iff₀ hb] at hnn
  linarith
