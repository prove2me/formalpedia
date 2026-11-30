-- Prove2me | solution 1 for norm_coefAng_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:03.974346+00:00
-- url     : https://prove2.me/submissions/4a9ab37a-5b99-475f-a28f-b7d12f1c1b1e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem solution (F : ℂ → ℂ) (k r θ : ℝ) :
    ‖coefAng F k r θ‖ ≤ 2 * |k| * ‖dAng F r θ‖ := by
  have hS : ‖shift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hA : ‖shiftAdj‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hX : ‖opX k‖ ≤ |k| := by
    have h2 : ‖shift + shiftAdj‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have h1 : ‖-(Complex.I * (k : ℂ) / 2)‖ = |k| / 2 := by simp
    unfold opX
    rw [norm_smul, h1]
    calc |k| / 2 * ‖shift + shiftAdj‖ ≤ |k| / 2 * 2 := by gcongr
      _ = |k| := by ring
  have hY : ‖opY k‖ ≤ |k| := by
    have h2 : ‖shiftAdj - shift‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖(k : ℂ) / 2‖ = |k| / 2 := by simp
    unfold opY
    rw [norm_smul, h1]
    calc |k| / 2 * ‖shiftAdj - shift‖ ≤ |k| / 2 * 2 := by gcongr
      _ = |k| := by ring
  have hre : |(dAng F r θ).re| ≤ ‖dAng F r θ‖ := Complex.abs_re_le_norm _
  have him : |(dAng F r θ).im| ≤ ‖dAng F r θ‖ := Complex.abs_im_le_norm _
  unfold coefAng
  calc ‖((dAng F r θ).re : ℂ) • opX k + ((dAng F r θ).im : ℂ) • opY k‖
      ≤ ‖((dAng F r θ).re : ℂ) • opX k‖ + ‖((dAng F r θ).im : ℂ) • opY k‖ := norm_add_le _ _
    _ = |(dAng F r θ).re| * ‖opX k‖ + |(dAng F r θ).im| * ‖opY k‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖dAng F r θ‖ * |k| + ‖dAng F r θ‖ * |k| := by gcongr
    _ = 2 * |k| * ‖dAng F r θ‖ := by ring
