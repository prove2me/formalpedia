-- Prove2me | solution 1 for NullConeGravity.clock_admission_upper_of_weyl_loop
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:57:32.533067+00:00
-- url     : https://prove2.me/submissions/17cf5a0f-89bf-4cc5-891c-34a5ef14330e

import Mathlib

open scoped InnerProductSpace

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem dual_pairing (W : H ≃ₗᵢ[ℂ] H) (seed row : H) :
    2 * ‖⟪seed, row⟫_ℂ‖ ≤
      ‖W.symm seed + seed‖ * ‖row‖ + ‖seed‖ * ‖row - W row‖ := by
  have hW : ⟪W.symm seed, row⟫_ℂ = ⟪seed, W row⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (LinearIsometryEquiv.inner_map_map W (W.symm seed) row).symm
  have hs :
      ⟪W.symm seed + seed, row⟫_ℂ + ⟪seed, row - W row⟫_ℂ =
        2 * ⟪seed, row⟫_ℂ := by
    rw [inner_add_left, inner_sub_right, hW]
    ring
  calc
    _ = ‖2 * ⟪seed, row⟫_ℂ‖ := by rw [norm_mul]; norm_num
    _ = ‖⟪W.symm seed + seed, row⟫_ℂ + ⟪seed, row - W row⟫_ℂ‖ := by rw [hs]
    _ ≤ ‖⟪W.symm seed + seed, row⟫_ℂ‖ + ‖⟪seed, row - W row⟫_ℂ‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)

private theorem scalar_admission_bound (m row dual defect motion : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ defect) (hdual : 0 ≤ dual) (hmotion : 0 ≤ motion)
    (hrow : row ≤ Real.sqrt (4 / 3) * m)
    (hpair : 2 * m^2 ≤ defect * row + dual * (motion * m)) :
    m ≤ (Real.sqrt (4 / 3) * defect + dual * motion) / 2 := by
  have hupper : 2 * m^2 ≤ (Real.sqrt (4 / 3) * defect + dual * motion) * m := calc
    _ ≤ defect * row + dual * (motion * m) := hpair
    _ ≤ defect * (Real.sqrt (4 / 3) * m) + dual * (motion * m) :=
      add_le_add (mul_le_mul_of_nonneg_left hrow hd) le_rfl
    _ = _ := by ring
  rcases hm.eq_or_lt with he | hp
  · rw [← he]
    positivity
  · apply (le_div_iff₀ (by norm_num)).2
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hupper]

private theorem loop_error_scalar (W : H ≃ₗᵢ[ℂ] H) (x : H) :
    ‖W.symm x + x‖^2 =
      2 * ‖x‖^2 + 2 * RCLike.re ⟪x, W x⟫_ℂ := by
  have hW : ⟪W.symm x, x⟫_ℂ = ⟪x, W x⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (LinearIsometryEquiv.inner_map_map W (W.symm x) x).symm
  rw [norm_add_sq (𝕜 := ℂ), norm_map, hW]
  ring

end

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : H ≃ₗᵢ[ℂ] H) (seed row : H) (admitted motion : ℝ)
    (nonnegAdmitted : 0 ≤ admitted) (nonnegMotion : 0 ≤ motion)
    (pairing : ‖inner ℂ seed row‖ = admitted ^ 2)
    (rowBound : ‖row‖ ≤ Real.sqrt (4 / 3) * admitted)
    (motionBound : ‖row - W row‖ ≤ motion * admitted) :
    admitted ≤
      (Real.sqrt (4 / 3) *
        Real.sqrt (2 * ‖seed‖ ^ 2 + 2 * (inner ℂ seed (W seed)).re) +
        ‖seed‖ * motion) / 2 := by
  have fromPairing : 2 * admitted ^ 2 ≤
      ‖W.symm seed + seed‖ * ‖row‖ + ‖seed‖ * (motion * admitted) := by
    rw [← pairing]
    exact (dual_pairing W seed row).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left motionBound (norm_nonneg seed)))
  have realDefect :
      Real.sqrt (2 * ‖seed‖ ^ 2 + 2 * (inner ℂ seed (W seed)).re) =
        ‖W.symm seed + seed‖ := by
    change Real.sqrt (2 * ‖seed‖ ^ 2 + 2 * RCLike.re (inner ℂ seed (W seed))) =
      ‖W.symm seed + seed‖
    rw [← loop_error_scalar W seed, Real.sqrt_sq (norm_nonneg _)]
  rw [realDefect]
  exact scalar_admission_bound admitted ‖row‖ ‖seed‖ ‖W.symm seed + seed‖ motion
    nonnegAdmitted (norm_nonneg _) (norm_nonneg _) nonnegMotion rowBound fromPairing
