-- Prove2me | solution 1 for helmholtz_eq_convolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:59.166786+00:00
-- url     : https://prove2.me/submissions/e1875cbf-bf04-4179-81f6-018c1e9b4861

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1f.hex_a9.Thm_integral_radial_mul_helmholtz
public import Theorems.hex_f1.hex_63.Thm_continuous_rungeBump0
public import Theorems.hex_d1.hex_31.Thm_rungeBump0_eq_zero
public import Theorems.hex_24.hex_71.Thm_rungeBump_neg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) {u : ℂ → ℂ} {x : ℂ} {δ ρ1 : ℝ}
    (hu : IsHelmholtzOn k u (ball x δ)) (hρ1 : 0 < ρ1) (hρ1δ : ρ1 ≤ δ / 4) {y : ℂ}
    (hy : y ∈ ball x (δ / 4)) :
    (truncDisk u x (δ / 2) ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) y =
      (∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t) * u y := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_add_left_eq_self (fun t => truncDisk u x (δ / 2) t * (rungeBump ρ1 (y - t) : ℂ)) y]
  have hpt : ∀ s : ℂ, truncDisk u x (δ / 2) (y + s) * (rungeBump ρ1 (y - (y + s)) : ℂ) =
      (rungeBump0 ρ1 ‖s‖ : ℂ) * u (y + s) := by
    intro s
    rw [show y - (y + s) = -s by ring, rungeBump_neg, mul_comm]
    by_cases hs : ‖s‖ < ρ1
    · have hmem : y + s ∈ closedBall x (δ / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        rw [mem_ball, dist_eq_norm] at hy
        calc ‖y + s - x‖ = ‖(y - x) + s‖ := by ring_nf
          _ ≤ ‖y - x‖ + ‖s‖ := norm_add_le _ _
          _ ≤ δ / 2 := by linarith
      simp [truncDisk, hmem, rungeBump]
    · simp [rungeBump, rungeBump0_eq_zero hρ1 (not_lt.1 hs)]
  simp_rw [hpt]
  have hball : ball y (3 * δ / 4) ⊆ ball x δ := by
    intro z hz
    rw [mem_ball] at hz hy ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < 3 * δ / 4 + δ / 4 := add_lt_add hz hy
      _ = δ := by ring
  have hδ : 0 < δ := by linarith
  rw [integral_radial_mul_helmholtz hk (hu.mono hball) (continuous_rungeBump0 ρ1)
    (by linarith) (fun r hr => rungeBump0_eq_zero hρ1 hr), mul_comm]
  rfl
