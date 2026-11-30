-- Prove2me | solution 1 for continuous_bdDer_herglotz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:04.619049+00:00
-- url     : https://prove2.me/submissions/61a0c4a6-652c-4272-a62a-1d1e42fde26f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_be.hex_90.Thm_continuous_fderiv_herglotzWave
public import Theorems.hex_99.hex_a8.Thm_continuous_circleCurve
public import Theorems.hex_e2.hex_b3.Thm_continuous_dAng
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (a : CircFun) : Continuous (bdDer F (herglotzWave k a) r) := by
  have hγ := continuous_circleCurve F hDU hF hr
  have hdA := continuous_dAng F hU hDU hF hr
  have h0 := continuous_fderiv_herglotzWave k a
  have h1 : Continuous fun θ : ℝ => fderiv ℝ (herglotzWave k a) (F (r * exp (θ * I)))
      (-I * dAng F r θ) := h0.comp (hγ.prodMk (continuous_const.mul hdA))
  have h2 : Continuous fun θ : ℝ => fderiv ℝ (herglotzWave k a) (F (r * exp (θ * I)))
      (dAng F r θ) := h0.comp (hγ.prodMk hdA)
  exact h1.sub (continuous_const.mul h2)
