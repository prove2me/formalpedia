-- Prove2me | solution 1 for continuous_circleCurve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:08.705617+00:00
-- url     : https://prove2.me/submissions/edfed9f2-fe4d-4387-a880-0bbe6c5739dd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Continuous fun θ : ℝ => F (r * exp (θ * I)) :=
  hF.continuousOn.comp_continuous (by fun_prop) fun θ => hDU (by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr.1, hr.2])
