-- Prove2me | solution 1 for continuous_fderiv_polar_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:53:23.203744+00:00
-- url     : https://prove2.me/submissions/95748fe1-05a2-42ef-8b27-456c118fcb8a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_37.hex_be.Thm_IsHelmholtzOn_continuousOn_fderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {ρ : ℝ} (hρ : |ρ| < R) :
    Continuous fun θ : ℝ => fderiv ℝ ψ ((ρ : ℂ) * cexp (θ * I)) :=
  hψ.continuousOn_fderiv.comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ
