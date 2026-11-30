-- Prove2me | solution 1 for continuous_polar_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:01.215656+00:00
-- url     : https://prove2.me/submissions/7c37fd69-28e2-4404-8512-e2377afb6ab4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {ρ : ℝ} (hρ : |ρ| < R) :
    Continuous fun θ : ℝ => ψ ((ρ : ℂ) * cexp (θ * I)) :=
  hψ.continuousOn.comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ
