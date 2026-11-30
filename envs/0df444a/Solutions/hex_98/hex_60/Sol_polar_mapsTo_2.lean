-- Prove2me | solution 2 for polar_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:57.383534+00:00
-- url     : https://prove2.me/submissions/d0a383a1-2248-4a8c-9c53-98d25e6da8db

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution {R ρ δ : ℝ} (h0 : 0 < ρ - δ) (h1 : ρ + δ < R) :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * π))
      (ball (0 : ℂ) R) := by
  intro p hp
  refine polar_mem_ball p.2 ?_
  rw [abs_of_pos (by linarith [hp.1.1])]
  linarith [hp.1.2]
