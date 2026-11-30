-- Prove2me | solution 1 for fbWave_polar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:46.361255+00:00
-- url     : https://prove2.me/submissions/eb3fb256-434d-4938-9b9b-ff71e0267f62

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_73.hex_b0.Thm_fbWave_rot

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n : ℤ) (ρ θ : ℝ) :
    fbWave k n (ρ * cexp (θ * I)) = cexp (n * θ * I) * fbWave k n ρ := by
  rw [mul_comm, fbWave_rot]
