-- Prove2me | solution 1 for fourier_coe_two_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:44:24.607414+00:00
-- url     : https://prove2.me/submissions/c5bc36a0-baf0-450c-a0ff-4433a334c0a7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = cexp (n * x * I) := by
  rw [fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  push_cast
  ring
