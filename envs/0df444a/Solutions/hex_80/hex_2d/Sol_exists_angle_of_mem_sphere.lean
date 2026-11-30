-- Prove2me | solution 1 for exists_angle_of_mem_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:17.766016+00:00
-- url     : https://prove2.me/submissions/0c235182-a6b6-4502-9ace-051fdb695f44

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {rs : ℝ} {w : ℂ} (hw : w ∈ sphere (0 : ℂ) rs) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), w = rs * exp (θ * I) := by
  have hnorm : ‖w‖ = rs := by simpa using hw
  have hpolar : (rs : ℂ) * exp (arg w * I) = w := by
    rw [← hnorm]; exact Complex.norm_mul_exp_arg_mul_I w
  rcases le_or_gt 0 (arg w) with h | h
  · exact ⟨arg w, ⟨h, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩, hpolar.symm⟩
  · refine ⟨arg w + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    have : cexp (2 * ↑π * I) = 1 := Complex.exp_two_pi_mul_I
    calc w = (rs : ℂ) * exp (arg w * I) := hpolar.symm
      _ = _ := by push_cast; rw [add_mul, Complex.exp_add, this, mul_one]
