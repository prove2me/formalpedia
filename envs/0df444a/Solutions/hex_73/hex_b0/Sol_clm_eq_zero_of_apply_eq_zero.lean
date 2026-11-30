-- Prove2me | solution 1 for clm_eq_zero_of_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:19.498843+00:00
-- url     : https://prove2.me/submissions/fb0aac0c-9e78-4c8b-8801-d7b922299a3a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {L : ℂ →L[ℝ] ℝ} {d : ℂ} (hd : d ≠ 0) (h1 : L d = 0)
    (h2 : L (-I * d) = 0) : L = 0 := by
  ext v
  set q := v / d
  have hv : v = q.re • d - q.im • (-I * d) := by
    have : v = q * d := by simp [q, div_mul_cancel₀ v hd]
    conv_lhs => rw [this, ← Complex.re_add_im q]
    simp only [Complex.real_smul]
    ring_nf
  rw [hv, map_sub, map_smul, map_smul, h1, h2]
  simp
