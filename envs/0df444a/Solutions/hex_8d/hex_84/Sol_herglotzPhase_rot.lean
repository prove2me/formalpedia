-- Prove2me | solution 1 for herglotzPhase_rot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:56.299784+00:00
-- url     : https://prove2.me/submissions/ef93077d-2376-4c51-a226-0fc94f604104

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8b.hex_20.Thm_fourier_coe_two_pi
public import Theorems.hex_e6.hex_ff.Thm_fourier_add_pt
public import Theorems.hex_88.hex_03.Thm_herglotzPhase_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (z : ℂ) (θ : ℝ) (x : AddCircle (2 * π)) :
    herglotzPhase k (cexp (θ * I) * z) x = herglotzPhase k z (x - θ) := by
  simp only [herglotzPhase_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
  rw [sub_eq_add_neg, fourier_add_pt, fourier_add_pt, ← AddCircle.coe_neg, fourier_coe_two_pi,
    fourier_coe_two_pi, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
