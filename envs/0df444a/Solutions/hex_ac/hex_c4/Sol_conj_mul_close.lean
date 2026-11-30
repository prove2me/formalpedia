-- Prove2me | solution 1 for conj_mul_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:21.385977+00:00
-- url     : https://prove2.me/submissions/c68384ef-00ba-4ec5-9153-5fb8bf0c64a5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {x x' y y' : ℂ} {B ε : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx' : ‖x' - x‖ ≤ ε) (hy' : ‖y' - y‖ ≤ ε) (hε1 : ε ≤ 1) :
    ‖conj x' * y' - conj x * y‖ ≤ (2 * B + 1) * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hx'
  have hy'B : ‖y'‖ ≤ B + 1 := by
    calc ‖y'‖ = ‖(y' - y) + y‖ := by ring_nf
      _ ≤ ‖y' - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ B + 1 := by linarith
  have : conj x' * y' - conj x * y = conj (x' - x) * y' + conj x * (y' - y) := by
    simp only [map_sub]; ring
  rw [this]
  calc ‖conj (x' - x) * y' + conj x * (y' - y)‖
      ≤ ‖x' - x‖ * ‖y'‖ + ‖x‖ * ‖y' - y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    _ ≤ ε * (B + 1) + B * ε := by
        gcongr
        exact (norm_nonneg _).trans hx
    _ = (2 * B + 1) * ε := by ring
