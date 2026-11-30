-- Prove2me | solution 1 for hasSum_sq_cf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:42.653954+00:00
-- url     : https://prove2.me/submissions/4d87f8d1-7047-4d56-a59f-c3a5bc0816a8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_dd.hex_f6.Thm_fourierCoeffOn_eq_cf
public import Theorems.hex_a9.hex_28.Thm_memLp_two_Ioc_of_continuous

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun m => ‖cf f m‖ ^ 2) ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2) := by
  have := hasSum_sq_fourierCoeffOn Real.two_pi_pos (memLp_two_Ioc_of_continuous hf 0 (2 * π))
  simpa only [fourierCoeffOn_eq_cf, sub_zero, smul_eq_mul] using this
