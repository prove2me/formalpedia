-- Prove2me | solution 1 for Annulus.norm_le_of_mem_carrierBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:27.016138+00:00
-- url     : https://prove2.me/submissions/3aa976ef-891c-47ce-a670-5264b5fd8c35

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
public import Theorems.hex_e4.hex_42.Thm_Annulus_abs_sub_mid_le_of_mem_carrierBand
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_fd.hex_fb.Thm_Annulus_norm_sq_frame


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {Q : Plank} {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hQ : |Q.mid| ≤ 7 / 100 * kRho) (hh : h ≤ 7 / 100 * kRho) {x : Plane}
    (hx : x ∈ carrierBand Q σ h) : ‖x‖ ≤ 62 / 100 * kRho := by
  have hρ := kRho_pos
  have h1 := abs_sub_mid_le_of_mem_carrierBand hσ hx
  have h2 : |inner ℝ x Q.n| ≤ 14 / 100 * kRho := by
    have := abs_sub_abs_le_abs_sub (inner ℝ x Q.n) Q.mid; linarith
  have h3 := hx.1
  have hsq : ‖x‖ ^ 2 ≤ (62 / 100 * kRho) ^ 2 := by
    rw [norm_sq_frame Q.norm_n x]
    have : inner ℝ x Q.n ^ 2 ≤ (14 / 100 * kRho) ^ 2 := by
      rw [← sq_abs]; gcongr
    have : inner ℝ x (J Q.n) ^ 2 ≤ (3 / 5 * kRho) ^ 2 := by
      rw [← sq_abs]; gcongr
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
end Annulus
