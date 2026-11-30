-- Prove2me | solution 1 for greenPot_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:38.14971+00:00
-- url     : https://prove2.me/submissions/b89bba94-3f84-4446-85a9-3b470b34700f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e0.hex_4b.Thm_BddSupp_logPot_laplacian
public import Theorems.hex_08.hex_e6.Thm_reflPot_smooth
public import Theorems.hex_ec.hex_af.Thm_laplacian_lincomb

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {W : Set ℂ}
    (hW : IsOpen W) (hWsub : W ⊆ ball 0 1) (hFW : ContDiffOn ℝ 1 F W) {w : ℂ} (hw : w ∈ W) :
    ContDiffAt ℝ 2 (greenPot F) w ∧ Laplacian.laplacian (greenPot F) w = -F w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hWsub hw)
  have hρw : ρ * ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  obtain ⟨hrC, hrL⟩ := reflPot_smooth hf hρ0 hρw (n := 2)
  obtain ⟨hlC, hlL⟩ := hf.logPot_laplacian hW hFW hw
  have e : greenPot F = fun x => (1 / (2 * π)) * reflPot F x + (-(1 / (2 * π))) * logPot F x := by
    funext x; simp only [greenPot]; ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact (contDiffAt_const.mul hrC).add (contDiffAt_const.mul hlC)
  · rw [e, laplacian_lincomb _ _ hrC hlC, hrL, hlL]
    field_simp
    ring
