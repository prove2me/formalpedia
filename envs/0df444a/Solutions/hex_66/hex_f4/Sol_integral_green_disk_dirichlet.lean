-- Prove2me | solution 1 for integral_green_disk_dirichlet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:27.623566+00:00
-- url     : https://prove2.me/submissions/0068863e-044c-4666-969c-406d2735a746

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3c.hex_e2.Thm_P2M_integral_green_disk_zero__146981666de2

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {O : Set ℂ} (hO : IsOpen O)
    (hDO : closedBall (0 : ℂ) 1 ⊆ O) {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O)
    (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1)) (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (hΨ0 : ∀ z ∈ sphere (0 : ℂ) 1, Ψ z = 0) (hW0 : ∀ z ∈ sphere (0 : ℂ) 1, W z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 :=
  integral_green_disk_zero' hO hDO hΨ1 hΨ2 hW hΔΨ fun v z hz => by
    simp [greenJ, hΨ0 z hz, hW0 z hz]
